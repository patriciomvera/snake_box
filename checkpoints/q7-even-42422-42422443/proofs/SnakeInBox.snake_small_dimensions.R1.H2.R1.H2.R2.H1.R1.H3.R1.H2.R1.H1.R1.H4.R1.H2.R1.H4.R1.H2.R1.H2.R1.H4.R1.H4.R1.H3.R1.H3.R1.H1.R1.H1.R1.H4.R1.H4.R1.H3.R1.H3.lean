import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s38277 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342697) (lf 7305757426680649449520) (lf 90117)) (node (lf 15637749925) (lf 8486340038001930223660) (lf 15637749925) (lf 15637749925)) (node (lf 1035937878814244998) (lf 1026932871938179148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454063665) (lf 8117396131735627300876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9597722763) (lf 1135001672419213317) (lf 1153035867104346182) (lf 9597722763)) (node (lf 131403519221927) (lf 837765194645454894) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523139599) (lf 9298194966416557129828) (lf 44535523139599) (lf 44535523139599)) (node (lf 8121147479) (lf 6936669407425293664276) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 8926511158) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025317) (lf 8855355988668131672116) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353229) (lf 1022421579353014298) (lf 16980353229) (lf 16980353229)) (node (lf 17249009904) (lf 990879889287249946) (lf 17249009904) (lf 17249009904))) (node (node (lf 12819030159) (lf 8926511200) (lf 12819030159) (lf 12819030159)) (node (lf 8389107765) (lf 125352782102582) (lf 8389107765) (lf 8389107765)) (node (lf 136905372803273) (lf 1022424880303865918) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 936853186835775550) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3375481) (lf 7010609525898806263864) (lf 1335443)) (node (lf 12550791339) (lf 1080958476085739564) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 131948912230478) (lf 14027399367) (lf 14027399367)) (node (lf 141303419347121) (lf 8560226075896518934540) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 774698310208405636) (lf 1026916381478387758) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703087) (lf 95663954706478) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579089) (lf 1022398488668962828) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303956299993) (lf 7674638249566820237332) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14563877015) (lf 1080966174210916410) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 1035926877187604532) (lf 1515577) (lf 1515577)) (node (lf 64328477483045) (lf 17181728928) (lf 64328477483045) (lf 64328477483045)) (node (lf 3195149) (lf 8117423161029972967450) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 1117019160351539302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138551150149804) (lf 9298077849736501100602) (lf 138551150149804) (lf 138551150149804)) (node (lf 109412288176133264657432618) (lf 140752723869788) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3350935) (lf 140751448309840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3359103) (lf 7231979464182001549372) (lf 581639)) (node (lf 97318390292621) (lf 9150611975841031946284) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663171) (lf 136347898544206) (lf 1663171) (lf 1663171)) (node (lf 974947) (lf 7010456380421731205134) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 1026919680013271092) (lf 5435957263) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 95665968119854) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134155184308420) (lf 1022398488803180558) (lf 134155184308420) (lf 134155184308420)) (node (lf 9445854497302812360888) (lf 1153042460818767892) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1532059) (lf 9060401230) (lf 1532059) (lf 1532059)) (node (lf 136351858360472) (lf 1035930175722176566) (lf 136351858360472) (lf 136351858360472)) (node (lf 108203214782563297027211302) (lf 1022425978204897318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293463) (lf 936839992696242214) (lf 3293463) (lf 3293463))) (node (node (lf 56628540153895) (lf 138547525828732) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228325425) (lf 1035930175722487866) (lf 4228325425) (lf 4228325425)) (node (lf 7584194605) (lf 6789095450437302304780) (lf 7584194605) (lf 7584194605)) (node (lf 3391821) (lf 7674674287159932289060) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646727) (lf 918828890909671468) (lf 1153042463503122492) (lf 1646727)) (node (lf 8707655931444491223180) (lf 8412526041208705155118) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 1080989262411497568) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566565) (lf 1153022669206519822) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 112155286749191) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 1135006070465806388) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885001) (lf 124805308399638) (lf 16711885001) (lf 16711885001)) (node (lf 141304224522429) (lf 6936804516513626652694) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1279072875734794252) (lf 9060483158) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 855787295844155546) (lf 136347495546934) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66527500755045) (lf 1022420481854636088) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162407) (lf 891813892027105336) (lf 3162407) (lf 3162407))) (node (node (lf 2751782949) (lf 9297969755648862617644) (lf 2751782949) (lf 2751782949)) (node (lf 11953940561512800755716) (lf 9298276008120105762874) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906480301) (lf 6936714439023520940044) (lf 15906480301) (lf 15906480301)) (node (lf 3375457) (lf 7231952430489609371686) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 7231979457584931782704) (lf 548875)) (node (lf 8560118009301034123428) (lf 918828887218683948) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 1135019264605683788) (lf 1646665) (lf 1646665)) (node (lf 13577312605488510795824) (lf 7305757406889440149516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403045515) (lf 94566926499884) (lf 1153042464845299792) (lf 10403045515)) (node (lf 131404458746023) (lf 9150422825756193669166) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920481182758551622) (lf 1080989263351119972) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523800631) (lf 828750302298963988) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 918836587625283642) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 98961818501172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193520556802136) (lf 124805576917028) (lf 193520556802136) (lf 193520556802136)) (node (lf 3293443) (lf 7010555466210603302938) (lf 3293443) (lf 3293443))) (node (node (lf 855771900466610318) (lf 1035953267547095140) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4094074925) (lf 1117024657037197366) (lf 4094074925) (lf 4094074925)) (node (lf 8855486620552901755048) (lf 1022425980218163268) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424567) (lf 140750240350270) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106501) (lf 3473785) (lf 1153024871048380472) (lf 106501)) (node (lf 6862972516324592599178) (lf 94564443144236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 125351037239374) (lf 14564270277) (lf 14564270277)) (node (lf 132506789224625) (lf 720657313769357326) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1171471) (lf 1080959577141149742) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 1135002771931119662) (lf 7583703081) (lf 7583703081)) (node (lf 131955422724240) (lf 1022407284762116108) (lf 131955422724240) (lf 131955422724240)) (node (lf 136905775325369) (lf 8560117993903508357140) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458905) (lf 1135009369739460666) (lf 12416458905) (lf 12416458905)) (node (lf 8120639543) (lf 98964503003188) (lf 8120639543) (lf 8120639543)) (node (lf 107598678076771388835266596) (lf 1022420480512458788) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 1153042461221421082) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499043) (lf 126452293746693) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 1035930175722340410) (lf 8523341883) (lf 8523341883)) (node (lf 1941675) (lf 6493893502061884063756) (lf 1941675) (lf 1941675)) (node (lf 3473729) (lf 1044956070567280732) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1630343) (lf 3473791) (lf 8117423179721670639676) (lf 1630343)) (node (lf 103915728511141) (lf 1035922480751755308) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 136347495694422) (lf 42336231399437) (lf 42336231399437)) (node (lf 111830139851395718072385586) (lf 936836692953399310) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 1080962875541815348) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 9298239972726016966702) (lf 1466419) (lf 1466419)) (node (lf 134155184144532) (lf 1022413881966198798) (lf 134155184144532) (lf 134155184144532)) (node (lf 9445854496202495295672) (lf 828750302433181718) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4093861909) (lf 125353251864654) (lf 4093861909) (lf 4093861909)) (node (lf 94905178124558541550665770) (lf 102263037575222) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135805324288167) (lf 140752723427366) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277083) (lf 140748629737510) (lf 3277083) (lf 3277083))) (node (node (lf 88859811084653856798556166) (lf 783720898934194220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926021685304) (lf 102263037886522) (lf 175926021685304) (lf 175926021685304)) (node (lf 8389501005) (lf 792721504743063564) (lf 8389501005) (lf 8389501005)) (node (lf 3440975) (lf 7674692301558441803812) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646725) (lf 94566926172204) (lf 1153030369009254462) (lf 1646725)) (node (lf 1433647) (lf 837765192095285294) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1080990361923141728) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712114405) (lf 7969849201842958352398) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403094675) (lf 8926265398) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 837768492509249588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810587) (lf 1022418280549646358) (lf 1810587) (lf 1810587)) (node (lf 1153060608667254972) (lf 7969849206241004863510) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1319067) (lf 125353251864672) (lf 1319067) (lf 1319067)) (node (lf 4094124085) (lf 126450683002934) (lf 4094124085) (lf 4094124085)) (node (lf 62129454227529) (lf 1022425979412856888) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309863) (lf 1044936279357980728) (lf 3309863) (lf 3309863))) (node (node (lf 3288670245) (lf 94563771793452) (lf 3288670245) (lf 3288670245)) (node (lf 15369576645) (lf 112156629123148) (lf 15369576645) (lf 15369576645)) (node (lf 7584211023) (lf 6494001588452941152268) (lf 7584211023) (lf 7584211023)) (node (lf 3490145) (lf 1153024869840420902) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 8117423173124600873008) (lf 1204357)) (node (lf 3959808043) (lf 8486421102795223040044) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 9298194953222417596492) (lf 7047028807) (lf 7047028807)) (node (lf 132507192074417) (lf 8560136003903971360780) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624369291) (lf 95666437537838) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 918829987267182638) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 1080990362862747750) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 936836693356052500) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 102263507648570) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796967) (lf 1135006070466002996) (lf 31339772796967) (lf 31339772796967)) (node (lf 827491) (lf 124807187529788) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 8117396139432208695322) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1117018059967332359) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 138546921832502) (lf 103916399665325) (lf 103916399665325)) (node (lf 893027) (lf 1044959921273897028) (lf 893027) (lf 893027)) (node (lf 3277113) (lf 936857584882286662) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3219847) (lf 8560172056890246201400) (lf 1155205)) (node (lf 26941055082509) (lf 94566456410156) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 138546787385422) (lf 15638143177) (lf 15638143177)) (node (lf 8892402629997261095088) (lf 1153002877996924942) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9961593105863934074886) (lf 95666572345390) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524526737) (lf 1116988373153267758) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443482329) (lf 1022418279878557708) (lf 16443482329) (lf 16443482329)) (node (lf 136905641238745) (lf 8117414150532183326740) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 112159112298572) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 9150666023434607001652) (lf 8120639513) (lf 8120639513)) (node (lf 9003074085041039229092) (lf 1022438072698765348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178773) (lf 846766900637040676) (lf 3178773) (lf 3178773))) (node (node (lf 125905692598437) (lf 131949851967493) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576148527) (lf 102263037739066) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859787) (lf 6051198665889813790732) (lf 1859787) (lf 1859787)) (node (lf 3490115) (lf 7010510435711887654948) (lf 3490115) (lf 3490115)))) (node (node (node (lf 204817) (lf 783720902088310828) (lf 7969876248729490063420) (lf 204817)) (node (lf 130304812916909) (lf 9298276000423524368428) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132458639373) (lf 1117018059967332438) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023651) (lf 140748226936846) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 1135006071070359604) (lf 10805715085) (lf 10805715085)) (node (lf 3959840787) (lf 1135002772065714222) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788998) (lf 1044959917650018318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 972865490509299734) (lf 2072701) (lf 2072701))) (node (node (lf 6241624091) (lf 131948912164869) (lf 6241624091) (lf 6241624091)) (node (lf 94905178124557991190806554) (lf 1026932871938015286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135805189808295) (lf 1022421580829409328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490077) (lf 891809493980594224) (lf 3490077) (lf 3490077))) (node (node (lf 127005338443943) (lf 9297942734051098345516) (lf 127005338443943) (lf 127005338443943)) (node (lf 1597507) (lf 1026922978078392378) (lf 1597507) (lf 1597507)) (node (lf 16980517101) (lf 882793497290637324) (lf 16980517101) (lf 16980517101)) (node (lf 3260753) (lf 1153035864822644772) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384601) (lf 1026915282100977708) (lf 1153042463637340222) (lf 1384601)) (node (lf 25841409253391) (lf 95663954509870) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 1117024657037197408) (lf 130305886822541) (lf 130305886822541)) (node (lf 2072821) (lf 1153030365788028942) (lf 2072821) (lf 2072821))) (node (node (lf 801725406134829203) (lf 126452763508790) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 101716973740197) (lf 9150422829054728552500) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810525) (lf 1022425977131155478) (lf 1810525) (lf 1810525)) (node (lf 1720444884832141374) (lf 1153035863883120662) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12819112079) (lf 126452897726560) (lf 12819112079) (lf 12819112079)) (node (lf 33539064504365) (lf 8456421430) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904835916005) (lf 1044959920468590648) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522861) (lf 891816091050360892) (lf 3522861) (lf 3522861))) (node (node (lf 7046832169) (lf 1116987273641377836) (lf 7046832169) (lf 7046832169)) (node (lf 56630687899719) (lf 1135019264605536332) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927727) (lf 7674638245168773726220) (lf 7449927727) (lf 7449927727)) (node (lf 3457381) (lf 1153025969352065062) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1153035865627951152) (lf 1335431)) (node (lf 11611234467) (lf 918828890439909420) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 1080976069211586636) (lf 5973352521) (lf 5973352521)) (node (lf 141303419347177) (lf 8117423153333391573004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 81000834017446539126980612) (lf 918829990421299246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 9150503890549486485550) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192781) (lf 1117024657439916144) (lf 62128917192781) (lf 62128917192781)) (node (lf 13872496543863466164312) (lf 140748226986004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5973155865) (lf 1035930177802911802) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 1116991671688151092) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892579) (lf 124808529707088) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 8117414153830718210074) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 125353386295396) (lf 12013854883) (lf 12013854883)) (node (lf 103916332548268) (lf 8412634134196832010298) (lf 103916332548268) (lf 103916332548268)) (node (lf 909387) (lf 140751447810128) (lf 909387) (lf 909387)) (node (lf 3440955) (lf 140750777221190) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3441021) (lf 1153040264211398712) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1116987273641721900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214667) (lf 1080990361923141710) (lf 5302214667) (lf 5302214667)) (node (lf 974965) (lf 1153003977508569102) (lf 974965) (lf 974965))) (node (node (lf 783705509597364358) (lf 918833288956182580) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030833321) (lf 1035923578652721198) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443449493) (lf 1022435872064864268) (lf 16443449493) (lf 16443449493)) (node (lf 141303956185273) (lf 8117423157731438084116) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 1117004866700378188) (lf 12550627475) (lf 12550627475)) (node (lf 101716906541208) (lf 918836583665713206) (lf 101716906541208) (lf 101716906541208)) (node (lf 1892455) (lf 1022418281623388198) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 140748495519780) (lf 3326229) (lf 3326229))) (node (node (lf 8412526037914533249156) (lf 136347898544133) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 1116994970223034426) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 1153002877862707212) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 7010555471708161441828) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1106053) (lf 94566925910060) (lf 8117504244514963456060) (lf 1106053)) (node (lf 130303739076749) (lf 7527082325669036064814) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 131949851967574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 6936768483318561112078) (lf 2007157) (lf 2007157))) (node (node (lf 14027071633) (lf 98965107228724) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 98961818304564) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1022424877485293588) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050138345532) (lf 7305658333195195957270) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6241624077) (lf 138547391594574) (lf 6241624077) (lf 6241624077)) (node (lf 103916399648923) (lf 112158642372662) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076843046387410583718) (lf 1022438073504071728) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227941) (lf 1044931881311469616) (lf 3227941) (lf 3227941))) (node (node (lf 1035920284480454790) (lf 810742496161595436) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13624729795) (lf 1035930177333149754) (lf 13624729795) (lf 13624729795)) (node (lf 15906676941) (lf 990879888347725836) (lf 15906676941) (lf 15906676941)) (node (lf 3277145) (lf 7010555472807673069606) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006739467) (lf 1080958477495304236) (lf 1153035866970128452) (lf 1006739467)) (node (lf 105015240155307) (lf 95665967775790) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707800064226900869260) (lf 136347898544224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007221) (lf 720658413683654676) (lf 2007221) (lf 2007221))) (node (node (lf 12147925139) (lf 136348502523958) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 918833285802065972) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369933) (lf 140752723296278) (lf 8389369933) (lf 8389369933)) (node (lf 141304157634800) (lf 846764701211131930) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1269911) (lf 136348368306272) (lf 1269911) (lf 1269911)) (node (lf 68723570860077) (lf 136347495694390) (lf 68723570860077) (lf 68723570860077)) (node (lf 136905372803301) (lf 1022424880169648188) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178801) (lf 1044938478381236284) (lf 3178801) (lf 3178801))) (node (node (lf 12416524455) (lf 837764093925867564) (lf 12416524455) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 1080976068271849548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194343) (lf 7010591487311040937996) (lf 16175194343) (lf 16175194343)) (node (lf 3457383) (lf 8560118009296671146032) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 7674692308155511570480) (lf 155653)) (node (lf 12416589993) (lf 8855274919476792344620) (lf 12416589993) (lf 12416589993)) (node (lf 1035937878814244998) (lf 1035940071327137868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13577312605488510992464) (lf 8560117989505461846028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403029131) (lf 1135001673023848492) (lf 8560262136579375169606) (lf 10403029131)) (node (lf 105015240155279) (lf 8412553062806469427246) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 1035953267077333092) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147447) (lf 1153006176934510612) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832446984211) (lf 8456159239) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996881045) (lf 9150503893848021368884) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353229) (lf 1022424877887946778) (lf 16980353229) (lf 16980353229)) (node (lf 141304157634800) (lf 140748227035162) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1237135) (lf 8456503303) (lf 1237135) (lf 1237135)) (node (lf 499757) (lf 1080990361923141686) (lf 499757) (lf 499757)) (node (lf 136905372803241) (lf 1044959920871243838) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473717) (lf 972881983854805054) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3408249) (lf 7674692312553558081592) (lf 1597587)) (node (lf 11745452171) (lf 1116987273641574444) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 136347495612494) (lf 14564270279) (lf 14564270279)) (node (lf 132507057660081) (lf 1153035863212032012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918813498284261508) (lf 1035923580733145134) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288703017) (lf 1035923578652573742) (lf 3288703017) (lf 3288703017)) (node (lf 131955422757064) (lf 1022399588180606988) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303956299961) (lf 1153018271562596372) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805780629) (lf 1116994971095728186) (lf 10805780629) (lf 10805780629)) (node (lf 3825655861) (lf 1080962874132398132) (lf 3825655861) (lf 3825655861)) (node (lf 57731139018789) (lf 1022408385884373028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244301) (lf 1153025968546758682) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 1135033558256893957) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 918836587021303866) (lf 1564735) (lf 1564735)) (node (lf 1958125) (lf 140753059471464) (lf 1958125) (lf 1958125)) (node (lf 3375425) (lf 990910676015480920) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171591) (lf 3383707) (lf 7305766440476973973564) (lf 1171591)) (node (lf 103915460059301) (lf 9298185928430976794668) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663115) (lf 138546921832526) (lf 1663115) (lf 1663115)) (node (lf 974899) (lf 792721504877281294) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1026919677798285319) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 1026916381008625710) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 120960776175764) (lf 1022399588314824718) (lf 120960776175764) (lf 120960776175764)) (node (lf 9445854497302812229816) (lf 1153049057888632852) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550627475) (lf 6443089925) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424494424216) (lf 1080966172666970166) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 131407277777095) (lf 1022431475763118118) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326231) (lf 972868789715271718) (lf 3326231) (lf 3326231))) (node (node (lf 56628540137507) (lf 6862972516317008347180) (lf 56628540137507) (lf 56628540137507)) (node (lf 4094107697) (lf 1080966172667281466) (lf 4094107697) (lf 4094107697)) (node (lf 8389501029) (lf 6936669403027247153164) (lf 8389501029) (lf 8389501029)) (node (lf 3457357) (lf 8560118002699601379364) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187973) (lf 918828887084204039) (lf 1153049060572987452) (lf 1187973)) (node (lf 8707709976289488486540) (lf 8486313017503677579310) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1117018059967332448) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566517) (lf 7010609502809062080526) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 112159246352438) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 98964502659124) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711884953) (lf 1022407285433204758) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609204256988) (lf 1153022669743390742) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10805797015) (lf 126450683002885) (lf 10805797015) (lf 10805797015)) (node (lf 846779546229620890) (lf 138546787237942) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66528037642343) (lf 1022421581366280248) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 936849888300892216) (lf 3211559) (lf 3211559))) (node (node (lf 3288670247) (lf 810742499382820908) (lf 3288670247) (lf 3288670247)) (node (lf 13490495683) (lf 1116994970625966138) (lf 13490495683) (lf 13490495683)) (node (lf 1957999) (lf 7231862344203410636812) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 8560118003799113007142) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 7305766433879904206896) (lf 286739)) (node (lf 1400875) (lf 918828887755554860) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 112158642536524) (lf 4899528773) (lf 4899528773)) (node (lf 13577312604388730732592) (lf 7674692288364302270476) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476787339) (lf 94567060717612) (lf 1153049061915164752) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 9297996778346138517550) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920481182758551566) (lf 1117018060370149476) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7986798679) (lf 846764700808478740) (lf 7986798679) (lf 7986798679))) (node (node (lf 83573018345606) (lf 102263507501114) (lf 83573018345606) (lf 83573018345606)) (node (lf 9002839869819446395028) (lf 98962489589812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 193520556802128) (lf 124805711134758) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326211) (lf 7674638252865355120666) (lf 3326211) (lf 3326211))) (node (node (lf 10805772432) (lf 1035953267681312868) (lf 10805772432) (lf 10805772432)) (node (lf 68723570810925) (lf 1135039055815114806) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150634525732254580904) (lf 1022431477776384068) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473719) (lf 936856485370658884) (lf 3473719) (lf 3473719)))) (node (node (node (lf 172037) (lf 3506553) (lf 7969849224932702535736) (lf 172037)) (node (lf 1417261) (lf 1026915279752052780) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 126450683084878) (lf 15638012101) (lf 15638012101)) (node (lf 141303419117745) (lf 6124985643284297842702) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 43433863553039) (lf 1135002772535476270) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 95665967972398) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823225868432) (lf 1022408384273760268) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303956283625) (lf 1153022669609173012) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14563942553) (lf 102263507894330) (lf 14563942553) (lf 14563942553)) (node (lf 3825639465) (lf 1026919679543509044) (lf 3825639465) (lf 3825639465)) (node (lf 130307766132901) (lf 1022421580024102948) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260687) (lf 1153049058291286042) (lf 3260687) (lf 3260687))) (node (node (lf 125905692565667) (lf 126452763705446) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228309039) (lf 1080966172667134010) (lf 4228309039) (lf 4228309039)) (node (lf 1958115) (lf 6936615359831718608908) (lf 1958115) (lf 1958115)) (node (lf 3506497) (lf 140752253616220) (lf 3506497) (lf 3506497)))) (node (node (node (lf 139271) (lf 3506559) (lf 8560145037491505184828) (lf 139271)) (node (lf 97318390243469) (lf 9150666019036560490540) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140421) (lf 138546787385430) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023669) (lf 972865489972428814) (lf 2023669) (lf 2023669))) (node (node (lf 10805715087) (lf 1116991672560844852) (lf 10805715087) (lf 10805715087)) (node (lf 3691421747) (lf 1080959576537169966) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 1022418280012775438) (lf 48934106587159) (lf 48934106587159)) (node (lf 1024123) (lf 846764700942696470) (lf 1024123) (lf 1024123))) (node (node (lf 6241345557) (lf 126450682937349) (lf 6241345557) (lf 6241345557)) (node (lf 94905178124558541550665754) (lf 112155421147190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108608413863) (lf 1022418282294476848) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375389) (lf 828759099197292592) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120682653817520134) (lf 783720899605282860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926021685296) (lf 8486529196882861523002) (lf 175926021685296) (lf 175926021685296)) (node (lf 8389500973) (lf 828750301762093068) (lf 8389500973) (lf 8389500973)) (node (lf 3457359) (lf 1153024869706203172) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253521) (lf 94563771711495) (lf 8117504245614475083838) (lf 1253521)) (node (lf 34637904994343) (lf 918829986595913774) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 1117019159478976608) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040053) (lf 8117423154432903200782) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 9060483126) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 837768493180338228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832722075) (lf 1022420479572934678) (lf 14832722075) (lf 14832722075)) (node (lf 1139544861982818492) (lf 8117423158830949711894) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10805764239) (lf 125353386082400) (lf 10805764239) (lf 10805764239)) (node (lf 4094124077) (lf 131948912230454) (lf 4094124077) (lf 4094124077)) (node (lf 62129454227497) (lf 1022431476971077688) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375405) (lf 140749837697080) (lf 3375405) (lf 3375405))) (node (node (lf 3825541157) (lf 94564442882092) (lf 3825541157) (lf 3825541157)) (node (lf 15369609413) (lf 1026932871938031692) (lf 15369609413) (lf 15369609413)) (node (lf 7584210991) (lf 7010510422517748121612) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 7231979452087373643814) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1153025970023153712) (lf 1335429)) (node (lf 3959775267) (lf 8855355984270085161004) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 1035940072937799756) (lf 5436416069) (lf 5436416069)) (node (lf 141303419363537) (lf 1153024868095590412) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7453250302387237781643) (lf 95666571755566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 918829987938271278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 1117019159881777254) (lf 53331750412365) (lf 53331750412365)) (node (lf 16645021926) (lf 972865490375082004) (lf 16645021926) (lf 16645021926))) (node (node (lf 5972893719) (lf 102263641866298) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930791) (lf 98964502855732) (lf 34638441930791) (lf 34638441930791)) (node (lf 843875) (lf 124807321747518) (lf 843875) (lf 843875)) (node (lf 3383707) (lf 1153022670011826202) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 1135032459349426276) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 918836583800078394) (lf 139100906021045) (lf 139100906021045)) (node (lf 893003) (lf 140752723673156) (lf 893003) (lf 893003)) (node (lf 3309881) (lf 972886381901316166) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1220741) (lf 3375485) (lf 1153029269094957112) (lf 1220741)) (node (lf 33538393350157) (lf 1026915279752134700) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 8456503374) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9445818464107209818288) (lf 720658413281001486) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9961593105863866925062) (lf 98964972421172) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030849709) (lf 1135002771931185198) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832836757) (lf 1022424876948422668) (lf 14832836757) (lf 14832836757)) (node (lf 136905641238713) (lf 1153024868632461332) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959644179) (lf 1026932874152804428) (lf 3959644179) (lf 3959644179)) (node (lf 94300641405253634983526424) (lf 1080962875072053300) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8707908163813707907236) (lf 1044959919126413348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195157) (lf 855774099891798052) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 131950321844336) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705591) (lf 102261024538682) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859755) (lf 6789068428839538032652) (lf 1859755) (lf 1859755)) (node (lf 3227973) (lf 1153012775078117412) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335889) (lf 783720896249823239) (lf 1153029269363392572) (lf 335889)) (node (lf 130304007577741) (lf 1116987274044571692) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 1080990361923141718) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023603) (lf 1153011674090078222) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 98964502642693) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 837768490630168628) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788950) (lf 140752723230734) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14020088513050675347548) (lf 990879889018814486) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4093812749) (lf 131950321729614) (lf 4093812749) (lf 4093812749)) (node (lf 105016045559987) (lf 1080976068271767606) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076870068535266394310) (lf 1022424879364341808) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522845) (lf 936845490254381104) (lf 3522845) (lf 3522845))) (node (node (lf 127005338427555) (lf 783720901618548780) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 8855473085556978401338) (lf 4765294659) (lf 4765294659)) (node (lf 16175177933) (lf 891800696545394700) (lf 16175177933) (lf 16175177933)) (node (lf 3342673) (lf 1153049058962374692) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646745) (lf 1035922479140667397) (lf 1153049060707205182) (lf 1646745)) (node (lf 34637770711055) (lf 1080959575597170734) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629901) (lf 1135039055815114848) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980549813) (lf 1153035863346249742) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 126452897726518) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 9297996781644673400884) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057741) (lf 1022431474689376278) (lf 68725987057741) (lf 68725987057741)) (node (lf 1720444884832075838) (lf 747685509408800794) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1319055) (lf 131948912312325) (lf 1319055) (lf 1319055)) (node (lf 4094124085) (lf 125351037239350) (lf 4094124085) (lf 4094124085)) (node (lf 136905372803303) (lf 140752723574840) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 936852087324147772) (lf 3359023) (lf 3359023))) (node (node (lf 7046897705) (lf 1135001672419295276) (lf 7046897705) (lf 7046897705)) (node (lf 47834057990211) (lf 112158642389068) (lf 47834057990211) (lf 47834057990211)) (node (lf 8523735119) (lf 8117360102938608271372) (lf 8523735119) (lf 8523735119)) (node (lf 3359079) (lf 1153029267886997542) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 1153040263674527792) (lf 1204363)) (node (lf 12550774955) (lf 94563771990060) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 1117004866230616140) (lf 7047094345) (lf 7047094345)) (node (lf 132507057856721) (lf 1153025967607234572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95117487743115) (lf 95666437734446) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695688749) (lf 9298077843139431333934) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 1135039055949430896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872496543863466164280) (lf 6494001592850987663380) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893333) (lf 1035930177937129530) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 1135006070466068532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859779) (lf 124809066578008) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 1153024869035114522) (lf 3260681) (lf 3260681))) (node (node (lf 8338730055520019054755) (lf 1080990361923141637) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 8486421110491804434490) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 909355) (lf 140752723771472) (lf 909355) (lf 909355)) (node (lf 3473723) (lf 972891879459455056) (lf 3473723) (lf 3473723)))) (node (node (node (lf 122887) (lf 3473789) (lf 8560280143281303289912) (lf 122887)) (node (lf 90673421238057828838834188) (lf 1135001672419639340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 1117024657037197390) (lf 13758980291) (lf 13758980291)) (node (lf 958563) (lf 720660612304289806) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 918833285130780679) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 1080959575597514798) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832672917) (lf 1022438071088152588) (lf 14832672917) (lf 14832672917)) (node (lf 141303956054201) (lf 1153025968144105492) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269907) (lf 1135019265209892940) (lf 1269907) (lf 1269907)) (node (lf 136351858458792) (lf 102259816349750) (lf 136351858458792) (lf 136351858458792)) (node (lf 57731273252903) (lf 1022420480646676518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162391) (lf 828753601639153702) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 136348368355448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819316910) (lf 1135009369000951866) (lf 12819316910) (lf 12819316910)) (node (lf 7584194661) (lf 6789077436038792790028) (lf 7584194661) (lf 7584194661)) (node (lf 3293511) (lf 7231916400593078714404) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1187975) (lf 837764097616855084) (lf 8560226102284798001212) (lf 1187975)) (node (lf 130304812884109) (lf 810743595673223214) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939107644646129676) (lf 136347898544214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389599349) (lf 7010555459613533536270) (lf 8389599349) (lf 8389599349))) (node (node (lf 14027202705) (lf 102263507337270) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 98962489393204) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 1044959918052671508) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852565098911132447113276) (lf 1153012774138593302) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1279055281267048460) (lf 8926511182) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 105015911211163) (lf 5772001334) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870067985174806694) (lf 1044959919931719728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260709) (lf 140749300826160) (lf 3260709) (lf 3260709))) (node (node (lf 1035923583082487942) (lf 810742496698466348) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1017924579749298371) (lf 9150666026733141884986) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 15906676909) (lf 1044923083876270092) (lf 15906676909) (lf 15906676909)) (node (lf 3342681) (lf 8560081975002093977638) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1812045835) (lf 1080958476085460999) (lf 1153042464039993412) (lf 1812045835)) (node (lf 97318524510351) (lf 7527109347266800336942) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 138546921832544) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 7010438369321756573716) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 138547391594550) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 918833286473154612) (lf 103916265447589) (lf 103916265447589)) (node (lf 1567320846489067596) (lf 124805308432410) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 141304157634800) (lf 855771900465889306) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 12819062927) (lf 136348502524000) (lf 12819062927) (lf 12819062927)) (node (lf 8389107771) (lf 138546787385398) (lf 8389107771) (lf 8389107771)) (node (lf 132506789388489) (lf 1022425979681292348) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309873) (lf 140750106132540) (lf 3309873) (lf 3309873))) (node (node (lf 15637749927) (lf 837764094462738476) (lf 15637749927) (lf 15637749927)) (node (lf 98531217785703672605851654) (lf 1117004865827684428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194287) (lf 7305739392490930634764) (lf 16175194287) (lf 16175194287)) (node (lf 3539303) (lf 1153022671488221232) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 155659) (lf 3391851) (lf 8117414165925346115632) (lf 155659)) (node (lf 15637815465) (lf 9297996777246626889772) (lf 15637815465) (lf 15637815465)) (node (lf 126457260597382) (lf 1080976068271931468) (lf 126457260597382) (lf 126457260597382)) (node (lf 13577312605488510992432) (lf 1153022669072302092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476770955) (lf 1135001672419213319) (lf 8117540284307098763344) (lf 11476770955)) (node (lf 131404458762415) (lf 8486340039101441851438) (lf 131404458762415) (lf 131404458762415)) (node (lf 61028331806735) (lf 9150666049822886068324) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523800679) (lf 747685509006147604) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632912558071889926) (lf 9060728886) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 6936804533563976614036) (lf 9298077846437966217268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332555800657) (lf 1044959918455324698) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162371) (lf 6494001596149522546714) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 9060728928) (lf 1564823) (lf 1564823)) (node (lf 8389107757) (lf 1117019159478976566) (lf 8389107757) (lf 8389107757)) (node (lf 9150666052579048063176) (lf 140750239850558) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522869) (lf 990896382364319806) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3424633) (lf 8117414170323392626744) (lf 1597603)) (node (lf 12550758563) (lf 1135001672419491884) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 138546787303502) (lf 15638012103) (lf 15638012103)) (node (lf 141303419314385) (lf 1153042460281896972) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 918828891447050372) (lf 1035923580867362862) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288702993) (lf 1080959575597367342) (lf 3288702993) (lf 3288702993)) (node (lf 114912656949392) (lf 1022401787203895308) (lf 114912656949392) (lf 114912656949392)) (node (lf 136905775456473) (lf 7010591491709087449108) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393365) (lf 1116994971229945914) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136309) (lf 1116991671688233012) (lf 66524279136309) (lf 66524279136309)) (node (lf 107598678076773038304280644) (lf 1022413883442593828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 8117504225823265783834) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 1135033558861054054) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341815) (lf 102260353384506) (lf 4228341815) (lf 4228341815)) (node (lf 1941731) (lf 720654015100207116) (lf 1941731) (lf 1941731)) (node (lf 3408193) (lf 1044953871544025176) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 3408255) (lf 7674701321951836094524) (lf 1237127)) (node (lf 95119232770189) (lf 1026915281496997932) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 126450683084886) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 846764700405825550) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1035926877187244037) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026295952) (lf 8855473078959908634670) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 134155184308372) (lf 1022401787338113038) (lf 134155184308372) (lf 134155184308372)) (node (lf 9187586568371679461560) (lf 747685509140365334) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627467) (lf 8926265422) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 1116994970222805046) (lf 1531963) (lf 1531963)) (node (lf 131407277777063) (lf 1022435873809694758) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195163) (lf 990883188224786470) (lf 3195163) (lf 3195163))) (node (node (lf 56628540203047) (lf 7527055302971760164908) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441185969646010416) (lf 1116994970223116346) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 7315693645) (lf 1153006176397639692) (lf 7315693645) (lf 7315693645)) (node (lf 3490125) (lf 1153022670682914852) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253509) (lf 94566926106668) (lf 8117450202418946539582) (lf 1253509)) (node (lf 8707709974640019669132) (lf 9150395804158429397038) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 1135032458745249888) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852564533) (lf 7674692289463813898254) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812127763) (lf 8926117942) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 7527109350565335220276) (lf 33538661720085) (lf 33538661720085)) (node (lf 136354006106264) (lf 1022408384944848918) (lf 136354006106264) (lf 136354006106264)) (node (lf 1153060609204256956) (lf 7010609507207108591638) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10805797007) (lf 131950321729622) (lf 10805797007) (lf 10805797007)) (node (lf 855786745484361882) (lf 8456355894) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 62129454243913) (lf 1022424879901212728) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227943) (lf 972878685319921720) (lf 3227943) (lf 3227943))) (node (node (lf 3825541159) (lf 918828887084285996) (lf 3825541159) (lf 3825541159)) (node (lf 13758931139) (lf 1135009369135480890) (lf 13758931139) (lf 13758931139)) (node (lf 7584211047) (lf 7674584201973245181964) (lf 7584211047) (lf 7584211047)) (node (lf 3440993) (lf 1153022670817132582) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 7674701315354766327856) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 918828888426643500) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 1026932873683042380) (lf 5436416071) (lf 5436416071)) (node (lf 141303419363561) (lf 7969840193544191967244) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13624270987) (lf 810743599364210734) (lf 1153049062720471132) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 837765196658720814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182758518798) (lf 1135032458879664228) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7986798647) (lf 855771900063236116) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 102263641718842) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 1080962874132250676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193520556769360) (lf 124806382223408) (lf 193520556769360) (lf 193520556769360)) (node (lf 3416479) (lf 1153018271965249562) (lf 3416479) (lf 3416479))) (node (node (lf 1335331) (lf 1080989263820882020) (lf 1335331) (lf 1335331)) (node (lf 8389107765) (lf 131949851967542) (lf 8389107765) (lf 8389107765)) (node (lf 9150666052578913616040) (lf 1022435875822960708) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522871) (lf 990899680899203140) (lf 3522871) (lf 3522871)))) (node (node (node (lf 303109) (lf 3539321) (lf 8117423177522647384120) (lf 303109)) (node (lf 24741897609229) (lf 1080958476085805100) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564335817) (lf 131948912312398) (lf 14564335817) (lf 14564335817)) (node (lf 9445818464107210014928) (lf 6493920524759159963662) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9961448974183116652550) (lf 1135002772669693998) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91882494582086001678942224) (lf 95663954772014) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839151123) (lf 792710506875322380) (lf 5839151123) (lf 5839151123)) (node (lf 141303956283609) (lf 7010609506107596963860) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14564139161) (lf 102263642112058) (lf 14564139161) (lf 14564139161)) (node (lf 3825639449) (lf 8855473082258443518004) (lf 3825639449) (lf 3825639449)) (node (lf 128108474179749) (lf 1022424878559035428) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293455) (lf 792723705108496420) (lf 3293455) (lf 3293455))) (node (node (lf 125906229436579) (lf 126452897923174) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341879) (lf 1116994970222968890) (lf 8523341879) (lf 8523341879)) (node (lf 1958091) (lf 7010402336126691033100) (lf 1958091) (lf 1958091)) (node (lf 3522881) (lf 140753058922600) (lf 3522881) (lf 3522881)))) (node (node (node (lf 204805) (lf 3539327) (lf 1153025970828460092) (lf 204805)) (node (lf 130304007577765) (lf 9298239971626505338924) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 8456503382) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 990879888481943566) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 1116991671687872519) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 9298276001523035996206) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1022424877082640398) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 855771900197453846) (lf 1040507) (lf 1040507))) (node (node (lf 4093861901) (lf 126452763508814) (lf 4093861901) (lf 4093861901)) (node (lf 94905178124558541550600218) (lf 112155958018102) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135805726941351) (lf 846773493613166640) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391773) (lf 846773497706807344) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120685952419553286) (lf 8412499018511429255212) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 175926021652528) (lf 8855464078357723643962) (lf 175926021652528) (lf 175926021652528)) (node (lf 7315497005) (lf 846764700271607820) (lf 7315497005) (lf 7315497005)) (node (lf 3490127) (lf 8560145024297365651492) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384593) (lf 94566926254124) (lf 1153035866567475262) (lf 1384593)) (node (lf 26941189316623) (lf 95662746550318) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 1135033558256894048) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712114357) (lf 1153025967741452302) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403111059) (lf 125353251864630) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 8486340042399976734772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1663131) (lf 1022421579084578838) (lf 1663131) (lf 1663131)) (node (lf 1720444884832141422) (lf 1153025968278323222) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12819112087) (lf 126450683084805) (lf 12819112087) (lf 12819112087)) (node (lf 499771) (lf 136347495612470) (lf 499771) (lf 499771)) (node (lf 108807751488355205353373736) (lf 1022435875017654328) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440941) (lf 855787294031331388) (lf 3440941) (lf 3440941))) (node (node (lf 7046766629) (lf 1026915279751790636) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 1080976068271784012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523735143) (lf 6936768482219049484300) (lf 8523735143) (lf 8523735143)) (node (lf 3539297) (lf 7969849215037097885734) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1153029268558086192) (lf 1138823)) (node (lf 3959775243) (lf 9150503889449974857772) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 9150666036628746534988) (lf 5973286981) (lf 5973286981)) (node (lf 141303419363505) (lf 7674701295563557027852) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155085) (lf 837765197128482862) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 8412634127599762243630) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1135033558391292006) (lf 62127843434573) (lf 62127843434573)) (node (lf 2039929) (lf 990879888884596756) (lf 2039929) (lf 2039929))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930775) (lf 98962489655348) (lf 34638441930775) (lf 34638441930775)) (node (lf 811075) (lf 124807724400708) (lf 811075) (lf 811075)) (node (lf 3178761) (lf 7010609509406131847194) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 125353252077668) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021037) (lf 918836584336949306) (lf 139100906021037) (lf 139100906021037)) (node (lf 892971) (lf 140752723689542) (lf 892971) (lf 892971)) (node (lf 3359035) (lf 990900780410830918) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3391869) (lf 7674737348549831868472) (lf 1351813)) (node (lf 33538124849165) (lf 1035922479141093420) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 1080989262411497550) (lf 1663051) (lf 1663051)) (node (lf 9445818464106941382832) (lf 6936651389728249266190) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11745239183) (lf 837768495663366196) (lf 11745239183) (lf 11745239183)) (node (lf 132503030849705) (lf 95665968037934) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443449541) (lf 1022425976460066828) (lf 16443449541) (lf 16443449541)) (node (lf 136905641107641) (lf 7674701299961603538964) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959644171) (lf 1035940071326973957) (lf 3959644171) (lf 3959644171)) (node (lf 136901614280873) (lf 1116991672091082804) (lf 136901614280873) (lf 136901614280873)) (node (lf 9003056068993060733092) (lf 140752723410980) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227925) (lf 990882088713158692) (lf 3227925) (lf 3227925))) (node (node (lf 6641602578041397330052) (lf 131949851967495) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705583) (lf 1035930175722405946) (lf 69823216705583) (lf 69823216705583)) (node (lf 1663147) (lf 6936642381429482881036) (lf 1663147) (lf 1663147)) (node (lf 3293509) (lf 6789194542823244169252) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598033) (lf 783720902222528556) (lf 1153030368875036732) (lf 598033)) (node (lf 103915460010125) (lf 1135001672554086444) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 1117024657037197398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859763) (lf 6936723447322287325198) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 98964973010996) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 918833285130797108) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 124805308383252) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 140748227002390) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6241296397) (lf 131948912164871) (lf 6241296397) (lf 6241296397)) (node (lf 105016045559979) (lf 1117004865827602486) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076870068535266394278) (lf 1022425978875985968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178789) (lf 972874287273410608) (lf 3178789) (lf 3178789))) (node (node (lf 783718705347707014) (lf 6862999537914772619308) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97322144410151951708749891) (lf 9150620990736868098106) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16175177901) (lf 936836692819181580) (lf 16175177901) (lf 16175177901)) (node (lf 3424599) (lf 6789194543922755797030) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646761) (lf 1035922481221517356) (lf 8560181070686570725444) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 1116988373153005614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 131949851967584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007269) (lf 1153040261392826382) (lf 2007269) (lf 2007269))) (node (node (lf 10182836929063844724740) (lf 131950321729590) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 837768495193604148) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510321741) (lf 1022435872735952918) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529086) (lf 792721505682587674) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1564833) (lf 131950321729632) (lf 1564833) (lf 1564833)) (node (lf 68723570860085) (lf 126450683084854) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789404841) (lf 855787289937690684) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440943) (lf 972880884343177276) (lf 3440943) (lf 3440943))) (node (node (lf 11342766245) (lf 94566456148012) (lf 11342766245) (lf 11342766245)) (node (lf 56630687883331) (lf 112156629188684) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523735087) (lf 1153018271025725452) (lf 8523735087) (lf 8523735087)) (node (lf 3408231) (lf 1153035864956862502) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335435) (lf 3424627) (lf 1153042462697816112) (lf 1335435)) (node (lf 11611234443) (lf 94564443078700) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1135019264740130892) (lf 7047159881) (lf 7047159881)) (node (lf 132507057856689) (lf 1153029266142167052) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 112711552835723) (lf 95666437799982) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719401) (lf 918829989951537198) (lf 3288719401) (lf 3288719401)) (node (lf 101553901350691461164236816) (lf 1135043453995942008) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13872496543863466033208) (lf 7010510426915794632724) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780631) (lf 1080966172666970117) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 98964502921268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1859747) (lf 124809335013468) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 7674701303260138422298) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 1080990363332509798) (lf 1351717) (lf 1351717)) (node (lf 138551150198964) (lf 8855355991966666555450) (lf 138551150198964) (lf 138551150198964)) (node (lf 811051) (lf 140752723837016) (lf 811051) (lf 811051)) (node (lf 3506491) (lf 990906277968969808) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3506557) (lf 1153042463234687032) (lf 188423)) (node (lf 97318390292645) (lf 94566456492076) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 1135039055815114830) (lf 1679563) (lf 1679563)) (node (lf 958547) (lf 6125012664882062114830) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 98964972617780) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 1116988373153349678) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443482261) (lf 1044959917515800588) (lf 16443482261) (lf 16443482261)) (node (lf 136904835801273) (lf 8117504222524730900500) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550627467) (lf 112159112544332) (lf 12550627467) (lf 12550627467)) (node (lf 136351858458776) (lf 102260353220662) (lf 136351858458776) (lf 136351858458776)) (node (lf 108203214782563847118798918) (lf 1022421580158320678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227927) (lf 846768000148668454) (lf 3227927) (lf 3227927))) (node (node (lf 8412526040113757855876) (lf 136347898544135) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228358201) (lf 102263037804602) (lf 4228358201) (lf 4228358201)) (node (lf 8389533805) (lf 7010438364923710062604) (lf 8389533805) (lf 8389533805)) (node (lf 3342663) (lf 1153018272636338212) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253511) (lf 837764097751072812) (lf 1153035866433257532) (lf 1253511)) (node (lf 6936768500368374268044) (lf 810743596210094126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 138546921832534) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121131109) (lf 7674638246268285353998) (lf 8121131109) (lf 8121131109))) (node (node (lf 7674638256168252850316) (lf 112155286749189) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 837768498751226002) (lf 1080962874132054068) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12691792317210438467608) (lf 140752723279892) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224719037) (lf 7010555464011580047382) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1279072875734843404) (lf 9060728910) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 855787295844221098) (lf 6443089974) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1908841) (lf 140749300326448) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 846777895753318456) (lf 3309861) (lf 3309861))) (node (node (lf 1035923583015338118) (lf 810742497369554988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 9298239979323086733370) (lf 1613893) (lf 1613893)) (node (lf 16980484301) (lf 140748226920460) (lf 16980484301) (lf 16980484301)) (node (lf 3277149) (lf 1153018272770555942) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1812062219) (lf 1080958477629521964) (lf 1153049061109858372) (lf 1812062219)) (node (lf 105015240155303) (lf 837765193437495342) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 8855473108646722584676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 720660612706942996) (lf 8523817079) (lf 8523817079))) (node (node (lf 810731505810817156) (lf 138547525812278) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 8412634130898297126964) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810637) (lf 1022408385213284378) (lf 1810637) (lf 1810637)) (node (lf 17249042680) (lf 936836693758705690) (lf 17249042680) (lf 17249042680))) (node (node (lf 1269903) (lf 138547391594592) (lf 1269903) (lf 1269903)) (node (lf 4094074925) (lf 8456503350) (lf 4094074925) (lf 4094074925)) (node (lf 136904835899593) (lf 1044959920737026108) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375413) (lf 882809991307231294) (lf 3375413) (lf 3375413))) (node (node (lf 11879653541) (lf 837764095133827116) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 1135019264605601868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911023) (lf 7674674273965792755724) (lf 16040911023) (lf 16040911023)) (node (lf 3211625) (lf 7010609521500759752752) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286731) (lf 3457387) (lf 1153024870511509552) (lf 286731)) (node (lf 15637881001) (lf 837764097147093036) (lf 15637881001) (lf 15637881001)) (node (lf 126457193447558) (lf 1117004865827766348) (lf 126457193447558) (lf 126457193447558)) (node (lf 111225344864161882050265136) (lf 7010609501709550452748) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624254603) (lf 1135001673158066220) (lf 1153040265822011472) (lf 13624254603)) (node (lf 131403519221903) (lf 8855274920576303972398) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 9298240002412830916708) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523800663) (lf 792721505279934484) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 918836587491065914) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 918833288486420532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1585320401323098192) (lf 140752723329050) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195139) (lf 7010510430214329516058) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 1035953265466703877) (lf 1564815) (lf 1564815)) (node (lf 1024061) (lf 126452293746742) (lf 1024061) (lf 1024061)) (node (lf 9150666052579048063144) (lf 140752723623998) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408183) (lf 1044939577892864062) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8560136028093227171896) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 94566456344620) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 8456421454) (lf 14027399365) (lf 14027399365)) (node (lf 141303419314353) (lf 1153049057351761932) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 918828891648401540) (lf 1080959577006932014) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703085) (lf 1116988373153202222) (lf 7583703085) (lf 7583703085)) (node (lf 131955422757008) (lf 124805308317708) (lf 131955422757008) (lf 131955422757008)) (node (lf 136905775456441) (lf 7674674278363839266836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877013) (lf 1135009369605242938) (lf 14563877013) (lf 14563877013)) (node (lf 3825655833) (lf 1135006070466150452) (lf 3825655833) (lf 3825655833)) (node (lf 107598678076773038304280612) (lf 1022418281489170468) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 1153035864151556122) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414894044227608580) (lf 1135033558995271782) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 102261024473146) (lf 4228341807) (lf 4228341807)) (node (lf 1941707) (lf 6124958620587021942796) (lf 1941707) (lf 1941707)) (node (lf 3440961) (lf 140751985180760) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 3441023) (lf 7969849227131725791292) (lf 1368199)) (node (lf 103915460059277) (lf 8855473077860397006892) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 131948912312406) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 855771899660582926) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 1035926879268028468) (lf 5436219409) (lf 5436219409)) (node (lf 1080961228892078224) (lf 1035923580263383086) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 134154915709076) (lf 124805308334094) (lf 134154915709076) (lf 134154915709076)) (node (lf 9445854497302006923448) (lf 792721505414152214) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1812111373) (lf 9060483150) (lf 1812111373) (lf 1812111373)) (node (lf 34638710399003) (lf 1135009369000722486) (lf 34638710399003) (lf 34638710399003)) (node (lf 135805324288199) (lf 1044959919260631078) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244315) (lf 1044926383753330726) (lf 3244315) (lf 3244315))) (node (node (lf 88858040197222780681601030) (lf 783720898397323308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441185969646010416) (lf 1135009369001033786) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 7315693613) (lf 747685508469276684) (lf 7315693613) (lf 7315693613)) (node (lf 3359055) (lf 7010609514903689986084) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384581) (lf 94563771711493) (lf 1153029269497610302) (lf 1384581)) (node (lf 8707709976289488437388) (lf 810743598894448686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 125352782102624) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980582645) (lf 1153024868229808142) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659219) (lf 8926183478) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 837768491972378676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810635) (lf 1022413882503069718) (lf 1810635) (lf 1810635)) (node (lf 1153060609204125884) (lf 1153024868766679062) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12819112091) (lf 9060728918) (lf 12819112091) (lf 12819112091)) (node (lf 1548349) (lf 6443155510) (lf 1548349) (lf 1548349)) (node (lf 66528037642341) (lf 891813887933464632) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260711) (lf 990893083829436472) (lf 3260711) (lf 3260711))) (node (node (lf 7046766631) (lf 94563234922540) (lf 7046766631) (lf 7046766631)) (node (lf 15369543875) (lf 112155958034508) (lf 15369543875) (lf 15369543875)) (node (lf 8523751535) (lf 1153011673955860492) (lf 8523751535) (lf 8523751535)) (node (lf 3473761) (lf 7010609516003201613862) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 7969849220534656024624) (lf 1138821)) (node (lf 3959791659) (lf 8412634126500250615852) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 8855473095452583051340) (lf 5973286983) (lf 5973286983)) (node (lf 132507192074449) (lf 8117414146134136815628) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476885643) (lf 810743599498428462) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 918829986730311726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920480632667160590) (lf 9298240003512342544486) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986667575) (lf 891800697082265620) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 102263641784378) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 1116991671688085556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585320401323098192) (lf 124806919094328) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3514795) (lf 7010591495007622332442) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 1117018060839911524) (lf 2617548835) (lf 2617548835)) (node (lf 8389107757) (lf 136347898544182) (lf 8389107757) (lf 8389107757)) (node (lf 909421) (lf 1022438074846249028) (lf 909421) (lf 909421)) (node (lf 3178809) (lf 140750643003460) (lf 3178809) (lf 3178809)))) (node (node (node (lf 565253) (lf 3187075) (lf 1153025970560024632) (lf 565253)) (node (lf 33538393350181) (lf 1135001672419557420) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 136347495694414) (lf 15638077641) (lf 15638077641)) (node (lf 9445818464107210014896) (lf 7010429358823966933006) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9961593089371192508422) (lf 95666438127662) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524526761) (lf 1080959575597432878) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832836805) (lf 1022413881831981068) (lf 14832836805) (lf 14832836805)) (node (lf 141303956283577) (lf 7674692292762348781588) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7969822190145161576596) (lf 112159112151116) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120639541) (lf 1035926878798266420) (lf 8120639541) (lf 8120639541)) (node (lf 9003074085041039229124) (lf 1022425978070679588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326223) (lf 828752502127525924) (lf 3326223) (lf 3326223))) (node (node (lf 99517413531813) (lf 1135039056419192944) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 1135009369000886330) (lf 8523341871) (lf 8523341871)) (node (lf 1958059) (lf 720657313635139596) (lf 1958059) (lf 1958059)) (node (lf 3547567) (lf 6789149506826970382372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598021) (lf 783720896249823237) (lf 7674728343549600366652) (lf 598021)) (node (lf 103915728511117) (lf 1080958477025542188) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140365) (lf 1035953265466703958) (lf 51132727140365) (lf 51132727140365)) (node (lf 2007219) (lf 1044923084010487822) (lf 2007219) (lf 2007219))) (node (node (lf 14026940559) (lf 1116991672695062580) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 1116988373556199470) (lf 3959873587) (lf 3959873587)) (node (lf 65426915254295) (lf 1022431474152505358) (lf 65426915254295) (lf 65426915254295)) (node (lf 1007675) (lf 936836693490270230) (lf 1007675) (lf 1007675))) (node (node (lf 6241345549) (lf 126452897726542) (lf 6241345549) (lf 6241345549)) (node (lf 94905178115550791936065562) (lf 112156629106742) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 131407143297191) (lf 1022420481317765168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473693) (lf 855780696961564720) (lf 3473693) (lf 3473693))) (node (node (lf 127004935774371) (lf 9150368781461153497132) (lf 127004935774371) (lf 127004935774371)) (node (lf 175925887434800) (lf 9298185936127558189114) (lf 175925887434800) (lf 175925887434800)) (node (lf 16175177957) (lf 855771899526365196) (lf 16175177957) (lf 16175177957)) (node (lf 3244369) (lf 1153025969217847332) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646737) (lf 1026915281966759980) (lf 1153040264614051902) (lf 1646737)) (node (lf 34637904994319) (lf 95663283421230) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 126452293746784) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980549861) (lf 1153029266276384782) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 126450682740741) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447603) (lf 8855274923874838855732) (lf 103916265447603) (lf 103916265447603)) (node (lf 14765605018) (lf 1022424877619511318) (lf 14765605018) (lf 14765605018)) (node (lf 14093884496544902529086) (lf 8117504223624242528278) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1319063) (lf 126452763508832) (lf 1319063) (lf 1319063)) (node (lf 8389107771) (lf 138546787303478) (lf 8389107771) (lf 8389107771)) (node (lf 132506789404901) (lf 1022438074040942648) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457325) (lf 882808891795603516) (lf 3457325) (lf 3457325))) (node (node (lf 3825606697) (lf 1080958476085542956) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 1117004865827618892) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 7010555458514021908492) (lf 7449927759) (lf 7449927759)) (node (lf 3424613) (lf 8117423167627042734118) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1153030368069730352) (lf 1204359)) (node (lf 11745468587) (lf 9298077842039919706156) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 9298239989218691383372) (lf 7047028805) (lf 7047028805)) (node (lf 132507191877809) (lf 7969849200743446724620) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5167751181) (lf 837765197262700590) (lf 5167751181) (lf 5167751181)) (node (lf 1450033) (lf 8855355985369596788782) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 9298276037806919712880) (lf 62128917192783) (lf 62128917192783)) (node (lf 66527500640313) (lf 1044923084413141012) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893717) (lf 1026922978682372154) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 1080962874132316212) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876195) (lf 124807858618438) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 7674692296060883664922) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 125352782102535) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 918836585008037946) (lf 139100905971885) (lf 139100905971885)) (node (lf 909411) (lf 1044959922079203408) (lf 909411) (lf 909411)) (node (lf 3391803) (lf 1044943975939375174) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3416479) (lf 1153035866164822072) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 1080958476085887020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 125352782102606) (lf 5302231115) (lf 5302231115)) (node (lf 9445818463007429755056) (lf 7305586271203111387150) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11745222795) (lf 918833285130780677) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849681) (lf 1026916379263762478) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564237461) (lf 1022431474018287628) (lf 14564237461) (lf 14564237461)) (node (lf 141303956185305) (lf 7969849205141493235732) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1270046982567772170) (lf 1080976069681348684) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 136901614280857) (lf 1135006070600597556) (lf 136901614280857) (lf 136901614280857)) (node (lf 9003074083391570215076) (lf 1022413883576811558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 1044925284241702948) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 1135043454465704056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216672815) (lf 1080966172667199546) (lf 69823216672815) (lf 69823216672815)) (node (lf 1071986468854513834) (lf 7231790286609372577804) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3342661) (lf 6936768495413189017636) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605869320014184452) (lf 810742499852582956) (lf 7969930291925018607676) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 6862999539014284247086) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 1135039055815114838) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 135256306630834) (lf 1153012773601722382) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 11879587985) (lf 98964502642695) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 98961281433652) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 1022421578950361108) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675216444) (lf 6936723451720333836310) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6241624085) (lf 136348368306254) (lf 6241624085) (lf 6241624085)) (node (lf 105016045559963) (lf 1135019264605519926) (lf 105016045559963) (lf 105016045559963)) (node (lf 8781695141208057757862) (lf 1022431476434206768) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195173) (lf 990888685782925360) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 7527082324569524437036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 9298194943326812946490) (lf 13356277955) (lf 13356277955)) (node (lf 16980484325) (lf 972865489838211084) (lf 16980484325) (lf 16980484325)) (node (lf 3178841) (lf 6936768496512700645414) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7379454317793767374980) (lf 1035922481355735084) (lf 1153030369411907652) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 1135002771930923054) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 1135043453861691488) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443547829) (lf 1153049057485979662) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876947) (lf 136348368306230) (lf 10268876947) (lf 10268876947)) (node (lf 103915996995733) (lf 918833285265195060) (lf 103915996995733) (lf 103915996995733)) (node (lf 8389402717) (lf 1044959918186889238) (lf 8389402717) (lf 8389402717)) (node (lf 141304224751857) (lf 828750302701617178) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12819062935) (lf 131948912312327) (lf 12819062935) (lf 12819062935)) (node (lf 4094124077) (lf 131948912312374) (lf 4094124077) (lf 4094124077)) (node (lf 136904835915945) (lf 1022421581634715708) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457327) (lf 990895282852692028) (lf 3457327) (lf 3457327))) (node (node (lf 11879653543) (lf 7527109346167288709164) (lf 11879653543) (lf 11879653543)) (node (lf 56630687948871) (lf 1035940071327055948) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 6936804511016068513804) (lf 7449731119) (lf 7449731119)) (node (lf 3424615) (lf 7010591507102250238000) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1153049059767681072) (lf 1597579)) (node (lf 11745452195) (lf 1026915279751987244) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 6443155534) (lf 13490512069) (lf 13490512069)) (node (lf 141303419347153) (lf 8117504218126684389388) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 112711552868493) (lf 95666572099630) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719377) (lf 95663283617838) (lf 3288719377) (lf 3288719377)) (node (lf 132505178579145) (lf 1022395190134030348) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303956300009) (lf 7010555462912068419604) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416393367) (lf 1080966174076698682) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 1026919677798645812) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876069) (lf 127558583844968) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 7969849208440028119066) (lf 3326217) (lf 3326217))) (node (node (lf 55528894341157) (lf 1117019159478976517) (lf 55528894341157) (lf 55528894341157)) (node (lf 138551150198956) (lf 9150503897146556252218) (lf 138551150198956) (lf 138551150198956)) (node (lf 614443) (lf 1044959922884509788) (lf 614443) (lf 614443)) (node (lf 3522875) (lf 1044949473497514064) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3539325) (lf 1153049060304551992) (lf 319495)) (node (lf 103915728511147) (lf 8855464070661142249516) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980235) (lf 131949851967566) (lf 13758980235) (lf 13758980235)) (node (lf 958515) (lf 6493947546356924235790) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 98964972765236) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026328744) (lf 1135002771931267118) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16443285653) (lf 140752723214348) (lf 16443285653) (lf 16443285653)) (node (lf 9445854497302812360920) (lf 1153035863748902932) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269899) (lf 112159246762060) (lf 1269899) (lf 1269899)) (node (lf 1116994424494424216) (lf 102261024309302) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 108203214782563847118798886) (lf 1022424878693253158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277079) (lf 855775199403425830) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 138547391611004) (lf 1368103) (lf 1368103)) (node (lf 4228358193) (lf 1026922976333529146) (lf 4228358193) (lf 4228358193)) (node (lf 7584194637) (lf 720660612170072076) (lf 7584194637) (lf 7584194637)) (node (lf 3375437) (lf 7010591500505180471332) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384583) (lf 918828887084204037) (lf 1153040264479834172) (lf 1384583)) (node (lf 8707709976289488486564) (lf 810743596881182766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301387) (lf 1035953265466703968) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121131061) (lf 1153018271159943182) (lf 8121131061) (lf 8121131061))) (node (node (lf 1204243) (lf 112159112134710) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1116991671687888948) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495359512) (lf 1022401787874983958) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224653501) (lf 1153018271696814102) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478164998019837231116) (lf 8926265430) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 855787295844221082) (lf 131948912164918) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 62129454243941) (lf 140752723509296) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326245) (lf 855785095008075832) (lf 3326245) (lf 3326245))) (node (node (lf 1384489) (lf 8412526040109193527340) (lf 1384489) (lf 1384489)) (node (lf 11953832472922519257092) (lf 1080966173606936634) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16980484269) (lf 6493992581253686394892) (lf 16980484269) (lf 16980484269)) (node (lf 3318163) (lf 6936804525309719674918) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885804043) (lf 1116987274514333740) (lf 8117504250012521594950) (lf 2885804043)) (node (lf 97318524477583) (lf 837765193974366254) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 9150621013826612281444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 6789095454835348815892) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 8456159237) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8486421107193269551156) (lf 101716973625493) (lf 101716973625493)) (node (lf 2072797) (lf 1022418280818081818) (lf 2072797) (lf 2072797)) (node (lf 17249042672) (lf 972865490777735194) (lf 17249042672) (lf 17249042672))) (node (node (lf 1564827) (lf 138547525812320) (lf 1564827) (lf 1564827)) (node (lf 499765) (lf 1135032458745249846) (lf 499765) (lf 499765)) (node (lf 136904835899561) (lf 140752723607612) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391797) (lf 891817190561988670) (lf 3391797) (lf 3391797))) (node (node (lf 12416524453) (lf 8412553061706957799468) (lf 12416524453) (lf 12416524453)) (node (lf 109964519030918) (lf 112158642454604) (lf 109964519030918) (lf 109964519030918)) (node (lf 1974385) (lf 7969822179145682452492) (lf 1974385) (lf 1974385)) (node (lf 3309929) (lf 7231970450385677025328) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p38277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d628f9c995133201da8f8d09d078d47be0968076a3db093c1cf51eb856647a62fd8290a3cf0f5c26051e5870e3dda89dc4ff22751f5641387d4a3c741e42918fd0a3c31fac3e651df8f5e1e7a8eec8150ff145062d091410f3544fe36783b3227d476e1648656a3b321043ca91d78d9a1bbc3218348a3ab210c42086eca3a70dec85351d1894e20ca8e7c6cf074a44fa8e6c6e50c9e0d728e5d1610b6d47262e091508f831f048e3c8370fc546268c48834a38b1f8428547c79066210c3e351438a26450a8e1c6850bda1bb28e0c5b109dd46fe1fb853ca37b05041b051bb89ea173404b90c2a3730a9c84a51b784060d0a8dac8430f4546ce2fa9190a3630e148d7c299079546b62158076a35710f427e84eea2d746941b184ef05b245aa8d4c5d10e01469e38d8056a34b16d427747938fbe1e4a389c7130ed5468e2f386eca34317ec3194807900e16828cfc6cb0d0e1bc28cec31715bd1c363868834a337125430451998cc2465e38988330da9465611085b6a3270fac23a51918d9a1bca8c7c227231b05141b1518b8f82462638687e30a15461e2f986f2a30b1b2c2e5838505321b648c1c3cb230320d441b87a48fd31a24378470f8e1e1fa28bfc5e70d121bb28bec14106c545ce33884c48587172c8b986ec857f0b0c03682bea2f717d43668689076e1bba8bcc6cd0da645de8a391758d9a1a142f686ee8a83144c2a05173a28e1b628b8c1fb03ea14c28b7c5190a3a075a401c713100616828b6c6db0b4220cc4218802a2d70b6c2218441004d45a621f843b004d459e1ca85df04bd45961538604a2c7451442351618a361474013515f8d0e1bb23e1c8150f8545762e08495086e025c22c413d827204f4013515b8c0a456641a8837101d3efe0f981ed1f7d455e84d880ca2ab179c8a9c6cd0ddd45461538608a29f088489e514d8a2e19bc2eb8530a29706640ee514984420a428a3d1371081451641387f6867b0cf42d0514387ee15028a0c815100d44fe1678348a27b05041b246ed8d9a1bb289dc6710dc544e642088430f7d44de42188328eef20543bb513583aa17f40ec5133808e07542fe90e6a26300c489580fc8e37202c38d512f87ae10022a2c0470a8a0a040eb430f806a07d40c881b8860b0c14327830ea25b035c0c540a18062093c050512b81d6195a894c2d306b9449e2fd80a70142174c04382230b6d3e6e8938f93081a3e6a7cfc41d08323e7a893c40f08323e42892c033024a01da891c54b084a43f22a7c5190a9e16da890c191036d447e33c830887b301241ec511d86f2429a88dc5170a360fb288ccf7f08223e1a88bc1f703ea097a88acd17081a34621ecc3d907fd444e84784052223107c2108474a21f086c2db50fd808e43f2886c1f103da3cb2885c04703f201da884c0e901f9441e27685b6a20b03a409280fca20743a40519101842e178487fc43d0b6d43f60ec8025080543ee21084a8a1f3189425550f78092109403b50f59f5a18047d050f3849e0b1a878c25521d143be07482ff01f943b687480a321d7178412f50e9806202823abc8310ead439e0fa804703220762872c27d21bb011c0fb81daa177175c33786e498a710bc03b45918b221b6c41987130f2a206c1a4859d0c9116462c885950c920d2461cc81d104e1e62607d0b30b3e116a562cc910d9a2b141d18b830d121bc442088450e261c343d187e110661e5c8728c0f21762f4c6298c8f21ba30e2872c3a3026205045e982cf06da0d2a871c13b027e009a253c8430f290d4636682cf0d120d4485c86ee8947128c03784a6981f13d486d843d181d430e24990ab886e1162629c4f706f61b6436b90990b72170c2e486590cc6430c5234ac599222b143d187131082314a596d0411c0e11348224ac599222b145e98b2d02620db41d486cd214e323c87190ab0f2e1c344228c52a1c705a47b64b2d99220ea41b68b2d18a6210461c87130fc2437686e843d181e438627a90df8926142a86ed0db0a16124c607850109dd436e27884ee965b32443668c8f09ee314c42088450e261c3441987970dae18fc8624ac582822cb41b28221158a0ebc86c8b2d148e086c1b250bb8d9a0e8c1dc8ac5165a4364523821b06c60e5485d8c8ea1b30a6484a50b38b9a42ca86bc6cd076a17d410886f321720d32856c5110cca171c8564b2d85a62cb45c1837f075a435619183c8a1a70b4c18650d18a2e14ba867c5a90dd543360ce8297046d314e3668c5318721a1c2f986eca19710f427747ad909a0f2c388c7110f59432684d87e0a18f0b4c32b50c58db216541a450c3965a31f460790c1836642fe28b83eb0a6d42f633185cb07161b5285dc3670dae1b6433185cb165a0e4452350b58d9a42ea853c6cd216a1c4c41990a70f2e1c3442290bb8de21bcc31c858f0da9429e1a5863f214d42e642290b7906e1e5a85ac6cd0f2a21041a586430de142ce04b823aa1630b341a450af89fe1baa856c19f0a5142ae1b3834d0696083c1668a47072e2cb2854c4930a0d429e1a685950da920162d08845067b20dc402433b867a01c419d50a58cb6172436a50a389b21a04850c65f065e1a7284fc2990bea0ebc1e386ef213b1e8c84dc843108142662e5838f0db1425e33886eaa12b0e0c1e550938e1e212a848c383012e3732847c3d9080d161e21b83f7091116162c280750b0d) (ReplayFast.packedGroup 6 0x170c33086d5106a20dc3fdc7a507910f163798059078a44f411087fb006e14bc46085c30cc2210434888c724aa22ca420c6f300b20f1489e82210ff61b2c01b852f118219842e186d51066210c4208797233248e403280670c9e22cc19c83ad0d8245d42b988c6a3330e8c8ba88c70a3217c289ec8d50ff30ee411082d322791dbe40a876e8ee70eb481743c580b2019416f806706721bcc1c0879707420f122f8c5fb0ae6155413e9246878b00cc01a8fcb1d660b8c81440598de600dc2978059078a14641dd85f12486361a1e2c0590a321bcc01b852f0ee61fe41e24faf99aa329c451c14719f51fee018803506ce0e148da826510ad1dce02c85190de600dc2979257006e14bc28c87fa80b31bcc01b852f1f5e1dcc92980590026019c92181d50776493c7f891991142225445185c30cc20dbc3ba5199a3320dbc48c81c511b546662fa86cb1fd61a240e286ef131221042e19198a4a71dcc01b852f00b2004c03381d5249e1fe63fc8fb3875a0ebc44847f980b2019c00981d50ff22284451888d0b8619848da83670ee91fe63658033006a1fe446388f10cda0b4c8da868906160d9c1c88321213e21d23fcc5f5006600d434291751082212442188150f461fe47d9866d05a646d41858367240f0c841e44fb3918222cc0e28fb2a36b00cc01a866d21a53fae476866124a51dce3b9805900ce004c0ea924f006e14bc2f8c05900ce004c0ea8035006e2404457899513560eec49583ab0a2217c434681c51fd63ec41b782110a46473c903853e8ee70164033801303aa493c1e2c033006a240445788d513560eac33682d30be20714186830b06ce0e441908889041a0a6413a83c5236a1dca92ccef51d0e051c6e44faf8de600dc29780590026019c0ea924f1f5e495e331838124ae0e0433186cb075e17d4929868906461bbc84ed09d0791495e45088911146170c92ac3ad0ee9494e47688f10b861dd27d7c05900ce004c0ea924f006e14bc3fdc06505be019c19c80590026075448088af132a1e364d583ab05960c8c28885f10d1a07147d7831b0aba1e3429f87af0ff5494610891ce8daf1b2c36b50b1842242c2927c5730d22489a926c23f0b6d492e0df829704e9492674c8ddd028e3c0a923c57323b317e431751378daa44dc8ec5241a482412a922d0730a46419a3e5c8150f95490e1d783a9112949062919040a32f37340a38ef8a2ef465c3ca47f7907e1c441e347758d9645dc36a46f38fee195432686f30aba00dc2978993006600d43ba8797110623ec3f888d106161af426347f1833e1fc23b6c19f0ed91fde3fb923f80ca48f6031818aa4630b7432b5229909a45d23fbc7f711f648c401a92291e6548c601b852f13261bcc2ae87750f2e220c3fb88fb0fe2234491e8033006a0ee4918839f06091fc62e385110cca0df416583230a4e0ba43c1c7f1102a1e0a91ec5c70a221964336852711a21fc41be82cb064620543c182e8a4730e841ae47f78eea1e5c44185fb0de600dc2978993006600d40cf88d10cda23ec3fb863324720c2c32982d30d86249c3fa879510861f840cf88d10cda13542488033006e25f4287923b89e2132291cc883033e234433692318d7a00cc01b84c68fef1bcc2b980370a5e264c3ba8797110617ec47d89a50fee48a61d689be8fef171c2888f890fee23ea8a0d22507891fde13c83b90b6e249c4df84350d9e083c3fa85ed22811fd6107836b239d1e5e01880350566085c130476d8cca14442e38299041a0df429382370fde209c3b647758de615cc4d288ab0be2157401b852f1326144491488fb0d1a071429f87f50fee1fe441b8827102a1e5c3ba878b246e234491c92311106488e14c9222a47322ac0318031006a019c14b82bd04ea082c10882650722249a91bc2cb06460c6a91ac5af0c6530e661c8648a467210c3b95231806200d413082670416086c1b38927239e23ea917c19f1a5148b60f08d46a45709ec1418364a4530ebc4df4fe18b5e09827d7c035006e3ebc7f185231fc1489e2fc85548de71bcc4df5225894e1e8a379c6f312b13fce0198037098e132426a84f10a0d3ece2888035006e3ecc29f85231fe5488e10682748de7488c2fd86f30c59488e2f986cd115623ec34483b70dea210442187a311560edc379862d0c6e16bc91146f380c601a437984a48a5f145c29747c98fee209c3e446f392fa2564248843d0de514be33485790a5d488e0318031006a019c14b82bd04ca48861b383ca8de717cc3668031006e11f491091c30de61bb44d283af0cf614642b985f90aaa22ac31782770b6d488627891c59082210c8e2521f902a1fc290ec5ed0a791c6640f871900ad486e1678b7ca3f3015c8fc81a0a43319842e1851106160c240ce83670a4e1b5490bc7ef104e20e290ac27d03ad484e90192010d851f5e3eb873b905e1cea900c1292401250624184cd12811cce41887328e5b1dec3ef872ca4230384083520fa3fe4814568520d874a2e428fecb4723fa2e42570c2cd059e2b823c4c8270f11482e332881d904e2074324477f906e1dfa392c82f0e4948261d483ad168d481e8ee879aa40b0ec45c8472190621c82901c12b2403035c03b51ff876647f61da8a7692d725a44b58076a3f7015c0d191f98eae1c5a3c3d0b70f0d1c6e02b871b0fb147de17e839ca3eb010c14a4759903e)) (q (ReplayFast.packedGroup 6 0x4b063ed8798a57f432428452bd899204ac21484e4a577170c33086d2a573086c89452b7810a43a295ac1a904bd4a7e348929ea24f15c489352b38b960e1436a52b189b21422957c55d07de154a94fc571253d4ab61c686d4a43b2114386921ca53f154c2ac85a30bfa45c494f81d4a55713fc26052a98b8619841c386d4a54f451c36a52a585924662951c5fd0aa54a860ca81b4a53f0644298529d87ae0ffa94dc4fd24ea449c1f5843109ca049c264520189e64864249920110794a6636a91d106954a5e0fd81d4a52b0bcc07e5293871a1b6a948c3df0f42015a947c5d70cde1b8a3e8c7d110414a361c386d8a5173e9c7cc84cd1da949762eb925ca513199c8f284310d854a1e0ff8340a2db10dc8b6528589221222941c2070b114a061018338a4ff1c5c3ae81c6a4fb0a44149821f03b149ee09280fca24f17648934fa59e8614ec7d25279a25603f293bcfad1f4e1a5c7b5527589fa0fac26052738e0e1c9a938c10924df1cec385526d8cea434292ec66f21a1464e2ec9192a4a71774371521d89ee1b4a90cc4f3242b172436951318bb244c240dc493103548462ee85030dc548063878506a2db1b2c108837b22d9479633386c0a37f08142c451318cea449e1f590d0a227032c03b51038b861b6a87cc4d90d3143ce10687ee8e0b1c1438550ef8d964862161c6cb058516463658590a18b1b2c86250ed85624972858c51724a5427e0919130a13300c489348438062440a41bc03121d920c6366909e905f1a2c8df482789ee4792412c42d21f1207e024911286a30ecc1a8481b8bde161a40ac45f09491f3628987cc90271b3c858480b807a4842404c5132439201e02392149003080c90047ff8d9642623f4c6cd0fd11fce09290ee8fd7034c879434d8d9e0d32292c5110a4914f6289853c834700b40d141a5805a06920d0c02d03410f7e01783de813300a404c4109807a0422083c03d020d041601e810481eb00ac07a40ad807602b2057c03b015d02ce01d80b2816300ec05841c9807e07220e5c03f0395071e01f81c687c300bc1f041a7805a069a0e6c03f03990fee02083fa87fb01041fe43f980820fe2378c6cd0de114fe289853e8e9b20dc3a64649908619223e8c8430fe51d9e40587668eb7202c3ad472b90161caa3dcc80b0fa11ece40587b88f5f207c3d94765903e1d9239ec81f0e791cd640f87348f0b1ebc3c247718f5e1dc23a9c7af0ea50f563f583d48f8b1fac3e247518fd61d423f7c815100d1f7e40a88128fb7209c4124781904e1e023dbc8270fdd1e863d087b68fa71e8440047bd8f421f6a3d8c7a10fa51dee3d087bc8ed31f7c3ff47618fbe1dea3aec7df0ed11d163ef875c8e0f20c4383471f90621d12382c82f0e091c7641787608c93206c32445a1901216821eac7b107a9015e38f80568e2f1c7402b47158e2e015a385c71500ad0036385800c8e131c2400647078e0e00323cfc79f0f5e49ae4269152a30f1b348c343498d9e0d221a5c6cf06950d3e367834e8da71b2c36946db8d961b6a36cc6cb0db1429636590a48a4f144429345298a2214a2922c51b2489489e28c9226a3d7085c8f5514b808e452a2a2c1f70a8944ce0fa9132a26b011c89a40a181a602828b8c51722e144be024912ea2cf086c8b3515f8be6457a847c049211d44860fa9120a20b00cc882512383f6448a884c033221149a604190f083ab011c0ea41d7808e075a0ecc04703b1077602381dc880f01242034401809210021ffc04907fd1016024840483b7011c0ed41b7806a06da933c5012195029601880a4814700c4051419b8a3a066a1edc51b07b503f601980fc8173010c05c455b8a32156a085c0450215029e01880a68a63145c29845358a2e14d22acc5190ab1155e28c85568aab14642aa45538a32154a0dac035036906f601a81bc837300d40dc41bb806a06ea1f6c03707d942f636590bc8a67145c29945378a2e14da297c5cf0a5d1e5e2ea8796a2df011c8b7511b806e446a932c233045e379a382c7050019498e33586c0a1eb43d47ad408d811a16da930d26105420a9c4e8526195920a6452644038806146c32b525f8cae03c4849c5b30b62024c8b047cd8bda14fa37ac6cd0be6122c37a90930f99497610b80cf01aa0a3c8738260a4b7193432886bea4af010c023828ea4ab171c0cf8236a4a714742d981b904c11b26736826d1fe11b1e363864b0d91493e095818aa48b108c21483daa473048408f86c2a453194c32791c78d7e1b040968338a33319ac32b51779b9e3a340aa8f84a29f3dfc72384831f0144f633584e10d7d44de3cf87af24513fae365917690eb08443cac3b50f2920d68e388348f2b17d4389c6cb226d1bce38987948ddf19842e186d58d961b522f8c519249d0f1610d826080b301643cb86f30d9600dc29783c5229e44f42f8891510de083c1d488ed0d1244fc3cf87af109a1bbc2f989488be31bcc89e80590f2e0f1401b852f0b8619842f88875075a0ea446d4875a29e1b2c2e186610daa20cc4218795006a00dc3ba8fcf10ea15cc92245f18f2e453c36586d51066210c3ca80370a5e0e8c3ba88750a321a442f84875a29e3fac43a87f5123144f637980590f2e0f1489e514f870a0dbc42d513d8d9600dc297892b132a2224480836f0b8619848bb87f4878b01643fc83c4918f0ee48a748418d96) (q (ReplayFast.packedGroup 6 0x4fe633e86eca7d7081c1a050c18bc243029f3c43d255311041f649cda5522732972c3e507b527361c389cca31f194c18349cda31e4f9c2de86d90daa13e433189cd14bd44762ae9153054e2a569f58848939b273488e8a83152a0ea48d58131214d447611593f91525273636885ff073e0afc4e6911d27f2271288ec6d10bfe0a9c37f9006939b2a0c54a89cd23560ea4098911ca31f4f9c2de918f06ce1b6427c92e4a7f70fac2ec853706061322972c14123562a4a8c7d3e70b7a4fdc27884f9070e1b5432c866314be2adc54982d307d61764972843d231e11f423a80d521d14fe62ec867707d64b944e553f78b7a4a329fac1b30bb6097a9f3c5bd27cd4fce9ba8846a7e3159c292457fa136454a2bec5d908ea11f486880d50afe15f403b53ef84ce098c0d4821d004d4fb627b93e0a7d71f7c3024a7b94f60ecc53553e98cc60dd436a53e789ee4a329f2c1412355455e8ab86eca7c70fac26453e186de1b62977c5db25dd2b165628c68a7bf160c02c80768d631ac43528656a7bb0b8c0d053db821603be0778656a7b31dec39753d7843e074c2fe828ca7ab4f2c38552f381c203d223fc5a30b5a11e223bc58925e61632239c47f0b4e11da232c47308ca16da9e9c2d506714f4616c822506c51ed63a287b4a79f176c29853cd823e07e419f53cb8e7604129e4c029018a1c2a30dc5a90b6a11ea307c61b0c1e16da9e3c6770a6d1d0e3bd8742a78b0f4c1ef47618e2e1d841564569875e0e9c1d58b488acb00fc016818f0aca072438e87550e1615a40d153c380e213929e0c39f1ef519b6217842d00ea01cc1a083390cda1afa9dfc0db09554ef603584e4a77711ac25553b981aa12a29dbc1050016071a9dac12903154ece2ff93a0a763109420253af82564ea49d6c06f03154eae2d185ad08f51ce63d08738a75304ac27253a780e6062a9d2c4a723f71e8c1e44565805a15942af91faa74701d403684a8a743035c162807103154e7e068924ea2b716f48ad539d81b612a403a82c4a7234c048c092ad8b7a198c956538f8fbe1ea29c6c5a70b6a097a9c5c5df0ce61baa9c4c46108da16da88cc1eb005a00f408891a69efb139433586910cad12d625a8656904b10f423d45778aee3dfc2068f812712373c2058f7d08d2035488c938d1f0620947c445778aee4e447c050f7a4f213222bbd3891b9e44649c5803101aa43dc9c68f83081210142bb84e4a23310247c39119082e4e3a9cdc19503714e6617c80fca72f07d40ea5389a71a3e0c2048d1327324e2474693971efa102c7bf939b096612e47c281591eda0bdc32b854708094e6e9c68f83271644242598efb029e3e129c4c095271a3e0c0799177271212bc7be5389812a03cc9c453999f0e105c9cb8f7ca7134e248bb5397812a4e347c184b7095e45da9cac193036d4e36204840f1efe10549c7538b88124e347c184191f0201ac20e938aa727020c051538d80d610249c88f81271a3df420b938ba7163e1a9c6d3911f0201ac20484a527223e04093938ca723102420684131efe4e3e94e8f7ca71b119c2349176a71712a43128f88a713104c7c0938909fa128a9c4c40908263e049c4806b09fa12929c4c409082e10542058f871f063dfc202857309c9475e84d84a723ad4e1e3d287a3216e426c8eb53858d9e4e049c1c7ef0f3621248eb53818c82191c9bfd15326fb42e41a4537b810a0354051537983fa06e28add15b0da54dde165832305d146b601b91aca6eb1f6c34d537393fa0e145e353718cf2131a9b7c58f22a519263248820a6db485c292536b8c860d229b4c2cf16e54d9e05f8f52a6cb049417e8342a6c701f405753618182390a9afc73d02094d762fa82110e254d6e092830c8ed31c5c3b4856ca6b331e42b08c66a6a701b49a953578d0a45d48b18808a6ab03c4013535380d60d029a8c073068144be20f912ea69f1f6c423534d831e06829a5c24b036d45e63309178a6930e141b7838113a94d1e01b803108f140e683790390782406a9a2d1c52321462e249918b23754d0e2e586d8a683086c99e931aa67f086c1b0533d8c9e0d8a99dd1470db14ce60ec828ea66f451c36b5113a2260a4299ac0d1014d4cce2fa9152a6631e04175532f8ce60e4c16986e50b520d8a996c49317f14cae8c09300a65307b48d353278cb61b5a992c2cd06d20d2a98ed1a726394c8e3eb84dea64317d455d531f8cfa1bc298ec7d909bd4c6e2ef83950dc94c662e486d8a62f0c8c165831ca62b212c41e91910de2163c31c86d2a6272eac2498b9ca62319e432b530f833e1994293530d86ea204a985c6730dc94c2631f8595069d4c1e10b8262a60b085c1485303842e16da976c5c925d94c061c090d4a5ff0ca434e52fd870e3dea97dc67721a14a7e334929ea5d7198c2e592eaa5f3172460252f78102009a97ac5cb0da54bce348855aa527198c94952f185a60d8a977c1b30a614bb62e58a12a5d70e2c36d52e985a60d7a879c5f721e54b9e1138360a18319d486052e5836614da971c38d0cc61b5a970c7db0d394b7e3248832a5bb08f418252db8e321ca296cc65b24314b5e2da8262a5ab0b3c1a552d381a211e28e5c1f903b50d6e0a2814306b6472a968c12906814b3e1f284c0a59b1c3c41552cb80d612aa12bc2570b6d4b263998714a58f06cc962c5db0a6d4b0e1b5820f0699) (ReplayFast.packedGroup 6 0x44dc01b803100c6019423e818b006e01a428c851700ce162401880351a3a34546848ca708a224cc2918d1ea26f177c4888397291234742ef8397072a193437194890a2e146489b949529263464a4784c1084e4bbca458d1f237e5212a45c55d2915523ea498d190b621934271946f25de523a3d0c0570f420f82a49c5051a361adc68f860129263432a4ad4890b625254689949782fe13baa4ac3a912425242a49c24f28dd5246a3a91c0a26f44dc2ae948b09c61aeca378255049e3434a4884b725de51c468c8601166552462d8864d291f1324a46c0fd01d213baa45c6510c9a1b1468d85051a321304262910525de33eca2ec14f194d4bbe21380d508d212aa89bc64d1a3e522c35b8d1b0a0a346421780d5095611a42604c49908a42dc1a5496f876a44dc4094911872a0e5c2ef8c4925de244437086f712de5172a44d23d291125be28b851900d2019c018858912dd5226328864d28ae5222a45cd1d1a3e329ca2d814f02aa33ec8848cd4a90b16cc13090b100da01c4100946d8316347aa2ed46d290a5172a44d4830316516c362545d8c9a47040b4945ca8d70ea4a3554858ca219342ae94850d8a0ea473b948328de09541278d091a1a148c68a8429223612dc23494711a32180459154879a4e148c6b25483a8ae493aa37cd1d194e053c0aa8cfb288e3352a36c3670d7251bc91e8d1f290a0ea4a41496f8b62145c28c803712de25a44ba847d0abe24c46cf8cbd08a2364291ed46d025248f2a42c5170a322f045df855f1785520e19085191a3a329c1e487a50f4642dc84d917517822c840a79324a8df0c841b3851900620954a36946f1a3e39dc68e8d09079214843d387a50f461e0485b909b22ea2f0459082cd29034c94a3ec14b05d539de2d885170a322efc58f8c5f1cee45d2a37c5170a320ea45e08bbf1786157c68f4911922251bca3e53bb81aa4eeaa3fc203290551f61d48d86a8f31944326946d249e1b0aa37d47d0a3251e428d84010c9a177c37183970a0251fca4085b30bbe51bc157948383fe0982a40c5170ca216ac2d985190a3a19340dc8261100e0acc23b91c6a8ff51f4a3c83970ca216ac2d9864d0bbe00c4127925728f618cca3f80a301020a3ca40945b00e2471aa40d47900ee442ca37547f8ca2145c28c864d00da16248e3547d872a0eeaa3dc0d5094951e61cb865100e601d419c9288a8eb04fca3a547783fe06e2a3ac13b22c151ce332852305d151be326865128de1b0aa38cd0f1a120b8c66a546f80da493c6904911872a2444a358d86a8db515c9da546b875a2cfaa34c2b30c5d24461ca83970a322f042f6868515d60e8c0c2818702fe454c42387810f120e8c28b8bbf0cca244c48883670ca216ac2d986550c9a2cfc1dd82cb06460c6c17581bf01e60a3c127925ea8c3081c19c52ef98920e5c32685df25de1b8c37b9460a8cf1934262546581d2518e0419160a8c347040b4851918de145c6338c750abe1934a2ecd1f0d6e516c88484c4a8b7145c28c807300e21622a2bc06d01ae034485853cd80da062a977c6e11ceb177c89d4c49872a0e5c1b385df164a2f1473a8c7125de31e428c8c6b0b561a141d485ed22a6212442291dd216e204c55e82b30c5e3124617855d105d4bbe28c8c6b0b621b8463c8685075217b48a98e77908a42dc992813109dd39d628c85170bfe16146358c630abe1c046d14e71885e18a4737c0db0951394e33786ea9c730e943fa9225079538c62f3867d22a5264633b92ee896b00f425a8e388e371c6c26e48cd8b4616a414844b5807e395c66980411ce226442a884b501de516c08548c383320b7225ac0411ce200fc72b89910a9639dc2a8945719a6193c3358675279a0c3c7308e53119a39d425a84b91cde230c71850fd8bb643424c8c03f1cae0104738945d03b2008487e810a919b19d433589910d2e39bc46684bf05c638c2a2fc121021551760208e7100ea01c420080230215516607380fca8af516ca2b8679007e395c0208e7119a65162a2dc11d1ca1515e03a80730cf2515a4c8c6970a462642461c2e30a46230aa2cc10b004603bc2a88400a8af00fc72b945703b200840855457807e395c0208e7119a615449ed50fd80e601c487e545583f20762a29c0e70236042aa28c1910369513e3389210a89b034c8744fd784e63f5aa25c2d9044a0d72a24c12301f92a3e24c8497151d511e0939108a7e319749f854458d461abc32b52d381b24b4aa21c5d309425106068847a8c47188c30b85b6a87f035c92752e1875a1fa419492e1108d50f63449152a83717c4923943b03ee506a98dc667263550ee2fc85730c5950e6263846f09894c2e2e88393261518de95386ec8c6b18dc2d18634905f144c41754378fbe4592a1ad2b322b24592a19c02103a915960f68564a8633d4c7c083c11ec550be41d87df0c0550b62ae8602a857159c34c54298bba140437554278a06425aa12c4ff212d508e42387db0d3142fe33a90bea8430eb48a9541f8abe17948b2541da1364ff23e8c6990fa214f2a0dc0db057950668a9859b0691505e34d94158fb620428b2c5c122c9504e401876aa82310ac1f6540f8bce0ea49c2540d87ee457c42487cb0911502e19483a522821fd2a04c7c5102d501e2f385bf0932180aa02c20f0691500e2ae82970c0950061f5852ea7ff157489853fd8bce)))) (q (q (ReplayFast.packedGroup 6 0x529a12ec25d0b52099a3a1c1090e860ff2a92c2df01e9548e09594e0aa4313a4262551f8a5a162aa8ec53903b1546e2a581d8aa3304b41a05517884a1002a8ac1b521fa06e2a89c46f0145544606890e8aa1f11a4252550d840e01daa85c7930e8154260fc8338aa0f15e42e7862eaa0b108c1ff5503810203240514017885a1392008c011002e01da16ec19505b95406007801500ed0c0618082f10cad53fe21680d9094953f607e866b225553ee02083d3252153e617881b8a9ef081c2c554f585fa49eaa79c2fd220953c604280870b6d53be29683eca9db09cc056545183ea5142a75c483015d53a613680aca9cf0f4c29d83faa8f31754a3c54e58ce21b9aa71c0c921d1538601880d100ed537e1b483a71025537632d86d4a9b70ea410791d6a7171a241d6832323e2454a143c397271509ee13d82870b6d53662668106a9af08c404c4745831e1d743a281a10532071a0e5c75d03954ca60168113007a107499454d58dc21bf2a69c405080e01bc00f80b8834b07840c781a4a9a3081c0ff8530a99f12a425294cd8ba611f2a65c08b04f602e294ec41f2539314e06d8c52a99309fc0eb801d0171531e03e80aca98b097c13280d30145530e0449160a8c7515ca3154c18bce1254a0654bf8c023462a52c10f01c20412a4cd4991b22104c6cb522da94a48b469954bd85ca4d32a5dc6270b0952e601a803104c94de628b851d26f152de0a68cfaa75b01cc9d654b58316343a857c50307d9233e2ef864d119e42baa59c0d72963048c0c554af82e60a52a56c123295703440c554a99a1e34441e18d0ca6a3146428b820726a2162aa53c46b01454d6e19d935b068152960f681e71a45527e017802d1a59526620d84171b1547e60c791f89af714ec6bd548f8c9a131aa42c02b005e3362a2cc153194d515e00a805b01454d5e17f9476a47f080c1a0523d810202e2858d0b11ab6078c6a350b183e2079c69b4e778846524a66dc07300ea0d0a26ec1070fae1372634c11b28b1233e1cb85170a3219342ef88cf0d2a42c4634923d19b6347c73b858b086210ac69086e1098139de91e85df072e233c8588c6919b6347c02f806700da01c410294851cee519407e801b2356028a73bc5df072e233c8588c69247a336c68f94951a1207ec685818f007e08146868d0f03d600b434a85190a2e161473b822b19aa51c408a93dd0eaa1d5c19483c1291e1c7431281c71a322ca414f9357081a1c5266dc6950a2e146428e923f28ae062c0398071024606e42c58cdb1ae252061948adaa47b31a485888cf072e19342ef855d247a343c91f9457249e062c6ce8123293148f628b85191cee15841978b1e9cef0cbc5904c69a162233c34a8395072e16ac28b85190bbe0c8491e94771a12523468f8e771782317c590865d0ace148c6348d15290218b4a4dc427226d520616683670a321b8468e8c6f07520f243d387a50f0242dca404e778bbe0e5c91e88cf0d2a523468f90b1072a145c2b08d21177e1b8473b548d8a2e1464103858b00e60d0aa3bc5170a3a51da73bd359075239daa45cd6b1aca1134658511b8a463452858d49f291642c4216949b072e523488d846928dd5236326949f21620e5c2d884c9024e5232a51c0b929430eec0c4549fa93651faa4ec12d068551fe3708d20a163522c46790b100ea10bc21394a0a163526c2ef8397291642c446786950b561934a4f949d1a3e1a5ca51947f09821b842818d9d11f212aaa3fc5b30bbe446c234947f1a1d528e68f86970d2a1934a50911b0a0613149b28d0ea9431a5432684c1098e1b849b28d9ca93f177c1cb90b10b66145c28c864d0b0a1894a4a858b040a44dca27807104c2131c051801b01f9527668d949b8bbe0e5ca4590b1119e1a5428b85190c9a48f4927818b00e601c4091858b1b3a526637084c4a917233c34a83970a2e14642ef948b247a48fca2b924f031601cc03881230b16519c3708d9d9b46367434b8d72a9173484a4588cf072e177c37086950a2e1464a4c949b2786162aa4dd4990d2a16ac2d88d1f0676343ca4d911b08f6093c3188700a937346468e85b108ea3454225832f0a2e146457f856115f9526668c8d1d0d2a16c428b851d00e601d42188429068606e468f84751a2a343c684852308960cbc57e548b9a421b8468e948b1a35525628b851d040206e2a3cc2bb0c6544dea27911a919f233c37083970bbe44dc03194571a4142c6031806d01aa036c85851378bbe0e5c46786e128f244daa49c5190a361002a3ccd21247e51e2a47c06d00e2062c690548388ce467621383eca26f233c37083970a2e146428e85df1a4248f491f94571ae6062c038811d024606e467c8cdd1a6a0764171919d1a9124461f684c691f30ae4103862e919f24441cb864d0bbe1b8c89b86f7290623e468e948f00e247048848cd502aa329c12a9471119d524618b8ce0a91f0ae4038806d0b5616c42d9820703fe18c413084ef0c9a020c88480a308d2132247cc64d11f20d0c9b2812d098923e6a4185190a3a23e40ec8d0f1a160c4c689817f238123e6a4188cf11f2145c28e81b928e200cca448d1d28de42c468d862b2917141468c54898b6213bca32c03328c9233e46588cf2921520e3269482a26f19342ef86e3226e1c02a41d23f28ae520c0c581230989336e6998cdb05c635c289bc5df0b62) (ReplayFast.packedGroup 6 0x589ea7880a4ac4b0a5c318562384360e82b10d5510cad56760e9959cac3f0eac480561d86ca0d8416983a0ac37106c38c5619828e3762b0bc55d07ba4342b0ac22107720d82b09c2d32b455846522855f1491583e3488552ac1b193c32986c4ac1747449595609886e1fba8b6c5c90bee45b211bc19d046d581e02380490ab558162da8260ac07071c3b3c7670e7d16662cc8458a4630f047c247098eba1c223c1c78326ed008e0118025246130e636782cf0fea1a3c61c560188861104aa8802703520c1aaffc3a704220d32afec7f5258255e2afdc3a525a957e62fc95648f071e0c29455f78ede08e2afac4950c0545061b59141280957cea818188abe31574abc55ef84220a848a08348a7e70b549f955ed84fa066a9f9c21927e557ae1538e38abd30a9c1e555e7a74a4b52af2c21f03a6066aaf1c03500620972223c4470c1143fe2e990feabc3025c2e68238abbf01c403582bcabbb10dc22d55db9df63a340a38dceabb33a7c78481471bdd575e2e687eeabab080c15e55d382a605547bb55d1837e48daae7c2cb05d5573610d82d307220d8a95cc3912571466e2f4919aab97321c2b08c8e88e3118c23885b6ab9353c405155c7a98a020c13255c581a6029a867d0cf06c5570e1c1837f13c556cead98f56ab8317ac30245558ae21a442aa559987725662adfcef5029a3722adec4350b6d56ce743814b1de956a6ad995a9149d56b6ad68b3506462e3aaddcad107562e42adcc0d52a7d56de2af8c94ab6b081416355b3854e0a6456555b19eca0f047aa45638ac6320a048c091010611eaad7c2632a060a2aad6c32f06522b8aad5c2632a064c12ad4c2a113a5569e2e08238ab4b0d0418555a384420ee41b255a1810602928b2d1652b3f200c406460b8ace16ec90f876f0fbe4fc411c844d0c15492e2ea86328f17084416781c5063609d43bb878aa44f17e4318924b244d463e325918ea56b086495a559d8bfa0a34a018554ab3715743025599844244a2acbc2a115294a66344909b094e454c2cd91ce8c871bbc41984a7213619842e19299069a190c2cd91528a4f170c3308526ab2b159cabc536f8cfa196c3d287a30e1a426c9b786d4aaf31a0cabc5593a6b60c1a9f9c1a9033538c654a867d0786159c9f98e30952b179c2dd8e310ace2a52ac8c5e706fa0a9c9c5558f86fa0a641069254ab1b0c8c1d29020ab170dbc10886ef23a2473aac4c36f0daa20cc25383a90d12473c2cd92a6ab0f17ec10b82b30baa0a34187825eaae720cc2cd9572ab0b085c2ea85b6ab0719942b39576a82f17d415087ad23213786a0b86048713025c1c48de0ab030edcabb934f1c611dc692a8771107d4a9e9539152a61b4fa48e8930ca80b0b341b89404aaef0c94341869aa7bf16049ef457d8cd215f27bec5191ef9144e3668512aac30814ab0474583d61d12a7dc40b29f5542e088950aa5c319f497044038092100a3cfc6890f3d559e1b49576aa7b1074ab354db86d6536aa06c67d2a794fee03e94e8a70317cca0646778cee4fea2cbc59727014a6e33a929a900b0b3c402543d8bce50f2084c113021155662189558aaff1404aa354eb818253aaa6bc0c329ad539e20b94e6a9b3044ca6c54bd83c252f2a31c03128c5532606694c891f3175447c53c5881e4f129eec11325e514560f593dc87ab14541ea424b81a6092aa8fc2012a3d55a61009568aafb04ac00b537181f24dc2a7cc1ff29f153be21594eeaa3707eca8d534d83c24d329f8c5bb27e120be2f7882ea6830e549a0534b83fa4d2a9b3c0c126cd4d860639360a5db16f497651278cd2449a93ac67524e91f3634287cc9017043c40548098d0a2022403c1f7100d1fce01987f28fd7080c3f554e38102538aa65c0cd299512d601d84b4a47b032491e52c78cee4b1aa13c5dd284d44ce0c89132a24300d4890479f87661e7c89f4805841e0ecc1a445138a2620148ba557b86d20a84abb555185ae5542abcc3290d3555168ef9544aaef0e9c8a094deaaeb0acc9835573894e0d2298dc6f7263555c62c7859526fd47be10191ee849707f412582c6aadf10bc31482050b1955b606a80a68f6b19d429a41a3882e148c05190e9088a08ac1f087b5034555ae2108404aa3f10aca8f44bf897e195a084c4cd01ca042297dc03d02261c623ebc1b525f606da0d1c1e70a46063c0d140b98cd214c2046c0cd0172532c046404f83f6152434f858a809b000c026804f09be1f5c08355698a5a06e2ab3c1f302321c62ab2c5d50c61558e069953eaac318a49df90bf0b19557e06c818aaabb03542359392aab7168c2d7825eaab3189435b858caaaf03649275555819e02e2629c20518a5023e048808f0b6d54a606a9528aaa745c40ec555185aa009a9cbc191272d553e06784a4a8170daca05554d886e114aaa5c4210801552626184c10cf244229dec7250e7602bc0028104852701bc9de428b852616bc1455547887a54da729c5d71ca555164269190aa7354e423a55439076487c2945541a3464324286553f810643a2a9ec65b0c6d54ee10e809286a308441a855398bc243a4239553782d213baa9ad09b22bd54ce34b82e31631542e199950b020942fe2ec90bea79b01c49e65531848a16daa97c18f038d54b69c480a2aa57108c03b54eb80fa53aaa94c4690145549e34b84dea94f17fc251426781aa)) (q (ReplayFast.packedGroup 6 0x56348fd836d06520e9432483c90f4a1eac85b870f0fea278c522831d143228c427a92b08c930ca41d291fb147a13769d287f4863b140c33b9426854756348fd836d06520e9415183c92c8a1e9426c90b70fea28c2151d58d23f60ca4b9e85d10ce20e9416783450d06260c51e940b0fea57f427f9425054a0a8c3cc83990f121f6c18e92ff0226135420e84c1098a137417e84cb099a4a746b38648ae7b1a54380836d06520e9416784ff2276169c2778131274a0d2ab5ac5fb042e0accb5a558d86520e94b9e93a52e7a0ca41d291fb059e1a0c34a95fb24a204c4b9f833b2b1a5d0c0df831b0f121e9c1e4558d874a0d141dd8a67158256348d5967909ea2a72ba1d73d2e86473c10582b30bf65d1614781872dd55d0e34a85df2e831c0489d573f89fe0a1ab9ec5df2e770d9ca1256e18bf6085c15996e104c55ae62e790c1132206cc963856f192a5ae456885fb042e0acc31982612a0654a4147801d2aa55ce60b8828e8acb0aac2b247fb8cb60ca438dc3a52e721fea26ec4dd00061c6ab5ad6b5051d5ce61b79738ac17582c3fa4c3989b24bfa324d1fb0c9230e426c8a3cae7342dc38691cf0b2a1b5247cc2b911f15a6e32a969aac530e0cb145597875e565a9fdc0bf27f5592e2e7964aaceb1a1cb3a45418d0a1502987c5c7261d53e60ca94f8a7ab00fc9ea57378bbe425ab9ac56119115ae616796b924a15cce21684a4a4a7124423d46738ce6494ab98c5d72c695cbe0338035006601941a083048f831f04283572d8ade14cab95c06b09495ca63ef9726a82b16ec2b3942b282a5c9e2f484970c055c9685b972384220d228cdc5bf23355c86159828eae3f1e242ce571da42e1b4ab8dc2b32ac95c662ae84912ac947ee1b691faae2f08640ea571587ae0fb2b89c67521f95c461598630ae1f264463254af82ea52baa34c5d50bf651a2b86c4910c615c2e24b8608ae1312642df8608ae0f179c30157058a3217f48805703892e305ab25c5f92c955c062fc856f21a2119c318562d8b5a58b226ec11309b9585e301961708ad500e3498656a7eb2644a0193f4adff0644ab456098b9258223fec7570ff91fbe28885c50fdd5bf609891aa8fdf1b3c2fa82110fdd1b9e33986e6aaef197cabb56fb89ea142ab7cd3f128560f7426a84c0adef3e140ac8dcea8571974a1556f58fb616725f5c49709322faab79c49915ed5bc627f94e4addf10a426455ab842e56aab76c3dd09915bae10b85fb05660a32964d2c901e95ba60c3828ea3f70ecc194929923f5210ea788842adcb083cb7256d98bea5b62b38c2cf076659c2b73c217051d5b962f3879eadc7169c2d6862eadc3540c14756df847a09342db56dd8886028ab6dc14d1bb95b662f98aa8adaf17e42ab56d5a53a155aaebc8490be6575a1a8c5f506a15b4eab892a6a92f10f42809496ada3175431756cf8692474436d56cd8b5a0a3a174c78105d15b2e2e99346ad9327f485e8aeaad8b168cb6256c78b7a1b4ab62d3ab08fa109c25452df8a224b7c95d56c38bce17cc61656c1808a010c0c45331a66220e2b5fd6650dd95af61bb8804ad77083c3cf48f983fe556c47c56b9838a1e643c4831aa55f10dc30192af09115ade8a3915eab3b087cace56b5aa060982b59c42f09495ac610b93f48efb1df417555d78d9e083c21b95d6ad5f07ec0ed537f876a17d4108937ead5b0a6c30256ab8b8216fc50656a98b6a0a42b53d58514755a962d78262ad47173c86856a18baa0982b4fd09b094e50622a0c5ed0a811e561bc820f0b961e52b4ec5bb0fdd53260fb94c8ad37193428b9121060d5a666048c31092a31cab4ad69515f5429e1d490a6ad2f19bc2985695964612545855693814a568404384eead230a9ca6d876b2bc15a3ea6d876aacd70cbc33e966aad1b0bd432b568ba1361daab44c5f3086e4e12b43c5cb2b115a1614c8ac0ad070eec8265681875e4cca289c5ed0a2559fe1c1967ea3531b9c8d486eaacff0e1c51d4237846e0c1ab23d647146e0a6455d5663acc62bac1c08bc6acab0e1c1b68bc6a6e759549b9567d81a24ed2b3dc2170baa0accad55679a05e1b848165677870e0dfc59356758be6454ab39d0b92bf54c7e419909b263d59c6ab89588a6b34d6463756658bea5992b37c3870dad59b62fd9100acd70df4418459d8f32211ca0c45978b3a165ab34c9fd070620c2b33c3af150159962f98aa0acc70dbc1b48b26acc35984593837d147559861c0838513b94cde2fa83af070e4cdc8a951958bf64652b2fc5cb070a4a9ab2ec079017a0262ac2c5fb2b09596e1d49659874e2b02b2bc1f7057959561b7836b1475594e1668adaaca30e748144145857e3d3a0a1c14502864582b27c673242159364098abeac47588c1b2564b8ade18c29a3c069006e00c403194cf268d59262e48c00ac8f0a9c15089caac8b0ca41d292ff2c8720b438883c8ac834d4c0c5563f82a636fab1ed353276957061948b3e8c931b3c16786830c924bfa981c5df119e4c0a842c2a12b81415e82b86e1210958ee9d294deac731f7c3f35637854258daabdc32f2af558de2f58608ac6b00dc01a8536a9030cbca4052ff8d064bfab19c05b004d58c66e68f73089a3dbaafbc5cb25660a6410695f7107543362e78631219a14c2b17c561182558b62ae8630ac571b5c3c2c785107d58a610682992bc1) (q (ReplayFast.packedGroup 6 0xc3418481ff25a15e261f384c8a8fb1fa45bc52eb8462329a8a1c5ef2285473631d86daa36711041ed43e987d242ee5bc83ad18f10fa61f4950d164a0c8c5bc43e9a36631dc1ca950d164a0fa419d837f20410fa68d98c77072a0fa4a138c0687d35434222833b239a318c8d98c77072a42ec2ed950d164a086c1bf83b90e0251f4975856f272e4974b6b83e907ce0ffabbec4f90b924a4aa3ecabd16f231ac0e2977d1fbd46cea868b25071a198c3688b79059631e4344814106761bf419183ad205e3c4c1dc91b3157a211c99b878128f946ce1dc91b2a39b47341ca8c770b860d9ca868b250cca31e45bc8689075a4a9c2f98c2ea39b147ca868b2504362de419d83232f1a177cbc48abd0772561c38091ccaf1b31dc37e838120515e26a868b252f1219945bc8c792a1a2c941bf978d268305049a0578d8e0245ec9758847033a5e2e3c09376af135434592942718ee0e3437e8b7906760c8c81457878106009a8bcc5c322f15e161c9867909fe46a2bc1c68916f15b4e1d49573aae25b4cab986d4af030db41c38be4aeff19e401a80330615569633c8067006a00cc03295a4a71f4e3c1e5577da22e076a875c21b072243aabbdc03f20655de62b0882e8fa31a041fb85ef0fa15dde1c38840aeeb4acc8c091b0a1f31a0487c55f58bd257d2abac5d52ae95dce120944caee318b431780db09495dbe80a85231f79595e066827f2cad1f462b087d0aedb426c8bd576b89f24aeaafac5672be95da60a090caaecf20cc84d975ca86f2f748fd8b8aa85750dc424534f8cfa4ff49a7942aaecb17e42fe8ac8aec72114386976189ee4aeabafc3af23215d761d687e8aeb7451c8c8575994ea0ecc54451b3957a0ebc8d9536ba3221bc42cd936aaeaf162c31a57558baa556c3195241a4823f1a9c1c6cd0be610dc9c1475b8eb61e42ba9c3b316f1190e1d48642aea304c4865574f8bce46425e0c5c309ee2f02ba6c55f105d5d2e38693ec97532ea490a516d89f245b2ba4c55f2e4d59c63449670ae8f0dbcaff91d129b95cf62fd90fea6df0eb49b756259066426c8d1550d8282573230ec61d0b6d1506020803f0a814ede2489624a6df0e1c8c4c32926de0f225ecc78105d92f5e211840097ab0a848cd4bd38e1e142a5e5c3dd09812f0633091890da52ed606b82c697534564b1b4b9b8b922d0627c86d895db10bca86491997820c765d4831d09ea2462542c4d921412806153919a92332ed418e8bd922be212c38789190ce2280442487c3086e124c28384d509b213045ea83dd08a616e42df913b0dee2f4a500c4ff1231246e34391a2863b5d1c18e469d8cce1bdc908431d92322e6c3d18bb5063a136434e8bd4903f0ebca0b469d8a06509c1b3944f17b21bdc5e9869d15da207c5ec942706ce4edc1e4481f86462d0234ec28714020a9c9db83ca863b2f6448c8b9b284e513c28188210fc217745da868712362f4c37b8bd521422bb4143831d17961974286869d092210f48d583212a6e11ec40f817f02fa04fc5d480a121d2453c14995b092372ed43438ba9092e550248ccbd712322e6c2e48bd72e7a0e1c36c9747106524665eb973d17822f6448c891b087a46ac27e953728ea05fc7d588271f0a1bfc1cf83af2cda2a12ba3cbd9176a426c8af8ba8ae87125c2de8507106a1b4ab9ec4f71781591633a8530a76f0eb45a052ff8e1a1b62964c6310c6a174437e51f983ee065c13b81d4a06707848fc4fc58e7a1d949db4e6180f202b26f0c24f2ac5235e124945091a7199c371460b885200dc02180cd23dd12f61ca973686b3182c34a86fd0c16591458382a315ea1a5419d8329097a38141ac809713c50d665838b370b920ca410d838729ba40a441f871106b23c4c0a38eab1ed60f24a2483a305b60d921acc35906ae40bc1d588c714cd12f63058b372c8a1a5419d83291bc212f41c39028897b025458385c90cb6235c469832906ce093c12d825529ba540c7fd8fc5107220f427c8e61017e07a43ed8751207a55e497f841d097a3aac071815c897b15747e284bd097614c481985231655038e08b80e3259157c639b80f49bc32cdc4f18385074240a2305d645160e0a8c57a869506760ca4305839513c6025c6f08e05266a3daa6f0cb0713c6025c6f08b28ab2b029405395a12b8a4cd400d806b01fa56ca6f0c6e109ea3d9c99a95f08c17591434a833b0652182c6f08b0713c60e0c04b8299054e35846fb8a67166602942fd85d129e137862ef94248c175914583867109fe0ca434186eb1ca616e42e885df16562ccc4f1865d2b2a159c1c188291bc2166c30556cb81a60b1ab5cc5d32ca31bf4317564585464f9457a55fd9b96055474455f19c0a1b84700558d887a5b2aa05c0a52b42089c1b153a5803601ac07e52eb8436233c1ca85d122ce531413292018c2a53c26b3c4d924010ba6975838b033e0ba441c45998b32180a4c1c527242e4aea3fdc6fd205119de0ce855d2299192607984c8854747ec1a286830d2a0e9419482a306da1bf432486770cf21fec1e487a70f4a1f6c85b870d0fea49448e7859527da295456885d52d7217ec1598c8d0c5e1974af847fb8d2a0ca415191fb06da1bf432483a507921e9485b870d2bf6473c098859527da326c8d58c1d0946126481b963d1f4119de19d96508c9347ec1b687fb18f50a8e151865d0cbe) (ReplayFast.packedGroup 6 0x508e0c58d0ca82f145c28c806f00da16229fcc51927f1504e28b85192c214fe62b185670abe324a2b1c5170a32158c645538f8c02357a9bac6510c9a1bfc3604c978caa193418585170a32368c69a8d7319ba0b8c64b53478a2e1474124934183fa06da99ecd1f297e343291bc19f149d363e69885231b1d48463618431237d475607694c2a28715846d151138a2e322432a864d1a12148c68a84b7061651c459950f78b5616cc889916ea17710c42c44e75885a12a2656c42f2b11326627e91ab087a174c23a847d094254fa64bcb35165615845974c858b5216bc3174c799e06053c6ee4c5598aa3a6263bc0d72ba931c69ba883898d73cd47ab82311bb131560aa8ddc9877172ca6e4c2f875e0a848094c15a0323f441188e22924b03441304921ac460d7a487c38f137d24362ed85710171242614c82a7114d156699886da8a0f0bf419c44878b02160c03b4271921a09c448984d5063a15644948921121e141c48984f3090e24222acc271063a19a44898049008e13542eb890f1242141c27886e30d6e1a848988559125a242448c8897886e4e02283c8970a0d248624b84931242500448448978fc2426c8af892c890f176402d806109e210f4a0083eb095211d223bce231e4e051c75f431d80ba0184272427180b60124023805f00c2135448b827109520c7449484772ab21bdc49696d7124a246432e867d180e1584a114477863a24a4030805b04e2513c252431d80b6018413884a9122e244c02e804709ca17c4243831c84e3244c23b892904e2249444b8833213624b4603c5f327f1225ebb0891684e3245c23b892904e2011c2f88919090f244c4969763238509c648b84771252170c3658511122601240238043124217a424b892d180e246434885590ab6157435b85fd2e4e39cc8408ff5112e203c24382710679301e2e191c30abe5ca44244477925a245c23b891300ba01240238061121e13948af86b70dee1a84424855912421f7c48c85bb2e9111de4898049008e017c030944f121e242489d8493086e168c2e884770aae4e0448c4bdb85424e3cb1b4bc586fe505a5c4c5732c1d2cc634483ad246d15fe1d7857e964b32b4a094abd8146029c2ea94f094970124a954a398b6a16a49a347bf94722f6c0a082372356305211bc2371496013c64c8c3b18aa17cc8dd868723aa1efa3b9d3352b42538c05280a7003601ac0858188846f28e45ed823725722e24598833b064632643808772846f28e45ed82370e024d0211bc3a3192e2e2451c8bdb070e5434598804f09ea4cac11b4a39957a325c51c867109fe21243e18b2514962f1460a870124212f1602791bb18752c962ef87010dc52af651c88450e1a0dec02782370dde13cc642929b182928e664c8c5522be30ea4bdc3a928091bcea6f86f32b1d25e61bc820f10870ed43e6c5f50e251f162ef839504364cf4375457b8896122222bc3a90c8908de36c86d70cc62cc43308c850b96172452590c11829013e85d804e836308dc5e29753009f2de463b8237178a31e40278501036250a41b391ab026251f442290b7069a0d2c10782cd14720a1c59241b1809e2de463b850118f208dc5e2867921962c9409882cd06e60d2c8ef884d28f9013e11b8bc52c422c941668373009e0d248ef884d28fa31e2027d621164a2de463b9143119e39d463885d1180e31e4b3c87c5046e2f144bd8979041616542cd859f04222af42fd9303056630bc338913b09fe06c4b5a8261037e210c037806b01aa18c42ae804f2c9631ac8ba91630f99013e954804f21ed06c62fd93030886110415981b1061e5d120d8c4ff0ba244ec33881ab0362009c22b86310af655a426484c101ee139222bc19d06e60b3424886252a2a0f74aa68457029e05541a5879923be1e0442682ed0c72454ab44d0ed094958868a18b792e7e31da8a1cc0718f208dc5e28a39041e0ddc2e69689185d3fae2b796969ceb31e42f38c07046e2f141b68e751472083cb484e758bfe1c045bc8e7518ed1b5631f86d48d171a2c8a146478cf216c422196208c8b501485c96748c771444b4e45919fd60d3a22ec6450c761904323859088ab11742c98454ab13146428b858a98c70dacaf44b79846e2f1463185950b1e31e41b7879f16f1318e11b8bc506f6318a89fd76d1065318e63c8237178a5d4c63c8237178a318c2cd8b79227e477c85ac83f109a42d29bec6612b11318e63c8237178a1c4c631883321365e0c8a94c63846e2f141078a3927d2318c59247138e265e5431f937caf2b454c31c871298c708dc5e2837b18c55e4e1bc8804af1f0ecca1e57858b7a1b52b3cc237178a0db463c83a916f25066425879d059e1a24a0c4c638dde1b6463184f92182301a8d8c3a926d5427e33c939703aa07e418343e9840206da1b0c2d9044a0d9211bd0bb046e0ee40a095a305a60cec5bc8b2506463c3c110836106ce1954329864f07d228e47af83c90f4a1c3485e8c772cf2053c0a58df9213e3a9211bc3e914722af414c91b1046e31e42fa8b792f1e0e4cbc25791a9e20282bc7cc7907d228e485d857f18ed08de55e8b7923620fa451c829918f217d411b9785a7162c9211bcc790bea2de434491b107d228e414c820d217619e4169978518ee172c8a9883110920c843b78236a3630fa41c18a388aff17d48d897750f4618e42bf578d8cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc9da8d169af716c428b85a50a3619341f684fd23561314a329125094211ea5e5c011269216ac2d985170a32146c0308043009226b41f6896712ba0fdc6a097ab235605fc14a4999af6e368a2b1c6510caa19340088999085214640ff84030ac6147428b81b7119e51dc17d934918ee368c6bf8d491b2a14ecbd449998ac607fc63b86510c9a1afc3fed2830681158e0ff94f50a3a145c0db88cf28ee0bec9ab819d00220f749a48c770b56169428c86ff0dfa0cdc2b187fd1332270464a8b91035e109c31882b315a207141d596111a7926662e186612a864aea3fec64d09e213122b1c51d0a2e07fc0db88cf28ee0bec008934918ee14644cc8c83191a06bc1c3841f1af635f2008c0110ac60beca3b456380220d9c2b18c77064216ac28b85a50ffa2e048c680f305fa141c19d8b2b04060b2c31786f7191a319c27b86632c560baa0d2cd2d034a34fa3fec0111796141c3fe80111796141c32694f5098d141e0928506a9eb04b435d8340979753d49a496212a022f2c29d8519170e31dc2d285630b56080c317801106ce53d4190864d2f665e9464a95b709e2170c33086bb066a131c59780f32f45540603a9492a693146428e9454a31b193400887fd098e1aecbd986fc979736242918d2e8ffb004463b85a50ac616ac31793470c5a036c10186510cda145ca47812d2e9247ca008c56318ee19442d585a50c9a00443fe862f0d7e4a0c91f47fda9ea158c2ff85b30caa145c2d295010d2a1bdcbda812526ae463419c81df040607e4882825f06c64d245e58d791a521ff4331852317022914b058bd0a31b5ed49ab80330ac6540437b8695002253d42ff8c770a32147416f833503b248b43fe97b92c425c844e0918cae4316cc2d283852f620994b909794af73145c1c38c8c8ffb35e46948d3b082e148c0d287fd0ad95ed6008948eaa0353d437e88cf2ab24d4c1c193b51a2100462b18c770b561694bda8011085a18b2008c12d29ea158c63b85ab0b4a146428e851b0c9a5ed4316862f0dca080c06d923f03b20044a808059004e292c4d697b79a9214ec6ca57b5825a19542d2864d0d760cec1a086fd03fe5ed2a7acc770caa16943268da329ea1aec096833b068207fc37e97b32f6b0c3425986eaaf671b84bd257ad8286568aa7ad4f52f595ec61c38a54a9eb31dc2d585b30b4a14640ff820303f234cc6ad8d4729ea35f412f822f13ea29241df81c51a3e360cb9c89d2a9eb31dc6d194f50c9a131c26082fd0dc20e82a7ac5ab0b4a31dc2b182030c6207fc2d9864d04c2131c26094f50036099ab90c5ab0b66146402197212f5506be2d285b3297216ac03b82bb2aca06bc12f57adaf5a31dc2d585b10b6619542d2948f006604942838d7d2f020d741b1835b2f5f0e1c4e057ad98ee368c2b1864d0dee0d0409284c6af5724144d681c5116135ee6bd8d3a8ac7147428b856303fe06dc467947705f61464873803518ee16cc32a86ff1b4635fc6a4978106c65ea429d8d950092050abd4c3871929530e28b85192985158e2b185a52f52509437f8562af535e94bd3c6e10dfd5e9632684c909820bf435d833aaf470b2c2ac456398ee145c2b18c892e93368c6c985231a69158e2b185190a3a080c0ec8c770a2e368c6c98d351a924fe4291925b190614ec73b8d94a217446c68f456398ee19442d585170b4a146428d8da31b2634d46af8523132a322464185630c020a9c150925b1b362914561812d0cda43b48858d490a7610046ca534986ce4d245e5518d8b6619549b89161231a5e0291bcc89246e2ccab08c5b30caa45f41dd53518b5616cc2d282b7051e033c31947b78f6e181263bcc7726a21ae428c851d040e07642d585b3295e348263bd7a3040e4d4435c928306725d2409e8c772c2104f62d986550a3a146c4578a7911620e94546813d06c95e8e9a886b91b0e5d269a886b9040e0eec94183392c22059c9da95cd2e92505ab08d3510d723482941c1291a4131de9a886b90b56145c2d285192f464a0c63b863301b24ed263bc5170a324a0c9a883370d72169463b80d7119e584495c93df120a2704ac5892caf4701bc9da57a1840e32b2bcfc2052b11526e315949aaab3145c28c955914894d6628b851926b1575628b85192baa3032bcec5170a3a4d02bcdc32f2acd5e66686822f1a215e5e8968d20af2b16cc32a946506c65e02bc1c5ab0a2e146c03a82032d720fb2bb1c5170a32081cbb1576da8720fb2bb1c42b0b155d4e3cb8888ae9316ac2d28c772e8b03643195729994e34341188d08ac67147428d80632c654bae9758d08ae3b07ec0eb56b59a12343c1708d10ad3b189c6b95697914633526acc06700c60af25e5c51714aa2cdc5f2836b179634a2698c06f00da562265dcd591a6208c465d56919a96349c1188cb0acf307ac0f78d2499af34ac6b182e319ad5946328864d0d8a1894361562f9a7214ec6b441af806a16cc2d28263035e035403b562388d20fb2b10cd230a4634fab08c2b9057647caaead62f183556de2ae85a50b565942ab4c38b245d556652985611491553633085b30b4a4acc37783670702097c4f1552b89aa131aa6ec47b01a647ba3fbc7f70ddd446e88d8d08a98756dc6464bcb991a067c52a4811ae3a14923dbc80f0e1a20443db864d0cc24aec29284f1179552fea71828ea8fb34d46af8231197d) (ReplayFast.packedGroup 6 0x35ca648c51700222cac4f18519165e2ccc2af82a71ae2352c63bd4172b69148646785170b66195428c852106462cbc46c88d51b0e31dc3f8c14306c91486188852106460ee4533452182ee233c1cc435b8a3214740fd81d882ef00440bb87f11ac235dc1ad8521192219342d286e5119e00442d585b30caa145c1dd8c77060e5a6cbce9739295131de57a89e3165656b43fa86f70f362ccc3ef941e8a431fc40088d6118ee16cc32a8363197e0c8c46a814286b700446b085210646004465f86550b660d8c6b08c770b5616c42d288d506b532fe32a85b306c6358463b977f028514862908ceb02da3442290cc91002235842d986550a2e169428c851d0c9a0c5c69d81d921ce07ec88b83071a5235f44f18b2b166e2bd4290960a992300441918d6098ef01140238c768fe31fc4646cc8d119e570a646c38706fe2cda609c5e50c092f666728cf70a7633c24d5ccfd19be0c5c67f47f18c9a004432a83070a2e14743f8805f036e233cbd747f18caa0c442d987f106c626ac3689780935719542d983110fe20d8c28c864d00220c1c87385ab06da2a345f288cf2f3a52a4147817105191fc61c3836d00221954bbf87f102862a323f8c0110caa5dfc326830901d245840448519060e439c2d585b3051e0a54bce88cf07722f9234ecd0f2922342a0bbc5190d3a5ea428c89ab135a004432a85170a3a19346b08d7706462cbc183830921ce34ec18b8ceb01ce05dc0b6818129524d2c849469d8a32233c524864d0b4a1b94008865507063584194832319262cbc37b830719225e741538d4e8623146428e826903ba32341dd8d3d038a2f641888d7706de0dac64a88cf14910c4628c851d04d2077464683bb1a7a07140088d6306521fc45ec831106ce5c8c3cd876f197e32544678a49053258a46a88c130d3a0afa65fc5190a3a09a40ee8c8d077634f428b81c51906562c5ec4c8d802216cc32a85170a3232fc697836306ce32340e28c831af6233c12795cd192a2cbc33085c305960c8c67f8cb1029e051c2ac4d7b9a5e32fc32a85b306c64d1c64681c50a32145c64180111492350c5978393192a1984bba4d438646067c6934c8d8caa16cc697826906ca146428e8c8c9a5f146428e826903ba34bc69e81671a1534be13485192f5607144d58142997f09a428c8cbf2f5607144d58143002216cc32a83651a5e352c18b8ce702da3432697c6550b660d9428c81c5002209b414c8a492b9a2cbc1918187199532fe28c851d04d2077469e85190a3a09a4646c1dd02ea342a63bcceb062e34ea5ecc919038a2a32565c5170a322b1c565855f15851fc66498b8f038a2b3a3c1cd551b45158e0398075067100462b1801118ee145c28d864d0fe2233c3c1841f226e0fb48579427191a0cec5ec86bb0dee342468f84c5246e141ca0982a704063432646c5170a36107c1f69427215e193417e8e7709891ff6633855f18e91e0e3f88011269231dc28b851b0c9a1ff489b83ed215e509c3c18bcb17b24ed417e806d29ea13125ecc129067201b49da47838022145c28d83ed284e0d9c46783dd0a322e1c6418a490b8e2f645978665033e1e0a5ecc519170e004428b851b07da509c85791370c9a0bf41c984c512321aec1518c928ffb1fc44678011269231dc32885190c9a01bc0398075084e10a41a086bf0dee0b1c9da8bcb267a32423f8c011269231dc28c87fd192a1fc4037841f276a2f2e6bd8d168fe331dc00887fd13822f6428c8c95269200dc2d585a50fe2365c31888011af644bc6ca47f18a2e146c00883ed18ee1ff44e08bd917962e4428c8c95191a158c01b93490b5616cc2d2864d098a049465f86fd1a8618c423484a104c2100403b8a55066a2cdc0cf87f11a4614ec6974d438c56350a65fc5ab0b4a496c91f862e979700dc28b851b095e10a45e583ec97b3326c37f94c31b452f2e2d585b10b4a2f64a6e86308ffb31dc2d585a50ffa2f2c65f862d0d761bf265fc0110ffa10a4257934918ee194432a85190c9a1bfc6d08403133213dc6374bcb8a2e146c00887fd08520fb425b84af179600dc63b846917b21bfc6d08cdd02aa32fa5ecc5ab0b4a12848f7862f0d765ae23fec01118ee2f646d1925b1aaa5e0c3fe4d55a7f2145c28c87bf2e6a32425ecc0110a3244bc5ec4d43840616c42d2864d08f61314069912497b31bf437f8bcb1a862f6414b82030c5635545e5856300220c8428b851b0c9a460419c8073024a5db28c0c5190a2e320c94186ef23020f3a941c6550c9a0d9cbca830c9aab146428b8c830cc231bc1909283182613cc6aa9214a507146428b8c83064216c42d2847b09e24aec6aac83f0e225ea41e74bd98a32145c6418661170e158c0088c770b5616cc2d2851b0c9a18c42138d9707da131423484a101e609848928a49066a0e149598b2f10720b2c0cf8bd89a871bfc5e58011269231dc28b851b1aaa4a0c6a1842707da12849da8d7aa5074d2463b80110b561694248863125064d2463b93ad1af54a0e01b88011af5365e28b851b2905350e6cb853b1a854636094912c9af7342c29d8d1e9aab158c69786fd0dfe004463b83210b5616cc28b85a50a3619346bd807504060cd41f686311aaa119c23484c504c232d40798231148a278c4fa866107020b2c998954c9af71bfc5e58d7b002136562d585a50c62200468b4d7b9af6)) (q (ReplayFast.packedGroup 6 0x324600886552efe2b2e2d585b3077247d43ab4997852e0d9c5618ad10e5b460c37746fb932e1bea1cdc17709ba4d1c1ac83110022194432a85170c9a1bfc37e86270d8a0e6c18584b70ada05dc26e93470622145c56183bb1b0634ac2918d808adb0acc1cf439b852e0d9c1cd82b315862b4453383230fed13762d585b309ba15b439696e90a3214740ec835b00da01c4a36499780224dd2492d4e32d211f4e01580e28adb19540088acb197e16cc2d584dd24ae1d5c2b6475fa5b6531a3abc6552f5915b60bb835909ba2b2c32a8011197e0e740c08c930eae15b408685b30b4a0c9c687839f124a062a3abc55d00221944326949f0eae32422b6c655002232fc1ce8c93030215b23abc4b70d8915b62ae80110ca216cc2d2864d19221a5436284b70ada0e7ca5682608adb157428b910d221634346848d15132e105c2b681a7054e0a943b4456d8ebe1d5c3e98715055615b265fd77f11a9324e00886550c9a06041854c918aba32420c0c5b30b56495c32a85190a3a146c8738303051e0a3405b818102f64d52648c6fd1913004432885ab0b4a1934360862f0f052b2e0bb835909ba0b7c5658c8902620b7c1ac81770b6619541b2839c99130b7c2d985ab09ba495c1ac817700221464565828d052234048738a5319ad2b2e1dc839c94a700cc28e851b011203a401349ab8b7a170c644472d8b5616cc146835b1b051a3610796ce89bb0c441ac8ad10a2e2b0c0bb8367002219442d586550b4a147432684dd0a421a3418183e90e5a18c424886ef21de20f4adb870f0d8a135456084f70a1d1cb6ad48acb1ab51a36188817709ba14844e9835915a2146428e81dd06ce004432a864d061603cc346872d1356354469b816d062e339a4d5c9d301e61cb40918517158616ac2d295a90dde20f43a8818b1582036427b863102c2157411889828e5b145c56186ef107a1d4456084f71a1a342411881608d1b274c0089691295a343a290c9d30a2e2b0c008851d0376350c53344dd89ba0c441ac8ad10a3214740ee8177002208ac1c88a670646358c6a58d3906ae078c67f93911a1e05c466580bf27f61cb415644dd8a3214740ee80110776358c69e8d13062e05bc676435982ee233c1ac83930a4213741dd95a9057e354226ec4dd0a4205dc1ac88cf0022194432a85170a32147432686070d1a0764873835b00da0c2c36284b7249e347c686910b22260a9c522468d919e16ac2d9828d051e05c469086e11355181e1c988cf06ce004432a864d268e0c2c63b8297119e004432885170c9a1b1425b943f0c0e38e48858a448c0f145c8858bd089bb148426e817706b20e4c46783110a2e14642c28d550652360c5678c8b17c6294c64987bf0b8e1fd434685e5054e1e6c6ad91dd0fbe0a0c29e860719a2120c620452189ba05dc1ac8393119e0d9c18885ab0a2e169428c851d0a421b8437b8329159e322c5f18a53009e38e414b8c830c6226ac0ec90e700da01c40c58d1d1a3e4bac88584f508d257524d5c0110b5616cc146828f29c605ec0c08171194e26ac0a78d1c99070a5c2d585b30a2e14741f4835b051a0a3ca71817125d5148626e817706b2233c18880110ca2195428b85a50a3a193437185210d821b0c1f484b3061529261dd8d868a430e4c46783670b5616cc1948acf17c6294c10787f50f361dbc290835b14920a34694828e9493145c64585c70b62169414b86292f3e08e4af0842b012a11e460d45218a2e322c2d585a50c5e18b49a3949b2e9113760bb83590726004432885ab0a2e16946b1852109ba29246418d710c5e479431693472936521c5e882a31915320e2d2864d0a4229243718393119e004432886550a2e14741f4830b190612cc3614c8386b60eec00885ab0b6634a4665828f0c525e7c6b584251ad2120c5d882a3188129261c983bb119e00442d585b30a2e147437086f7149235c41f4835b0c4e337a524c0111ade1954bbf86510b6219349ac84f51a1e5754a2181710316059c0b6924f00ba03eca1c925e89bb05dc1ac80111ac614841c983670ca219345248d711aaa1b1464184dd17bd320e00882a71a9650fc6874a498022516ca0b94b48a430e4c1dd88cf002216ac2d985170a3229245228a070546294c2908a4f0abe35c41ad8ceb237e33c2290c8cf1116004432a977f0ca2145c28e864d197e1bdc2c0858307d20d6c9a886c300ee049c1854359919e05dc1b38311002216ac2d985170a3a06ec2908d631a4e0d646488c83148a19946728cfd197e15741ad828f1a521bdc52996432af134a60b88d2099fb233c28b8a450a322924008851d0376349c2d585b3246e157c6b8835b19e30a3c00881711a1d33ae46780110ca24a2421784310dc235ac6b68d6f0a0a28f2672c8cf0a2e291428c8a49002214740dd8d2719ca48dc2af8c771ae13396008969d197f233c00886511ae2556437b91e49907145c46780110a3a06ec2908d2706220d646488d6302ee350c6418cbf19ca0a5c1dc914117a1339600888cf0b5616c42d296910c5e18c406a86e12a7e13ba65fc5170a3a233c0dd80110b5616cc1ad8cbf19bf52fcb484cbf80225a72641c517119e004428e81bb1a4e48dc1538d4b18ee00446b185190a3a0a9c6a588070a2e320c328864d1ae258bc9fc8e770d893246561819f13a50d662908011119e0d6459a8c910dee) (q (ReplayFast.packedGroup 6 0xeac05b8177074604f205bc0110caa5dfc0c08177074616ac2d985170a32147405b90e7051a0a54bce82b3055e0ac49a5804325721e0c37d945b18a646b42d885a508f20c440bb8011074a143c5d183bd291502de00886552efe0c440bb83a30b5616cc28e851b0c9a0c1c185836709ba4ae41d2892d0a1e0a4405b80f9004d143e28b8bd103022f9433085c30a32246414b82b317be157c2f2860522b25e1226ec0110caa19341858307030205dc1d185ab0b6613740238acb0522294c1b2839e89bb004432a864d06160c1c0c08177074616ac2d9828d052a010c396418183020c440bb84dd06260f046a48acb1abd13760c080111ae50e6e18c8ce88303233c18881770746004432a85170a320e6c28785212efe0e4c48c8bd1140e0eac546852509ba4d1c0c044dd8a32181c56584dd1ae258bc89794868c0f16ac2d98925052114961cd88cf0a1e14841c9817706220eac54683a30b5616cc1e0831506522f8c37b86070522339c0b58d0c8a43233c292831102ee0eac29045258736004432a8525197e1d5c57a45258a3a233c28b81bb073614942d9865502ee0e8c1b283110022149c6a1888b1112050a293c517132a1d5a292c3110022145c5e88d43140d143e1888177074600442d986550a2e14741ae8bd1140e0eac546850f0376350c57a450f8b5616cc32a864d2d360c1cbce828c873705dc1d283118a4e19fc2928b9102ee0e8c2d585b30a1e2b2c1888a79052a241400886fb056627d4bce83850e8a145c5c080110caa1934183839a8e8b5e7432a864d19a21954396ca5324560e7a33fc517170214945c885c30a1e0a5c28c8b870aba149ca5d86270d6e2e342f287b68a4f14945c88177074616ac2d9850f15960c4453c8295120a145c5c080110caa19343c182b313ea5e741c28d351afe067c571839f0616294c1b245258a1e233c29284dd0c9a143c467979d13ea145c5c080110caa34d4690819f15c652cc18545258a4a143c467979d13ea05dc1d185ab0b662b2c1888a79052a241428b8b81002219543268d711a660ef40cf8da31afa2b8c370830b1b3e538c5298cbd029e3412292c519170e145c5c080110ca219342ae855f0ac22e345c786f70d81143e2d5851902ee14741d185b3062229e414681d900e201b4a11801102ee14642d583a30b660c4453c828d0a3a0764038806d078252d2188c901120a05dc1d185b30caa1fc42b44177802219442d585a50c9a0c44458850f1a421cb40bb86c3249e5d14a0b41778a4a233c28b851d0b4a0c4432686e30e5a0fa40bb88b10a1e34844fa85ab0a321614319947d08d64cd2292c01102ee0c44458850f1a4214645c388ff1206145c5c08b911912170c330855d06b6361c6b98d490dde357c0f7883b1072487c3ed85270a4a29245c7867f06620cbc34c8745082a1c5c05f817119a529260bb88b10a1e0c446448d5f1b0e0d6c0088d21120a19442d585b30c9a1b0c0958359171a0a84b9c8a7891630c440bb85a50c9a0d9c37283871721143e1888d7f062205dc2878b910e5a22c4bcf80732f2d22c60bb85a506221934371872d119e31dc10293471202241400886510caa1b0c2c0920309660c2ca388ae28e5b0c440bb8519170e145c5c080110ca219343609143171d143e28b817717020a5c39643118a3205dc5c385171702143c2ae831106ce22c45c885c30dde20ec3ef8a49052e189c6098b8c9493292428b8177170222c45c8850f0aba0c441b386ef1076487c293819d107a1d4448285b10b6616941308095190603cca3290db02c1320e0bb8517170222c45c8850f0aba0c441b386ef1076487c33085c30a4a0f7441f87110022195432690ef079256b435b84c6949305dc4828517170222c45c8850f0aba0c441b386ef1076487c293819d0022195432689f5261e2b8c18585b30b5613741ad8a49053229e41478a532b460e7a524c51702ee2e044588b9106220d9c39648b18622143c1ad81770a2e2e042d585b30a3a233c4fa83e909ba22c46a88d25033e2b8c1c983bb051e538c0b897289163143c467817713ea0a646418a7889bb189c63b43118a1e05dc28b8b810022195428e864d09ba0c445c888cf13ea0fa41838ae3191a48ba188c55d0a322e1c28b8b810cc2260c0ce8311052e189c5c685e522b513760bb85a50c9a13c437584dd1721143e28c8177170e145c5c088b10abe15845c68b8f0dee2df45c884f70a2e05dc5c08b910cc2170c32880110c9a14645c38561171e1b1426a855f171a1b4c41e883f0e1e1c441c385ab0b4a13dc28793b7079522c66c181751a3d15b6aab863089bb13dc5be43118a2e2e0400885b30caa16943268310873748bc57143598b56169431980d927bd0c4612f830713ea55a4571417782ee0e6c1888a4882ef05dc1ac831109ba0e6c2b6878286230e6c26e8177268e0d6418880111162324c6b98c97065200cc64848b18f06004432885a50c9a1b0402c82050b02335c45892131a41335e3c185a500b21d5a668c30b0741324e1cd84dd06220044bcf80691ae60ca4648c757159d1e0e00885170a3232442c287829923194428b85190c9a48443604acb8a3214744cbc1f703b11d5e3ab804715950e6e0bb84dd0736145c1888359132e004437f85190a3a0ad40ec8c91052e0d9c1e587a50e1a324c19183b91ac5324e59b86ef1655) (ReplayFast.packedGroup 6 0x11bca814941a8b23442492ccd502ae3472482c0910a2e146c21383ed1b2e19342628515235522c603c88b11a41240e1819494812312dc0488cd491ff145c28e822b07d25ca2458c17319a5224e1f685b10b4a0364a20488b8b56145c2d285190b0a5e7c319481188de4eb41f646298a2e146431491be8f23145c28d864d07da10a426240e38bfe162203cc0570b6201e43c88cfb1022038c27747758b8619843ba40e38f1e3464060803b0b56145c28d84af097611bc68d872319aa0fb47cf81171a3e3484015814900de107c68880a71a2e1b841158255049e55942418d091a1a443499e80e3186a30f43b082e304de5dda408ccfb194e5a5c3dec14f097634723c8c07900ae1e448e084bb0f791fc66d1938f1b351ef602b80a90b6216cc04980370ca21954326816f01e2497cb1987b780ba062a3c8c07900ae034428b851b238211bc9d383ec8f1f145c28d84272c451cb633085c3102103b602280ed0805024628b851b084e365c1f68d1d08d21cb203cc07900ae145c28d8091084e365c1f6846902d21d6e66a8d1d0e5b0554653409182d201e401d80570b62145c2d285190a36335468c80c10e5a10a42578e7702f20fb468e91151a2e3384222847b0122055c241810f01c234440508d0d0eb61f3c24d85ff267a348435b85848eb700ac28b851d0e6a1c6407a81df03d20b7c0dc8d088e5b01e432695208e47145c28d864d08565db203cc057006e194428b85a50a36193425b80e9097601e40b48d1b1a3a3464391916128ca024465383ed02b2113c215841f1a22347c68b94f30906343c362869717dd1c8e68c8d1b008a012467089411a2d01e625d84b70a2e146428d842707da11a489784450076145c28e81691a36329c68e8d1700f202f40ac840f1a2253cc68781190e4601c4035811b01f606e42548ce11a12594426691192b121f64a938d1e8e4705a4a798d0f0232103c014910902f20c0c6708d09099a07ac88c87190fb21c8c26f94d70d2a1a5c68695611a3d158618c889282d7010c97b411d8c564efa02bc057023a158466c4057823a336468a812329561e3c2748d03023a336468a81231b161cb4659816b005203140a68cef1af244b402b84b3024644b42d985a501f213fc3c893570eb51e4632885b30b4a193436294950eb709841d04057807a1a5408e8cd90ca2193425994491b1a0bf4181811308323594362967900ae1d6c3de84de8f1f34543c1c5b12a6d1d6e28c851b099a545c6c447498c9a13023a2c127002d1cb668a85190a3605cc0b4817502de101c6668d031b0233bc6c4807d01ca1cb46bc8347026e1d1c3a4873d0e565364a758d8d2afa362a396c5b12a6e53546c9471d81ce458233fc2df18d1181e235956c8ac33454292c1232abd14560218a528613146428d954a82d700cc02280e702d6424a08ecd15023a354c1848d6502ea0f046c0411d8612359408a85190a3a345408e89971a7d100e28e851b00625e1a188c1f704fe45ba184cd15276a018c02d80d11966051ca3a8d02838f4bec39441a58bfe4eea0b6c0bd1cc1047608e81a5062e05b467741a58612071c6c88697034905b60b6816b1b020c4466643098612100c28a912c83430ccc3ad81a08a2b34b419086510caa193409581230d8a336418582e315bd100e06b811d04d208146c9862705890c2608e826903ca00fc28b851d03fa4d2c9bc8cb305be0ccc3c88d930052035c16286270c56362ca4c80c5234d04766c9811d023234540d2d43f1b19047608e8d91034a100c18481e5007e145c28e8515268e5e749a593791af2233c65982df00521c2c8d3871d0f2207341998561070e2dfa28ac03f1a5a527c0c7927e823b145c28c82050c4e1624217811c88070c5c1898cef030a3602184c5170a3210246c985271b22526420880db0c5643ec6c442e18caa19349a3830926f1047668a81a51b1644b40f2803f0ca2195428c864d00e604340958123023a363466c948519de106418b80e124e2133420141c78d2a145c28c94bb1b2506960f2867f1a5a063c1708d53034a345438e85250e5a071a170c0bf0782181a0d2c755034a1e3c33f8d2d00a2079468a8515199a02f465982e1289a006c3a2833305be0b8ca248cd88e8b0c5c396c31319de05b46c042e18456093c9a682e11af1145668a87550cfe34b40c785b30caa010c396822b119e4d3428a82df05c233646bc8a53073a05c41b2472d808634543aa81a50f1e19fc696805103ca16cc32a81711b020c4c1de83331af20b7c1718cd914a60d941cc41a5834a19fe33f8d53017e030c1e18ccd196635e437dc25529c519fe28b851d268e4d2c6bc8cb3077a02f4303cd151b0205c466641a5837e0ca41978d2d034a4d3411582a51aa6181c6c580c5196619fc0608ccc8cff0204a2646078d2a145c28c956f1b2215842b38d930c562e0a2f2c0810141149e10286270b11100e2018d888a4b079418b81c68a430a5456582908a1f0eb444844dd875a29a2188c5190a3a09a413981dd1a7d06063d6917482ef15842af87be827b16ac2d980b78086011c14a401182ee0c4409e80b7030200441d28af517ca0e04191839d1ac104f626e8177074604f405b8181062200442d986550a2e169428c835d0eae149c0348037006a00c446a83a106461e5c1309487237e35c226ec311075605da05bc31102ee)))) (q (q (ReplayFast.packedGroup 6 0x6c14140c999f6002c2d986551a3203040638cc71a1a0c44a7185e51a16233c6888363030e344c18c8347168d022668483111a160b7c9a6875508de061c68940798a2e146428e8c810312201c5e540558062147428d816a8017032400580c3017a33240b98d0c80171c743058309019202f405d805707ba145c28c817700f2002c565817119c2331c68d8d1f1a162f2c68b8319099a344c627911b02f64d5cb4b400b80f2032405e80bb00160c449da8cc6801701e438e81770c160c24028805500a602ec02b808902e2346c6858bcb1a2e0f4c26683fd0e861eec00581ca82e305dc094817124b648fa0b8c2030b5616cc31594af0589022606480bd19c205cc66140798e3a05dc3058309019202f4565807902e2194432686c50112343a0b8c5250e45022628c8d1b1a3e2f2c34b8b8480f32b2c32881770c9a1b14184869d011205c4bce88cf00f233e418b8d4882e3194432686c50a2e14640b88cf519ee2f6433f839a82e3194432686c50e921cb2044cacb199605c4044474980ae0f7428b83171a82351cb1084cd0d2e3142396cd6d062e3512391c05707ba523a38ec0c9017a031468c8173199d182e064860b018a3464061943f1aad182e05d924f0c1519fe02b83dd0a465884a43831719c5182e21680c9018602ec68684a90c563482293c05707ba1d22064c0c9196a329c0b98c9f01820c2465b40c9994e03240b98c9e819303246518ca70176030405f8cb7195e149c0c58177197a328432886550c9a04a409582e119620c2c3628cb92a6632a2293c0bf195e329c266943f1971032665180bb00ae0f742d880c9099a32e42938c9f018232dc21684b3299d03260648cb70182149c64f40c9994e015c1e98ca300a201542938c9f017e32bc0bb8cbd02d2329407281070e7e1ecc1fe853b0191149e0b98ca688df014418c93ca87371a5c63f428384ce13ba0bbc42f0c5103de1e983f881bf580c08240c9959632aa04cc5170a3a42c49a5922c8123011438e40899a720e6c6b140798c561c0a02bc08902e6015c04480910a2e146c408807900ae022404c8cc1193e051c0b48cc481230264048818b0c9a04ac26240998b6212eca9b40918a2e146c0378892811322c403c80570c9a331c044842b0192037c07b80991b2e024426240f78d725d8a06fc5170a32149a04cc057116201e466380c919aa343c08a8d190056145c28d808908560fb4222855d0a32193468680c703de037cac485890d6e1bdc68d8723098a106465388ff09e203dc684949505be0d6c685803f0e2a1c843998099000a03d207bc5b30caa145c2d2864d033a0b8c185826113c21cb44ef40df9a1e34340f78d19018e335408a802b0a36145c21583ed008600dc2d885a50a3a07ec1008d0b1a1251c401f80f71a3612bc23d8081004e037c07a8737234e524c88a40f7807e34340638cd50056135420c872311fe40ca064c5170a36022421583ed008600dc2d885a50a3a12dc25d8d1b02ee346423d84190192020401380df01ce03dc07c8ce1235a525408981df040e07ec1028d091a1e342c686802d062e031c9ea41778976347428a8cfb0f1e5172066c14f19f502264828d1f0f2234240f6802d008600dc28c851d1a32106c04484b71a360334686933d14a6031c0bb875925f63384073916101025ca4a2a8d0b0cfe4d320bbc0c70f9e12ec68e84b71a36141424e8445089e540c65340cd811212dc68d8d191a3e010c01b86510a32147428d864d0622342c0bb80c5194e020401380e719c2033468786c50d2e0c5c5c2912f1795033604480430a36147401b8d1902ee03146538081004e039c67084b71a3612ec68e85050622033428c8203224a107c68b8bcb099a31120bbc7911a120c446858089096e346c28a8d1f1a32106c0f6802d008600dc28e851b02ee329c040802701be039c670811327aa0c646898283247905de3de8cfa8113347c68c841b19aa11bc65380c502ee022408a81171a1e182c68d40898f22342468f81ed005a00dc45183111a16010c28e851b011247540138ce101be4f5418c817b1a2505de68c846f194e031466a8d1f08361e4468481ed005a010c01b86510b5616cc28b85a50a3214743268d0d267a18c4b948261147e21ec52381771f5e4754670810f0ec209a40aa81531a3a344425786e10d8a0e8416f83352066075c685446f99aa010c01b80c9010211bc0878a4919c111be68c8925018e11bc6864a49a3aa33ec0a595131a390d766898d090622342c06f8cd50b6619543268ce101e20c646f093cb1a220c341ae875505ca52f41bb8ad288df010c28d851d006e02040138cd50caa540c2378d1d030603c44a0cde102ae3442492d5031a3e1e4468481ed005a346420d89250e321f3c38a87330086146c28e80370102009c06f8cd50b56145c2d28519088a11bc68e946701ea51c4a7186bb0c16233c4a0933d0c62572c27b849c924b010468b841f29251e462d885a5120a292468e892519aa1e4423d815729c609546884a539a1e347c328864d09aa1a5c3628940924b292468e89251a1e347c48286510a2e147432684b71a361b1434b894126964d1c65381591a21292668f89251a1e241432885170a3a19342578d1b0d8a1a5c4a082e126964d1c28a8997994e52dc68849418b56169499e86310f7d2496a3b935705f6335468889251282) (q (ReplayFast.packedGroup 6 0xdc713907d089a422a34cc2d32b490d0634c86290682220a36dc22d036218a44be894511d21b6c422870d2ed51b6e0b585f30cfa508234cc65d006600dc42388450fb61c3434c92bb09aa13c4261469b8ce2131a2ccd0a92192301a1a0c849108e487c3ed865d006600dc987869909aa131c33c867111a102ae10b81b100ca018c0188035135e19c405585df0e5a0e5c130818b0dc246dc464832f1ed508de4a9879710c906c60bd893902d606c411b849312ad08de31486fd02d605ec11681b10c5208dc3cb887f127200c401a8341012e379a1a0c16b02f608b40d88629046e1e5c43f89b7127213cc95d883d0e1e067c46586791fe508de49c851f00c600d401b806700d208dc2c684ab0df212648f1908a845b0d040bd816b0d9a018c0188035006e01a42cc81b1131e24e406486750a6e1c7437c85b90bb608dc255822d10fd16660b58035006e16644b480c90cea14dc38e897d0e5a176c4ba865b09e21b6c436459982d60d040bd8063006a00dc0348599019219d429b871d0df21cb42dc85db095613c434d893b10c224dc32d86dba5ea5074419469b8d9a00c401a80370d361a744d7822d8bce12647118fd120f236643018449045a567a34ec67d006600dc32d92d910721f6c3aa469b910621e496c85e7093250ba2ccc34102f624cc2cc879710de1a6c4c9865b25b220e43ed957911d91a6e032806300621a6a2ccc93300c6019c034858d131a12ac24c908b0c521be21a0c17b00c600d401b80690aba1ed449989690b322634255849911da263c03280670e020d0419490368b3300dc01a87b512d2263c0bd893300ca018c018879710de16644c9869b8ce21cb40c58097070637743708dcc8b334b64419909b02d6301c4a4417b80d20194019803709fa1394261416b806600d403380690d3626ec34e89b30e9205ec49e90bf132a163432e86db0b3226fc0b5867911aa1be47618fd305ca0b8c63886ee82d726ec2cc8035217e265432e806700d216344d989bb137e1d2401980350df23b0c7e9872d09e25b1c41c87db02d61d8a396c033006e13222ccc033006e19c428184c882f71a744d980670d3601a42cc80c90b1a26ec3a4817b05be26ec0328033006200d401b806712020cfc19290311f863aa4701903f05ca114481386e1207505ee34d817b11a91b6e34d87671375166634e89b30b7e1a6c4dd8749006e26fc32d874311aa1b6c39696c7258e20ec44489810f861f7c24c80970b311d9e34189008ec7235433c8033006e1d56a9586988e9301940318035006e019c034855d0ace1ed48f947438d3a26cc34d89bb137e196c01a80370db65b1c41c87db0e5a1ed42ae957712011cb64dd89bf0cb626cc36d96c710761f7c2df89952bea256a36dc4f313011a762fd80110d3a1b6c49e469d8e3a1a744ca471d806a00dc33a87078b9e14da36dc4fd147243fa34ec629137e260434e849312b51a765e089808d3700cc01b866b0992260427884ff09fa26fc49e85c90d365d4c2978097121e265433086db10761f0c861895a8d3700dc019866b099213f449e84ff137e172427884c709aa26040328063006a019c03489b30932256cba185e91fe619843f391f30fbe50b43da468d8a22482a33fc5c925fd19be3cb898c8c5300cc01b867109fe1322305c5b90b8616f4b1a898c8bcb16f436c446f88de232c19188f688df0ca419788b288073a54b0c8f0087fb19a4962439b86d657aa1aecec1028e38921a3c39323690c4648a80c9124d0c2647680c911f50a564728957064a22f2141c8fb11a20c944db41cb872246d20d1c5cb0d1905ee4dd89012b4a0a8c169892a82ef1444401876b24a905c637b88d282d70b8c34d40c98cde5cc2055c2170bbe52e2044c047008616d42d682948103107cb8a407982720b6cad14051a26a4c140ea404b8972195a006c241256d002e0068ce1001602ec0258cf30182330ca8194e30316048c028404b801a3384005805707ba193403c846b29fe012a03cc00d0f063382025c525098d0036025800d0176015c1ee864d249e131a028c05d0caa00c404e9161027603c2025c00d024602ec0c5400d801602ec02b83dd0b6216cc32a85170b4a147403c805119f603940068d190182031c6638d0d0086020418880552a06538c9a585e51a1603c423a822b1a1234441b180890966346c0258203224a068c68f8187084a344c68b83470632133459e404b9a225ad434e837b15a500360288cfb01ca002c2d8816b19f6002c28b851d00aa331c05f807d1a1a4d2c0bb8d0915960c2402b8d1707a6347c0258053005e342c5e5818f001a1c1c3bd876329ce02ac0e440518016015c1ee85170a3214740288d190192100c02a80470092331c05f8d0d269605dc8858bcb131503260288d19001603a40be8cc7017e3434aae8d1d12823352028c00b00a2145c28e817080f3002c02885170a3a01e40648d1902e303040638cc71a1a015428a934b02f60d72064c00b017601e4a9f88cf00ae0f74326955d019203a426440c98a32100c02a8061008e01244d38cc7179602fc3148d0c80f3002c02880530176015c1ee85170b4a14743268cfb01ca03240b88055198e02fc686934b02ee34248858079119e55b423586eb0dc618ac3f582bf058e09a40fb8d0b0d3a04143b3952e80f305dc184807882e3032400585b102d7) (ReplayFast.packedGroup 6 0xd0436c855d052e0d9c3da95e311420a6c437438b864a13c414a85bd006e0e2c422870d2efa4aec36c88bf12d20e3c963886c8717257c34391a305290c9614a85ff0da20194031806700d20e2c22284ab064a1be439686750b1a1d0c1fe838d16f10ff6279849921110c96019803706490e2e0198037064a0e2c4988033006e130c26a82950e5a24e433a867d12665054497438d8ace25aa1c5c06300d20a542ff8037006212a42394389913a45ec473429587120a544648663071625d490c8833213602ac453917b11e90a5633c80ab0712229c019803711ea45ec425870f0992131c14a897487131c7428783fd071602ac1c6888d10a222840cf80ab10a222343688031006a0e841c4438d87fa143c2cc886f10ae0e343778833213619be8bd88588b33143c2cc869d217a20cc84d917b11d916661c7838b012e1bbc419909b22f620ec3b7838b041a172411d819f1165143e1fe80ab0e3a143c2cc875510a116661fe838b0e3a143c2e485f50b3221bc48a820d06f21c4a2ccc3fd07161c7428785c90cc2166442d836f10e916661c786610f2a1bbc419909b22f6236a287c2d32efe0c8433c8033006a434c1b380ab0b32228428788408b330b4cbbf83210cf200cc01a90d306ce0e2c2cc886f1062025c31c95f68b330ebc2fa82d32efe0c8433c8033006a434c1b3838b0b9219843fb92a705321a1c43443fd806600d41fe86790b320e44869459987fa00dc96385d50716172405585990cde225448a85f5075e1984953868911b519be01b92c70716172405592430c1622849be88908b3319e43688033006a00dc1b383052e5e016435d84c687fb0e2c2e483fd0b3219bc3b1836f26b91d8e2ea876306ce52e410d838111691d8e33785990bea0ff41c585c9254e1a1c34488e68cdf1984331869c8b330ff4055888d0e3a22841c086ef1066426c2cc876322a51666055868711390ff60558fb2871702ac1c583fd0b3219bc3b88899117221841d7871d1266170c05588990bea00c401a930d120e086c1308381052e4e2c46f477189fa563236dc5f9171116661fe838b006a24dc4648879217e17844c685c30db616643b3c68712c91b6e05588a7076e23d22ccc6630156229c2fa930d254e247c1b3821b29710ff61c580ab006a00dc1fe866f278e1b6c44c893310c20ebc33085c30b320d9c1c8935d120d1666b9791b50b320dbc48346db8cf200dc01984fd0991182e10887cc87fb0e2c055806300ce24dc43c82c5006a42fc4c686610cf2182c05588a700620974875836710ea247a1c5c0ab006600d41c586790db6229c49b90bf131a19843ca891f21a60b4c1b3977f05320ebc1fe46db8e3a19e411580ab006600d43b390d305a60d9cbbf83210db622644998299075e1fda3b3c22b0ece1b6c48347678b960de410788430ecd1c4e1da87128ecf02ac92187130ec717cc44d47559142225444886612d0d1d261bc87128db700dc64c438b8db602ac38e838b111a23042fa8385075e5d6c377438b8e3a02ac331838b0e922284959819f10721e049bb88908e9317d485e883321365d7a36dc0ab006a229c49b88c9041a42fc1c090bd05321dc44c6469d8e3a230234cc5cf006a00dcb96466f8ba617544304605a346451cb634599806600d4af18305052e0ff619087f6867f00d401b85d90a6d0a0e2f3860482e317440b8422d80ca018c370818b07063d320b5c035006e0ff2055c283015618a411640ab815619ac01b816b006a23b418488e70f6a42fc297855d11be23d430585e7123621243ef8603093223a2116c0ab0cd60a0c0b58689067e08b428f8599070a25242f9896909ee0b0a2ccc16b0d1202ac3358037006600d428b87b50a5e15c44ce83ad070a17b4b2f96bb0cc6247c46482d30d62131a28fc037132614bc4d7433f815619ac01a80370a3e0cfc4c992c511050cfe055866b02d600cc01b85bd067e21bc8bf88450e1a4ab446081cb122a48ec9f0451f82d6147c8bf816b109a1c441d683852bd1147e2e085e70d1200d401b89930f6a0eb488e433f815619ac01b80350f6a42fc29b85710bb6218419f886d109612643878ff2845b02ac01a8037045a14bc29b85db10f10ba634885730d7d0a0e14180ab006600dc33584c905d213c495d862911f50ba6174851f09e24aec314897c8a3f00dc0558033064b19ac26442e9864a212c38780ab0cd600cc01b82e88683198490c4325aeba05aa141c28306490cfe0b586890dda470c2f9894c864b02ac3358037006620f438788e905d31324263829589e213542844283aece05aa11bc5cf0a6508b6337886e83634e2c47d417ba3f622ca055c17b015624c40d8822d02d6237c8fd89070d3222e4314893b09ee170c16583250cba0ba4369886110721e5c3ed9583126d02ae314822d03620d042b386db02f605ac0318069094a0a5428f8283046e1e5c055429583621b6c0b586790e5a13c414a92d91066426c60388e50d3247ec4854295806600dc4ac952b0b310a0e0b58065006a019c28f8237110625640cf8493067e0a0c7e042378ace05ac96c883b107220cc90f87812136301c11b838b215a239414a82cb28e5147e45e88d1180e451c96c43418db605ac0d8867d045a147c0bd87490682301c432862912b213cc34e89830cf2067c45e474980c6019c03487970b1a12ac38087438062))) (q (ReplayFast.packedGroup 6 0x18c033800f058a05ac2fa8295006a00dc116834707fa0c4442d83bb11b63ee4804917b0a4650aa116c38d02ee0a84055806300ce003c162816b0bea00d411695e322ce0d9c2a7837c845b08b41c68177054217d442b837f27162162116c38302ee17041c6820d054202ac0318067001e0b140b585f50d9a00c401a8037067a3edc8038ded1ffe35341b9819f0a46459421a844911721774116847c86e705ac0bb80c9052a2304ac88308867b0e340bb82a1075e02ac0318067001e0b140b58295006600c41be833d06e60c421bec38d02ee0a841d780ab00c6019c00782c502d600cc01888b506e70dcc7518df5095630ba1b9c06500c600cc01886e1031645dc1ab95b2867b05dc1c683af2b1e1dac84d974e82ef09d4055806300ce003c162816b01920e342fa86cd006200d401b898d067a247c1a39167119221e41be820d0b8e1db40cf89092ede377c7dd8fb702ee1b8436f8449086a11f449b433d801e0e3419e88c906d21d9c02c433d82d6003c1c685f507fa21e447a82e586d65aea13ac16b001e0e3419e867d078e213438883af05ca0dcc13a83fd2e5e147c43c437385ca0cf4055806300ce003c162816b071a00d48b388792cd60dcc46442e5867a02ac0318067001e0b140b580c9071a0a5401a959705ca0c448b3886f2cd60dcc46042e5871a0cf4acb83af0cfa0f1c426871102d60324007957b11820ff4b9782e510dd0f1eb40838c867b0e3419e917b11ed0cf60b580c9131e02ac0318067001e0b141c6803510921dbc19e892322ce21fcac788cb06e70e4cb97433d801e1efc1c6816b109a1c4442290b7075e537c46583fd2e5e21fc172c3672bd109d633e800f071a247c46481b186e601620b5c16b001e02ac031803500ce06c416282751f7906c614a800f135e0a841c6416b852a003c4d7838d054209d414a800f135e0e340558063006600d401b806703620b141d78ea30986234419e82e505c6220c1e3816b0f52264c3ef85bb2ede0a0a261c0310156018c033800f058a37d40198ea3071a0a544d78c2f006a19e41dd90d309570d5c19fc1471e190cf60d88275052a003c4d7838d0bea1b340558063006200dc033822b041a17040cf82c1132640546fa8d5d0cd211bc19f880f1276112419e41b184ea0a544db81b10956220c33e8295001e26bc1c685f52b2e59acb40899311a2212433c87df08dd12ae14a89b700ca019caf18567124e0e444688343065e3fea0d8c295001e26bc1c684ab132606c454a44ab80c6003c055806705820a544d7838d006a00dc2ed92c70a6e14cc46886590aba560447d446f806a00dcb1a85350b72566a13ac00f0dfd06c61db88fa80b30b349bf400f80b20e0c1c683af00b2003c33e968105321eb2007c1b1071a016414c83af041a17d414a800f2d02212442687770e2209d423784ab1196130c28fc367235d12ae14a838d075e016410685f50532003cb4088490eee09d4237884d0e2248840e5446f837e26dc2f889a5038a23ea007c2950d1223ec342868900b208ac05585d1001e1bdca0d88f0801f174406481b1071a0ebc02c820d045617d4055800f0026263c4d088cb0b8e14642fc84c307260d9c49182292b7a4e120d8c059045602ac6ac838d05320ebc10685f5052a1b3401a837d2cd606c4342846f01921744255898f1342171c379819f0a3217e40bb89231f6e3ee421a83550b6d12ae2e880c9045602ac6ac80350dee506c7de819f131111be2ff89b7134a147c2f8958f037e1dac919922283630e3402c837d02f70a641d787ad2d0101661c682950362016425585d1098605ec23795e329720a5c10d8923116a19f41d7832f2d022134388837f078d11be0d88295071a016425584c3006600dc42b887f0cfa5a0442387db2142135434d417b83620a541c680590956130c0bd885710fe0b3433e837326fd05ee0d895e3071a0a5402c84ab098611bc0bd88ca88df0a5c1c681b1052a016425584c308de559a255c883136e578c2ea829729725cbc10d88d12f36249a02cc1b1052a072c44195e30baa0a5c02c94b90c4e18ac255821b124d12ae0e5838d0bea0a540558033002600d403383b50956234418281d511f60c842f886890f162692255c38d04220ed42fa8295059a0da4a6f937f0f3619ec3428777244e26920e5c5d10cce12aa0d8c38d0bea0a541b38629110617542cc89b7036208443cf88fa83630e341b385f5052a00c401a89270436072c13088d1052e06c22ccc5d506ce0e3414a8031006a19f42b3892704360e4413088d1075e5a0414b832f23e1159e33e8367071a17d414a83b504224dfc9c382c9059a2344903977e8a9f4e2c46d450f8bf215cc92385f1171250ec11f854f08be5dc2261c5d10cf25cbc255c6f70dc90ff6055806300ce0e5c16295e2871b02ac14a862911550e2eb028478871302ac337885086830dec192c3b50c150a560558341052a20cc84d8325113245ec46f432589fa0c9214ac341064a13c414a85bd0bce0194031803500ce01a4b6392bb0db2196c331836707120e2c42487df071a42fc4b588c1236a4fb448a438d815600d401b8899126622e43da92c70aba5ab4430438b852a0c9427896c70c72468a1c4c035127242fc4c7434187160a542f3832509e20d0448d80ab07110d0624c85bd015600d401b8849108a1f7c38686030c12) (q (ReplayFast.packedGroup 6 0x21a60ea81f903f61b02432d17103a9111e2f3820f054e0ea41b594db0f924e14406844690c30eb4344836f059e216e1fe957110664f8242cc073259520c6890883121cd215e1008207061521462e6915090872a1464e468d859a1a32420c3a9151520c62b796a290235bbc26248078752454c85c9324836b0bec0da4801842e5c5a3fbc30705aa07523e8c0d5048a0f16a78952c821300f4084840f24dd0dd61d6909d2eb9037e1ba83c4800f0a9c14c8a96800b078c7e28729015a001400380de8f9f4a6c89886a524e91f361b6925080cb199c2b992472876581c8f286bf085a04b403247c9841e179c153968f2b4d1ef62fc85d10b6d1eee1e5922510251ece2a490e6806717241c784f9006642ca3cbc5cd0ede1f0c04b8c0e8f2b0f9c07c80268f2303f401081b48f1f16f499d891a8f1b15e44c8478b86de0ea48a98845216e1c3436b863f21891dde1d395ee8e9f20bc8b1915e8a5316fc24a9616838b0edc0e2415f92da14a44d180290056057c27a89352356509c098836702b626a43a5909b0e9e267c603894a8e9f14a44d1815f09e226a40b8878c82bf26a429489a30e9e24d4280894b02be1d2c3a9909b0fda301c4cf81711336125c285415f8e9e24d429489a3005200ac8d5942702620d9c0af474f93521d3c4cf894b005200bc2498c07227211523a7c9a90a52268c3c5874f10921ddc1b381cb0f1b266c8bf88ee8f1714a44d18029005e1f0c22a849913361dee2e886f722751dde014802b02c11dc62e894248a5314a4439838f0b96252c4b189a922be211438686d909ee25b2294c771126a25b4014802b070e13dc2948161130e1d4c41f92e30eed1dc64b6894b0b9213cc3b887c310764a32294c5c30dde485c2944777a18223123b8c029005e5772294c02d005e1984294440183b6077403a80250801003e00790f68123003c0484757801e1d5a243c00f090d191e00786468edb003c5254767801e438a3b1c00f2c011d5600795508e87003ca3a457d801e15f2396c00f24bd1c7600790928e27003c9094709801e2002379c00f22d51a7600791688d37003c8b04027801e009a03bc00f00ed08ce00785d527dd07160e28648845f08cc1178de48d33400c80084831cb119be70982311f951996bac83b7076a2d1232ed6ed00ad196633091028c931a2c8b196748c73076c8e581fb0d8d18a62ca859b2eb61b4a305d75b2f09176e08881048b8f0ebc5e245b989e21e0a2ccc02d2ef515d632e87d08acf1754b7045338cc214ca13ac49504e9153e2e1937c88170ecca0c40f7881603da1c2c385187507860f0952e8a7b19e486343078cf20c1a186c679061914d610b95ae8a671b2c96f451f8b5a5b12261c6cb2c1112ae2e9970088df48c47ab44498cba38c21fec3ad25310fe601794fa87bf0dac71c4205801e10c41029202878f0c0c46b43c58e1a42dc16693e90b2a0d221c6d13f24290bb633a83eb217e067432482ec87171a1cb6943898b660d920a1c00f028647021c0c6670dd50df66ec8f9d089a3e321b9d28f0d6e4972185c679061503be35786a301dd0dc62ba91d8868f003c57641c9807e1c240e440098e561ecc057800907f10d0e0929294867b55b4051825329e10c4629e87c909110c2633584c4823b10b408e42e58826106c83a429b8bd21f7c3e58495255d09d621b85e9091108ee27c84f518f5067e1b8820f059a067c33285c7107620e4419876f0f02129c11d82ed028e0d3a05ccf8907823daa058c41507bd02ae089810680d3126424a8ba680cf003c03b91ef040a1b02032c00f01b6314c8f786c080c7173c2bc80b8806f030424180b0806b41ac70c844d20c900c62d185af04c9004e92891d12149003e0188275002619e400780ab006a00dc457892b06de0e9c031888905320a6c4ca871d0a6a26cc2ae85eb08de50d4407863f2e49018e007801300ca018c01b806700d24b1c8f9829b84ea00c4007892b015622bcac5890080671dbc41d86d88063003c4ad8141006246ac49e4031801e02ac45785f7002619e4019803521a60e44444820d053209d42e58d590d9600c4b148097086e2c9214ace2d1d3609cc74f42758c52003c4df41779c9e09b47a3401382ee004c314800f0156018c03488af137e26cc4ad86630b7a2604254849704ea24f42798ba884eb18a400789bf0b7a02ac45785eb006200d401b847309e25b1c41d87df0c120a5c14d88890bc20e2a11bc5b508f108b61d8930c82ef003c46a4013801e2354314800f01560194031806700d2004c1a188af137e26ec1978381045a157411b91f302ee1bbc44488330baa129ca6f892b04ea0a5cb0f87f6845b003c4dd8295132a1a641168236852b18a400789bf0702198c37788390fb655e44804275806200d41e24237806a00dc11b422d80ce01a438e858a82ef02ac01a822b0532067c6ac8fb4802700dc297800f01560194031801300ce01a40ea83390be205dc480878d23e505de055800f115d05ae8038df5046a3ef2064c6e30bbe0e62007c0ab00c6019c00782c5071a17d41d78177054208b410880c92bc60d9c9c383ca819308b41a2838d02ee0a841d780ab00c6019c00782c502d603242fa8295006a00dc1dd8fb9201209d4406831110de0b9418443118b76148c8424275845a0e342fa909b29b60e22116c38d02ee0a841d782750156) (ReplayFast.packedGroup 6 0x1392646cea102923c2a644cf631f020ef47b94c8385420e9c1b68ffc970b3d5c5c28e8699030c0c1304c7f84ba30ec61a4c7782f231c60c1871c92434424490839c98a716942d9826498a337540a68efc94574f9c51545378cea145c25b8c350a6d313e8d596dd09dd094e12082530b6d2fae5f58c2917d612546004c3b8b4a16cc1314c35824e44ac9cc804a985f54e40514c138b4e4b5a607c5a32d492f665ec8c0f1b5e056474a4c0f82ae574c6ec4bd99b9a574c7454bd3887a028a5e2cadf09dd2f065e08e9084af108c20242438486095a5e0cefd028e37525d4c12724f111c61238471141d2e262f0847a970b05546e44b8382aa376a4cdc2a713352e0633a9789004d2dfe33a93ce96f300740ec4b6985b6009a592cb7b092e2d8a576cee120420c647ef425984b254c256fc5a72c092b4e15088c8952f3f2482d8523209d2a56498804e951f0a843dd4a5387b6009a525d6390c11292635b899e948f198cbc249e1805600bc0148db692fb54549cd89e0808301044be4115822a39e40888e88948b17fcb4a84972de5290e0ef81db03cd26be4d780c701863752520c02b005a00a46d84a3fa2165ca44374a3988461392172c40d05c91976326865c94670c5418c8f3a9457193c264469b81e21a6a011c51b0045287ea289713061d00fe01e803e93430c4c762498d931a2682507c3dd00ae095412d82470a624aa42db49ff86a6195a4f6c1e903de3cba4c6c0c71319278628e86568f4300b429184170f4100fe020803f1db123464688c0093bf07ac0f98f36937f00f44df49c78b52087c10b87d6937f00ec7194115822a043c7644939927624e24ddc0bb134a010c03b49b7808e01da4a5c0e5129526ce05e80c51cb926be6e480c51ea526a672180bd1b9126964d280c5018236924d2cdd5017a39224d1c1b7061526869b393611cb907f60fe82030615267e21884e4933b1bbc330936c93370a844e74995854e0a844e3498f931e3dea4c9c5fd2c0d263e1e18f6a92bf257c75348c98bfe2a3c4648a92931b02fc7244989881a420a4c3c01b0215260e47690e706192606118886e92fb00ec71b4979817e030c6d24975a53a13224b6c117021e3b424b4c0bf1ca1259615382a110a9258e28e85a50caa1f5c185495f87823ad24adc26b04de38aa4acc66921a1255e09084e492a709f41dd494d805e4a424a5c3152a15252667d8cd50292344207bc48329d64f6407b49459bae053477f49418cf20be432b41e79282079c0f881e31fc5079e4a08fd503ce3fe24a0c1e503e607bc7ed493d9fca078c7fd493b83ce07cc79d49399e8e07947b4493783e6586a49ac1f703a924ce973802692631efc24c849717dd24be5bb83b7157524ae0a4814d1b5d249e8cb8e8a800b09b400249259b5238b40a38e3e88a311444928e2508963872492c44d089e41ea228d0791c46114484449239cbe120c80b466f83d607bc7de416b82d64994337491f85422a7a48ac3e5004d243e0bf91aa921746cc013490985e64412483cfab02b2377236acfab02963a621bcc379041e172c36a8348920b226c603475f85561d7a480c3f7105e5c6424640658d2201921a3c12901b20d1a3a4c20f0e9123fe33c968c91f7172c4bc48f7841e0de43cf43fb8d521ad4a7c8656815f120ca7593d907f5000601e93bd015e000438548f581aa109ca87454583221514023842b0a5a4484b6f869d25510e2e16683690cc60e2a3ddc3a706d21eea478d3810c021d3a2aac5fd0aa923be2748188900b28b44028c5891db06640ec48e9a20a1aa426248e79f1611446ea48e59c923d041368f5291bf169437148db80e603f4408488989fe222489d48d78d121a143438b68917b0b3445e48c58932231246ac3b1076a2d62468c55f180522f61658b3e83f7011c0fd8076845f08bc45e48cb9b9e3db40a98e8c91932aec24a8aa0918b125450e4235846a148c43748c180d24c4c5e1406980d22e5c24b8b92917f3c3479386011e5522d645a9054917b3f241188e0a916b22d445c83f716ce0ecc62648b996ba0ecc61948b596ea0ecc63740b78b52168c05b48b3805e00b40148de2916322bcb2c8bc8915f599c1da83b314e122ae86e819a86371a2418d48a78a46105c3b448a387d20c1a450c67905a60e4c867489d86fe4e2a44dc84b0e1e437a44cc499238922562208443004d224616a81b690f31244286434d84220ed41a64871ace645fa437c87110de28aa438ca43148a21c4278838710f228aa438ca45148621c4448843d141e13e444a89ff02821bcc515836710f1225643089ec91270e941e44891948613bc098814113fe21fe1b690a690df13fc43785a70bba13bca9b8a0f146605040bf89ff148a0ea427a8f8490df29145198a1f22be212c387942509fe21fc4ff886f13d921febb4889109ea283a437c3ad10fe47ec4ef886f14812246bb490df141d21e643c88450e1a1b64343858f0b921e2c50793e513fd223684b88898b4e13ba441c679072646a243fc6870de22134388836907920c8c4f6475f8fbe1f2c24b97270552122c24484110ebd21ee1668369069121e6bae89ec8c8f110432348358a1620d436c487587ba015a437c39313fe0d9c27f8171147e28cc4378a0f148a5e3c42290b710e75bf496a486f89ea12645228bd3081521b685092c1264904e616d813906bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13dc5454e579f4e14147d048e98dfa46ac0bf88e90ece19ac96748e9887a175410c90ff0c3e185412f92b5032a466433588e919121414727d5b11f0539263b186a30c8d38f610c8dae9c7306740314e379eea14147b94e338dfa3dea6cbcd97178d38c65d78493174138b606797328c3f184c30f4e2b8b4e389e2d686329c4b2b449028be49c3b0ca41ba4e03a57e301a6f4c09d0d39379e5e482a316f937969c486329bc73ae479081471c31377e6338bbf23f62dca6cbcd9718f5375e1d7909d2d01374660580971479370e63a8bc323f62dda6dfd5fd08dd369e60c8493187d35466df8d5104d609bc6d34d519aa236b26dfc95b028e36de6db826b04de38f26dbce4104da3c1a4adc95b1d3a09b471748d5953a23545d14db18bf236c2118c2e30462275a237c46f1ecd32e6078836119720d926d8cd992ead36be23d86130b6d222e2d585a5111618b26d4c67d07520b34b7a90a09b4b59345934da397860ea463a461f8c3e16da1bccadf04c2087452940df8de2211485b870d1b46369406f837913b9369659394051475368eb648bc6888f31ec2238c669b3710c421686309b3310c42168634889f10a42274c9d993a2f941518b909b2f47ec5bd447f8ba611fa6cac4e91f5d364e6c883a0856f0ee415f42b5856a0adc03b4d9185720aec03b43df87be2e326c6c4f725c5362e2e484f3092620d26abcd571e9d19fe33f88449b1317249534d83947a1fd45be4351978e2afc1a88b7a9b03426c8c3447f88fe18ca6bec33500ed35ee24993449af30c8c1ba4d7787520ebc543496f92de2afa320c5f30b9a083ca02938323be19049354d738e0634825a8c31716a101a614283a900d135a60a0839e93ff27fc1ce42859ae635a424b8bf284f309e414285b69ae712646b446c98d9209ac1378e56815f10340574d719d76386c0a38f229adf3c7470a81471d6935b610395189a9b1c940b64869833221a2405c147117d002640580090e7d25be63d8bc7164e25bc636460b8bce182a4cec64f1a99111e2e1899c80cb174403243438b7e111a075c0eb0685190e1b786429ad7043c97945218b5614823dec5d11fd517be28c87bc836b07fc0da43118bde0c420d0c1eb0341156633185588ec719e43b14d69986612546054d659e5e08c46e54d639f7e07a47e6435786ae0eea6b0c3b90519237e32688de8413065c0c982089abf03642544d5d82fe02e605c8f5a8803152c2004d5b8bfe1c026accda502aa38a26abcdcf04623cca6aac5e115be11f26a9cf5b1ca202fc0024d5184da37aa6a7c2731bd1353632a8ca09a935aa42774d47a0e240f41e0901c9a8b19d49f149ed93da3cb40f58f4a8ccb19941d8cd4517c60ec45c74d458cca2b3a53dc3af14f5239e12a90f100da06da1bec8e706f9345e2d185a90519239e22588e685630a8415389c8855f0ac41578076996335146588e9502a239f2658cd451a2e32c26a2ce8b1a2e3dda6a1ccc1194133b66768f9c9a0b558c5ec446d88da341244ac89509dd350663481889a7f46ac2514403880634fc6df81551cf934fe0a7814b1b5d325e64b8e909a7b011c0cc869c9a77455c3044d398b7617044374d37926606f267dc14b19f520de00e8197106d34d663c8faa9a67338c673814f117d34be06c8e749a5b0e7c1ce8255061532966528e989a5303040638e5e99e734a46794b839f522e0c74b4d2b8742263a4d9c0c3136526a6943830c92f30324338839c819303241ce441792f226a2208c417082241da681ce051a063aaa1aec35d1e51113e21684728897113c2258dd09a533bc47fa8317206d0be617c82012735349e3aa830c96ff2dfc0d58b80994b055c7bd42dd8b5e168c1308ca505b900167ad8e511a323b540028f489a4b13a45ec4d199ed63b5418b8f489a2f055c0a58ef89a2b065c0ea4d0d8bc2091c2db4d05a9e243a2681c1471e2534063a284b708e533fe32686550e591b5636a8f0299fb17845c484af08f133ee0aa81571b8533e60a381491c2527561b6837f0706275267bc801272e098248ac5ad0b460364068891499e740647fa90371de233cc7394cf5862e0c647fb4cf3817e04440024cf186320c5c8174cef9dda3b6c1898ee2922b2454969498f931e3d6a676cdd502b23dca483c9071ef5327e64f8f7680cf034c0334ceba8a60622674c4b91941339e6fa8e270c02388a672cea31d86180475f4ce3a1124074300908c99bf093cae24cdb8cae1b0417791c699b316b4277433f9bea0cfc7514c5598aa3eaa66bd61d073d335675e8e1f028e3c92669d3db0311334617a92a0999f14f45d44ccd9e9a37240ac8f56999747449f64caf822232ba11bc5a9046d332621f8092998f0b4ca054cc582a205646df48eda1ce23b41854cc386da0e1c1c18a04998316942d88474997f0f047a64cbd8b4a16c423e49339122447a48ac4af27551a7634e891514a504e6a258139126532e61138026912322441824cb78c8e13ba65ac3c1200914862d98520996714f41d0469b8caa1a6a658c1491e01096688f83050caa0962657c3170009010601e804099570b541854bd3a9e22f4a4bec251249924ae47f897c924f249c495963f1cf932a603a93c2994b168c2d785ab11fe0982651c3f91a2d328602582f71751327e6ec814d1e01325e6ea81551f39324e68e8d1102a233ea648c12d19b6) (ReplayFast.packedGroup 6 0x19ac32e897509de46ac8cc84350b5a110479d84c90aa60fb437f81db229a33441ca88b12bb235445568aa115822ae455d94c1152506ae9cf816902de06aa4a3c97112c223ac4c28947038a227a0d5d43f249e01bc036805b052613bc33591ab1112169c2da84430882132466b93e704c206ac0d994ef004e48a40784f719aa257625e9c5a70b5a2f4a763cec91d8e0f047664e9392da3a4a69bc1e503de3f72180c227012506f669b8301037908c61188ffc9ed330ec4a0825c8463381c8108b2d1d5a08c47e34f5380e601ac2544cbd80ae0f7465e4ebf9d7e41740a48f269e8f080469b4f438c9a19443624981a4823f1c4c08e069e83064c9a04f3b8b4e16b43184cc984463322215d29d07b253320fdc42b03f539ee06180bf1b59045e08981171cf53cde37e86db0dfd3cb68b983090df9000e20780029e5716f497c46b38d661a9c32b4f25981e559272ec5a90b5e18c26e3c0291b8e057a65fce5d1eda32fc7ae4f2189ce532c2db4f138c561bfa785c62309453c1e18a85da9dff4b3c0134ee398622dec55f81c518d93b8642387db1092487cb7c4edb91d2327a76cd6c30dd93b1650688c5146d3b0e2e196489d7b2f1c6048abf0fde319275ccb97181647ec5a74ea18d023132748c06d037108ee11d8c0a9d17055c746433d81b60cf2725c1131c95000e20e8f9680034ef4000870b0e52000c9af446d81aa11b4ab64e4b82323b226edce911eaa392c7b28ed1195e3d0a19ec33d04a611b2472cea111ca1414725826d1e85371e6e38e8b1bb53ad68d596929d5303e444a4ca5994a3eaa753c5dd10493a867ab8f530a0a3d52355c6ab0d3e195a74ec0d527253a6e46b86ec9d2f0a146d34e959f063e142828f809d233d5405f8e4a9d1714ec6e94e8982223b4272bc8d70de1394e900944c9c13074c1474aa38dda470c2f985f5154536ae0fc8d14991316a414744f3a8224674318404d8a4e0132040c6870d122d9a026c4f31cae020402648b9ad762dda040ce53212e509cb9b86710982169c2e884ef01025a4c0bf817d1912128c1b68ced117237441d48f6c917338247038dab090622e272bc4f31cae0132346c6cf0d193226a138c889caf509c72b8c89a12e539433885a70ba2128c26284ef23522304074817f19121a8c93d8e8785e6466272bc36d212e509c2e884a31c6f38dc7bb46e98dd20e04380404d89e6395c02686ff25fa2f1c1b68f7a9cfb0a1463a4e5789e6395a739c4f517f9395e02686ff1ef65e044138d7d094646ac0bf92091f1135f672b8faa809b13cc02642f98b8618da026c2f9009a35f45d98bc9178e2e9c1c3915f108a1c3498c8659172e49d45df4d7d85f20db47bb4d758cd61302289c1ab00c50be602682f90a2627f45e48bc709f215fc5cb8a81193246ac71983e50ecd144e17c8d7d009a35d42898c4d0476302c8d58c9902fe04ec09f8179253a0f940138e3315820e9c8238ee5099a410a719c21f2e791d2673085cb0e9217cc27c8be88a270ea485381311c6613bc33584c1235610d494e86db1cc2172c10787490a2617cc6154e6189f228326bacc4b18f630c451d83a92cea211485b87f516f5207627c8c0085f335f402682f917662f245e38ba722be2114386857b8dde2efc27c9275172d0be66be804d0d9e15ec17c8c4d0476302cb3691ab24ea2b04098817f02f2319c1d395ff1aea411c77286610f32132c267921b10390be62bd8d7d0752429c0988e330baa46ac27785b508861104a62866b05f2398426094ef28d1398617c96828af735f40268c4b18f630c41d485f32cea212442287cb216e39847ba8f6d030a3b2c2668f71253a3dbc8d584ef181210d42bd4e61826205fc0be95ff23d62afa6bed655009b13cc02641ad866e35f2026c1ad009a330c7bb4e49866e0cd424f4a05ac1a0c1a453d3db294106b627981ac8fb35b5c349449f8942127c03b41ad809a06b43ec8f7a835b013437e87d9114e46ac2778cb1035a38da474cef9029e37323c8c0732e5506b622084430cd613048ce842700c61294036806b0f2206b43ca48a79c6e18ac0bf8f6d1e9a0f047ae86af0d46195c48483088fb30db41c184f71409013602684f382821bca026c04d1eee01347d586fd009a17543ec85b50b5a10f422194c509e60accaba85670fa21fceab2857321cd1f66026958509e75e0427983bb1f0913ce1d483af070e2a2a26fc1ed114d0be6184866b05f213020ebc219004d01360eb8e330d2a3dec184866b09824a7402682f98baa13bc2d684431c921fcc73082f8809b3dec0bc817d027e01047ba8ecb1ee21414089840f099a3dcc02684df0c561894a9487d91e9a105c7bc81f1234d0be62779565271a1a7c355857905f2195a0ebc8e92f02075c72b85d509e613bc2da85ad088653143e88c7889e713b40bf95851f1229ec1d483af09e62a2a0ebc8e90dfa19ac26083090baa075c27785b50b5a110c22094c529de1fcc72486311cc30acc04694a09c9331a40738e488fe718aca948c1283af19ac260929d06121754276817f1cc256140eb85b72b8e18543f941d78db616bc10c8e730ece189c15c82bb07c6075c8928c890a0a0db47c98fa5123139ceab286b91cb939860bf84ed0c56187c9bd825d06121fce3f98e5d9cba0efc1de8f4a9cbb3d7c1e18f4e91d346acbc088e92cda05fc7c483a9075e)) (q (ReplayFast.packedGroup 6 0x324274817118f60dec619817d02fe04c48f58ac1042257fc1d385f70f36477c41f837328021bbc633437398f608ec605845d09850d2e064877b06950d36b40968b2c510d2e0a096550282032433584e109c605f40bf84d506962f1c5d98913174e1a1c2f9834d13fa172c2bf915f0c6e2a04423863d0cc217ec15a828b23d21f542688bbf2a0e23348b8821f07de3cdc0ec434d82822ecc3438913027e04ec27480c902fa05fc8f58a812d02211438686ef177e15e429784b716fd0d2e27680c90262429c1d48c4b12fe30c4b3a8743108a42dc1a692c32d4e2afa157d6772cfe5434b2a428387d615f20ccc70d0bc9032609881410192311c63a8da317861a1cb61915306da211485b95fb16ed0326064814109d213840be817f006a06644898bb317922e9c3a1915f10921f7c14182971cde33648cd8ea7172d0a0e5d98ba722be21248ee828315020a841d78f4e850719ac466828b227650940df86b70d421a2c6508ce31231066606484e909c205fc01a81991cde3364753828300220a146768c97096e511c67483732e7e1a443528dd106023882141c08106da04c476c8845109a42dc38883a92bf645dc63194472e7e27aa0ccc4e901920db409f813b02fa05fc0988035050606644b083a90e86435cba78aad108a233485b913b06961a8495242838506004433588cd051644eca1286bb0d42466467489751a7a128c142943085072b04b2d82a11e9d0666343817d02fe04c476c90d7108a42dc0cc88cd051644ec02386a10e86466416483a906950666afd8a708193050409880c918ea368c5e191d318e503260a084e109c605f40bf803501920a5c0cc8bb317922f1c5d396c30d0e246cb2a85bd109218dc3ef866123360a0c5df93ff172d066637f8131033231ec4bf96552782435c1578abe83331bfc098837b2782066473786ff10fe261461982af0bd20dec2de86cf19b6596c10895ff1b0a39b483691df09021682064c6ff028213a40bf803501922ecc5e48bc72d861a1cb2a8fab017216f427c86bd0c6e2e5c3309131177d032637f81410cd605fc09880350192312c63d897f2d861a1c1d488072caa02e43a1904d164e1aa435e8980819313a40be817f026200d41bd80c90333429c62640c98cd61bfc1bd80c919b60a2c023874301721aa40fc91990332242465240c9828204c467287430172320c35486bd13020322672d0d71309338e4ba92a299b72b0455096b7139933666f080d3284e4e4a668c279077532e61ce839f05aa06a41854cb78d421a94bb84caf8a2219848b68ac098271a94b714b698c6a32141308e912e6529262d586b093031b0419a8cda91231ac42c1939a90d310f4a6646b58cd6138c2f8869110d23df2305cec30cb24a4c58f4351a2aa50f43438b6685e30d4463d42d9844a0b640cd4035a75e05d401a81690d7a1aeca1f9557249e01b49cf86b50d52182c1788389912219541c448918a7a471a178c6bd0d7618d417880111b0e1fc46bb42f18d7a1aec44486b50d520bc2305c6bb111246ac35e943f2aae18d492780cb00b601b4037939f0d6a1aa409588cd0516182c00784af233243449e9819929f2014444842f1a332471c66d88b105e2413412e967e912359fc448403582ea00d2497cc4718ea2ddc55d8c2d038a2b12495ce2b14923cea45ad77d1645224682e816b1d89223670d9013018604e23fec0bf195d1ab62d385ad0c591a6e33c911f06b3194c3604035aaae00d20dec9811ff906ae78a8ead028e381a09cd0131dda39b48178caf1fe100d692782930176016c036939f287e06ac0b4817302de04ac325803514921a940de8e2b06b215cc277919904ae12bc1ed81390d36076c45886ad2cc659fc16b82328d5b3f9c7fe90211dca32bc731469b919a46820dec6a50c9646ac927805b273e50fc0959417046206f4b0a892e846312cc65b94fc837b3afcb4c88c1067e35c41bd83c1205100d632591ab0cd600d435086ff1cba3cec79291bd23d2024c2779373096612bc34d872d0a5e06f444888b1046100d632591ab24c618d4329869106be095c35684b3096e13bc30585a7086a304c9b980348d5b0d7c75f911f1182598c45a8d708c9713fc44643018ffa31ba16ecbd309dd06aeaab943f02e60b740d5816902de493c9cf806d052612cc25884ff0516011c180872d03330a2c0cc864b226a4522325c19900a20e7a180c6530d22568c476839c85bb06aca1f816902e605bc095864b05ba493c52493cd0dc25354350805b01a21bfc3568cff095e3974297892b2d42335a16ec64b035650fc0b4817302de139c927939f00b60a4c25784b109fe13f465c92630e5a24bc2b9825707b60b741b0830116d10b761cf839d28f20b5c16e492f9ae20cfc23b8ad3125e31d265cc6530d22095c1ed8cb912b322c46b84921ad865032405cce51016339a325c4b3035706aca1f817302d2182e66c8d48835705a48e081ab0c16493c14986a119d1182e9cf81ab096e11cca1f836702d204ac26a91c119d2194c27785a7086a16d47158365006a013c4cf926d08a2302c602934f180100d632586e30cf611cc01a86a512b208ec45896c322a6212475e881d0cc2182c27c8c048aa724846408cd6806b1a9431a84730d4a338c63a8abb180a2ddc1db803483574e7ca1f816902e604ac0d5924f149201bc03682930d42) (q (ReplayFast.packedGroup 6 0x138c8d584ef0462169c2d68cb6855f0abc03380c91d690abe07f8067007e00444c280c9006a0abc20184e109c6364413284ef182608c2157c4e101fe138c01f89851b22019c06480350baa13848d5826509de51ec713421b8d4234d207fc0c9235603240338035007e31d411d82851a7e3e72033c03f18f6032401a84f1095e12cc07f8a3d071e019c493821b0a5e319c32c883b073e46ac257852f18ce144463d8a3d0b961b2c6058c33074210dc16990f3118e2b0210dc0c9096600d4033803f23560b92033c03f18f603fc51e838f095e13c427180c9006a019c2978c670a22196441d821b179246aca718c7b147a172c3658c0b014a006c619810b086e062487983b91581086e63386591066129c6c1406781fe025401f8c7b147a0e3c064806681ff12cc25784f109c2138c01f8c7b130a032401a80ff2a1a086c5be8b292cee198c15780950a1e14bc2ea8d9118ce098432c819d2f1620e2287c0950dfe4922157c03f002203fc5be80c92a1a2ca419182cb189a59dc25784f118f60abc29785d518ce170c32c883b10721f0c8ee87812356139c6198c0b221e10dc22d85f928e620bc63742af81fe5434064967700cf46ac03340ff896612bc01f8c7b0022032401a8bc9055e46ac60584e718660b9429780fe85cb31d469f828517810abe01f8c7b17920dec2578011019202548d58c0b00ce139c2978c3301ff56146578c6680cf00fc63d8c750b7a13c46058c33050a10dc22c87c31076120201fc0ff007e032415c403f80ce00fc15780c9006a0b9475a8d3485cb19ac3508eb5080647046674067807e0abc07f80c900ce46ac257852f096613c433584e109c600d428789271f5e0d9c04083a105a614f44638f7d0d621aa4b32830b1062161c9a083610746454c422870d05ca3b0c36c4587924e18d46428e2d19ae061408a8d528a1f00d4ab695c5014a18d400e86bd07d234ac169830a80cf12cc01f82af01fe032401a86a10a1e46ac033450f924e3ebc65940678d421adc35d84af0a5e12cc278956d014e57140368e5d2c3a02041d183b90de22114426870d0e22019c4b1853c80cf59fc3058abf21b228ea01fc03f0cd61384157950d01fe175406491ab00ce470427785ad2ee21a942bc86b1175228aa033c0c9235600fc33584e109c60abc10d950d01fe00d425984af0a5e143c9e8961506c6249c35a89470ca651ec03397550c6a160c0dc450f81fe12bc29782af2a1a12cc27380c9235600fc33584e109c6086c04096770baa00d428786851f5e443c8ca85e3128e364c130889109e2175431a8b6909220d841d19153109221143e5870d0c16312c6188c6d0b0e3022342ccdf28f6540c31986350b561a94342403f855e0324040950d2cee03fc2ea80352356099427884e7095e14bc01f9615267e5844b5f910f108a17e4386860b05cb3b8c625403f84ca12bc25991ab0d421adc35d866b09c2138c10d85d5045617fc44f89e11f5e443c8cc861f232a27fc9ed86150bf226bc5e08a432bb6045492c825722960b9401f83af0ec1227e66f947b2a0655942d5868593fe334a238c5fb0566492a1a0c6870d0a3112157c0ff01920abc15cc6f711110abe07f80c9006a0abc15c93731d6a0e7c76d42b989de11048e091ab09c2099469a82b906822f4a132c4ef0b5a16d42d391c1235619ac27084e30d6e1a84238823119d253f44a0945704c911c62018cb108e21322157c0c92356138407f803509e212bc259852f055e4dcc1cf8f7b124e1aec35b950328f6029cae280a51cba01b400f801d1266541436d889f114f17ec99c489facca22bc4b79191108a3b0c97f42af896612bc27380c92356138427180ff006a175415782b9113e515ca3d8d91287618d412b848707b60d0244fcfaf2b0a0eec4ac43418576016ca3d809b249618d43aa8a488573598c1ce8f7a855f03248d580ff095e14bc25984e70cd6138427180350d6e1a844539733055e0ae41598d9112d625fc44f89130b860d02157d5650bf60aba453c5d505760abc2fd95850c6203547d742af914e0eec15748a7aa0651ecab285ab114d22d645c8a3690ff100c37089268fab2fd4b148aac8d332d9c150889c89a7194c9ed4353872a4cfa157c8b12bb503fe33584e1019200d48d580ff1112192c27f86b70d4247042778ce90b5a100c2648a0f1d6903fe0648d3f2356138427186ff01fe0abcb6183a32322211438688490fbe1bfc69f91ab006a3dec26983b906a60dcc7be892f0d321b3e6188bd518111a668d5857d090254342788eb518f1134e1cf839d09a65a647d044d389021bbc278881d0daa12dc96340ff89a61a6407f8367267e59fa34cd69920da0eb45bd40ff806a135407f8c47183e2fd424a8fa089a700d426a869909a6595407f44d3978e5a642694699988e307c5fa8bb3092a134e1d4906c81ff3cacb6186871db218dc42388450c7a1f5438684d3090203fcaf98c788b43179c990457d8afa22d4602457d948e1794268c4f915f5130e42488450f8642dcb91814d02a20dec6398c3118125a642df90aa89033cac36c437386e62aea22ec3a9189246421b9cabf0697336c55640c9869600444c280c902fa00d4274814102e230cc5e48c7b06f60dcc51e839f08ba326425b83e5253a34145ec87672b7238ccb42869888bb08ec6e895a11c1d0dce1a581411792) (ReplayFast.packedGroup 6 0x370c06f804f0462179c1168bc70cb616f41a596630cf24ff4422870d2d8e13c427c8ee101fd0d2e06f804f281a2f1a116c0df009e365c2f380df009e16f41bd940c81bf00d406f8c4d179231ec63a837b045a31bc1a58c7b24ea30cc11d8c0b07ee17943e38274869731bc626830118ce1bbc41d91dd105e30ca116c0df179231ec1bd8c750b7a00444c280350d2208b433c850f18ce1bbc41d88330fbe129c5be925106962b042fe959d233230cc16b829b181646ac27e813f1dfd08b634880df179231ec1bd8c750b7a2ca4523883b0fbe0d2c5be822d158256745948c7b0b7a2f245be822d158217f41bd8a4710761a444c2866b004630cc3b3829b2356302a1a5c5e91865037e01a80df17862ecc48d88450e1a59545e3857b0bc9037e1a5803501be31cc562837b2386211438686ef18c249d460284f90901037e1a583410bce1bb442290b70a5a312c63680df16f65af451d8c310e9e13ee2ae855f2e1d037e1a5852d18da312c1a085e70dda21248ee858718ca19a4305855d16f60ecc06f90fd18624a7427d460b8e9e30c22c3d74d186114b61a085e70dda211438680350b7a0dec31b85e509f2112c24e803524ea130a27dc3f70dfe41a2261cbf518062fa45a7874f076615744c88748893b2114386837b0dde42dc5b9881d076621ca225c57d24ea03221a5c03505e22f0c5d98913178e246c422870d255a2bac2878bbf0dde4aec1b384f109f20134aa38b9685e300d41788c7316ee0decb3886630cc22c8c2878c6085e3020434880350bce1bb44248845216e112c287834b16f631941d982cf2d7a16ec51d8c31093a0bc455f81312356130a24ec5fd2e0a12721a5c0810bce1bb4422870d06f617941a584f909f5143e33c86910ae21bfc35f44fb86f6211438686ef16e6300447b970510dd112e04085e70dda211438690b710921a44b31844b16f62b841d980df2ae23694258d7050bfa30c424ec29b1811112e95686ef0afa449c58f434b8b7a0c941a5419396ce1d3c5ae40c98cc6198458f4087abf62dd2033c5d119be02841278503289e021c3158e5310ea11d201fc5f90d2500d60c9803f006a019c32586fd1ef6050cb2a4067832600fc8d58293195200d40338cdf019212741ca83930a5a0af4093807901f903260c9803f2356019c66f80c905260c746548035093a222427f852d0c2a4704674844b05660eec258444b8ca613bc2da8399057a0c0c07c88950896066a258c5d105660e5c0468d40893b1bf492484b31a69019e0c9803f23560a4cb9980c9063a32a401a849d0a5a143c37e80671b32492425884af1116029c12a84fb1579143e01a803f0526064c06491ab2e6612742968ca90a1d14b644484ff189e21fa287c6fd073e0e7492486d5249619e412a84af09f71c1c6d8449d824e12cc49584ee846319f475041938282064c06487710461064e0a081928897074c3494265970a112c8bb41938326099401f8293063a32a427f8743027604fc27d817f093913ee25b9447024e0c0c17b8ce9050e1db415e890b2bca1a4a24ec193007e099427f8cd9009e00d424e419382fe064a227c5fb2479112e1e08dbe8327032413285d1007e0a4c18e8ca909fe44ec227953f0732112c2878869104a4a7424f812d0325112e2278399007e0a4ca9f813f0276099427f80c90ba20c7465480352e6613ec25b812726ca0c0c17b84e5133e1db44958d9b1cba242c2f785fb033622c40df846f089628f46e88ac1053237ba225d43108962fd45f48649180513ee027849da2ee51ac6f3444f807e099406485d1227604ec18e874309fe19c436885ff052600d41cb8c91288e236c264852d088a113c234817d2cda2634458846f286213ec3ee87b90aee1272296c5d127265ccc8bb88b10bf6085cac292c904c214b49f34265828208c6064803f006a099437e965527821bf42ea8231194a1d1425b9447024e161c4cf86ad08e908c62ea86fd19520e7433c8587046243046f0850f099211a46d886328b0f1bf40988293272631543a284b708a24b1c6058b971812190c6004193997a174c09d813f087a36bc34e82d503260c2a287c745096e049c495847489d7049c6cd84e4889f197422783e58856175409d813f087a38f434e4265806a09941f2937327810f9627e803f063a1d0c27580c92b0a04c402783e518f62f246058ac10b925d1a1f2c03f063a1d0c27580c92b0a099401a88af05cb0eec7c44265807e1bf2064c0c9007e0a4c01a826505ca0f943e28701289e029c69a43e589fe0322172c14104cb099401f80c90e022222157c12714710996064803f052632a401a84ff1cea1c0489d944f02fe05f42ef82af058e404c4669646828759dcae6967e819300d401f804f063a0a4c37c8143019108c66808c54828705048d58e7500ce13c47d096991cfa196c795867d0da620cc84d8ed880cf050c03340c9807e1be40278293006a39d4b2a8265019200fc149831d006a04fc2768231055e54e425b842907ca32942728767025a32e2157d39318aa12dc2288c0b07522e5a132c4fd1f425a6479589211cf908c60bf8f8881ff377c94d8eb8819334d469082dc80cf0b7469a403f807e019c064803501fe13fc0b88c7523563ad469f82851ba2375207fc067019200d42ef84ff04ca234a033c03f00222614064803500ce03fc157840309c2)))) (q (q (ReplayFast.packedGroup 6 0x287496a83f7026209d48d58a0c81bf35d41ee805706121a444c991990c8e0bdca9b804c810f591c1e540238026008c134946b010219c401a84ff2d8635d4184915307ba4a740798849108e211402b87cb0f1242dc064808712ee25cc6238b23158a30b45bb897b10f60fdc324874f113a4c5c2cf848f0912070408080bf08361d82043c08122a62134388826901be06740409153108a42dc42387890f0221248ee884b010e15043a7853f1012064c5858943038607041f883f50f3e4b5444e9317042a04cc15581010e09021e0af8b2116ea021c61582cd10f622741918b31026a04cc2cf821305520bac0e4863d07e60f5206fc08122a62134388803501be06765b390d51629037e8a988490f9609a406f855f033a2c2c58f83f724ea09d457d419d8aba454c42290b709fe201c43d81310416192c8d584ef073216b40ce914d21ce092414681872dcd06762af88d117d6225c61440dfa2a621343888c63108e1e243c08b2116ea0b341918b31262e227417381010ac9032634885fd233244ac461855a804751ac04085a122a6211442690b70e22008c53890d514bd008e928881315b5004eb2a801317922f1c06f8035167e008ca3580c92312013a064c0c9177e1e34031852f280227f40ce83dd172e172c27c86d90f2e20ea064cbc90eea0d2c48c402380262cfc5e48bb30d0e2f1c06f8aeb28d60e74191802306761fea011c66300462efc0319401033a2e5c9bb87852ef9008e3778775107224643c495d10be1004e0098c7b1896037c01a8d9716f6013c1d980c900460d2c6369175109221143e591dd216e5af451d82b318f617b42fd81a31895008e2fd8d97009e19ac5bd82cf18f60ecc6258687006a598c011840b0b3a31b48f091450bda5aec51d82b3034730c44808649015206fcb7340c996f60b3c63d8687157e59549bf401383460e8c0648011189a26141bd80df006a2df416780130bf6379c02781d1107620cc41f91dd094e1c441a487f5041628f4b9e85d505665614619844308824c04594834b0f1a31bc279868b26e206fc9f9802680272df41bd8ac10026494402791df107e07420d1c0c9034608b207fc4fd235638cc96787668027196c5be82cf06f62b040098eb901fe49d463341a381922df41bd80df03a220ec41984a724a22b042fd81a30b9e018c2979401033a0f7411d8c0b0f2e28f4159878d073a56aa0d1cb7d03a220cc2539251158220ec8ee8c4d059e004401a8c670cc20b241a58c6f074a582c0d18a3d2cda08ea164cb7d18ce19841ce960b2b0e28f2011c6db0ae61a4436280230ac60ffa0e8c6ef18ce500411d93191815068e0d18a3d2dd630cc0df868a81ff08441bd85110b86164409891ab186645b460540c985920d040e883a306f6037c064804f23f6196c5ba890f0bda362475c40c986820e8c1bd80c905e20dec1d183410c7e55c4b4f88330db213e407f83e681930e8c1bd80c8859307441d1837b01be00d404082c9009e47ec32d890f1d72172495385f316b90b2604083a306f619ac2f885730d2206fc362832106360d2c1a841d183a219e4040837b059251ac223804f0d261bf432d8d8723b655ca223d46b0592074406f808106f60bc431f957107ce1e3403185790a5e50041cf90e7225e412c7f390430e9214ec36c8b7507fa20ca1f3c66116e6317c8ba849d10c10bc6b388b750bda1dd4b2f8b730f1a27aa164c1d10cf20204178837b01be00d428c946b0696013c37e865b209a55cc1cf82c92dd651a42a48656869719e436d85730d220d2c362431b859e5c7c18d434b8d22146433c919905e64a7426341d181be0744040837b28d60d2c064c0c92ce2594cab941d185e2037c01a81d1009e47ec1a8cb6707162b6a0e8c5190bf617c42b986910cd60744362833928d60e740358129024a232c84c8abd2802561a1a5c04f0cb60decab9834b059a17242e18afb25362c7a064c66301922c84a0085ed09a21e2a1a5d573254e0b342f68b2085e30dec06f808111620bc41a5804f23f629c419288fb0b92170c4f58eb92182377a1a5c37b06960d445388ab92ce217b433096bb156e1e344e5435186f60c949bf85c90b860b3c5a7940116e50d2e2f8939700c60d2c192937f0b864da21a5ca710a9e2ada178c2f1059a0b3c56d42f1a6fe55cc3318a5e81bf00d406f82f1189a0d2c1d18bc918f631d45be9391165231bc1bd890f0476179441d883f23ba1c446318c33147a20bc2ae899106010d2e63d8c7517920dec00883a30dfe379c5be804f0d224e4459486790a1e1b0c35f855d088e0f7474384c685e3037c1d182f117862ecc4898bc70bce16f43439153109221143ef870d255a2bac1a585e525760d9c9b98bbf27ea4b1c0d98219043a0f9c3ca8d26869713e44878b9685e3595406f82f118e60d2c63683a318961a1c8aa884d0e22211485b8b7b18c6473c51d859f1862179c3a788f109f62274593434b85e20d2c6cb804e8697037c1d182f118e6312c3439155109a1c4442290b710921a441a58b7b18c6473c51d859509610d2e55f925116f50bc61bd82f1188e1a1c06f83a32d86454c48788451e5630143868b4085e30dec06f83a30bce16f404092a70cb6013c17883a306f616f41a888450bce0204953870d0bca13e401a849d089603fe48784c281bf03fc06f822d9bce013a07fc0df009e) (ReplayFast.packedGroup 6 0x2432078c37b0b7a45541928087908a1c344e6408198864dfc554404f81f203c201ac6530d85004e01a93e5002500d60408013006a021c0808133147a37441c1814326160e4c66395990dee3834560804f053237b4aef86271c221a5c91f8df68287004c08081411112192c01a80130102313404381010266374459481410dee1b8436e804f065e130475a929d1e5a0cec6fd8c691b7613346ff41338026040404385d1072a5092080c0810026040463d8a3d071e302c2e486cb04760504619843702660b4c4638ac1041a58a42fb876b0ede200c41d91cc826728f463d8b2907425df4b0a883b15821dbcb144101810e0204605801318f605040ce95cd15822df459483ab26565df2043c081002600d463a8141010e04cc51e8dd107060a9c0a181011111050e1698393118e331c15f8dec82032df43808c75147a0a9c6e88141130a2ca4191810109e21bccaca8e7d094637c46fe83090406141a080cc75147a302c61980ff940250248ae4087828231d46058c7b0476050c6198e7d094610dc37f8087147a45743e1883b0bc9021e63d814118ea16fcae68b2916fa4c647938323059620ec2ac87c3028e1162040c013028246ac043801301020b4c0a088c72b9a03fc1c9864a81ff59fcb5f8849108a1dbc38680ff03464d0c2bf84f9152503fe51d8a0d1cc24c62043c01327ca021c08085d10026050407f81358eae01e41dc8193232903fe0098087020203fc01a81c106ce04d42788171009e08c4b5f8849108e1dbc3c08171009e520433884c501e607240af8a5f038629c20e4c9dd13d6070e32f95ce838305043254135806a04d451487d5155a307c1d78d810ed504d634396bf10921f0c3b7813482bf58a4b358afa826b04d44e58a931542173404b843708b60f7433892aa826b599409a962905322bec44e8b4e826b27746bc89ea81ff004c0a080ff0203004c09a8141010246ac1d081412c2a59dcb5f8849108a21343b7870d0e2204040d1815f2685068e6049629157d04d600981412356004c043819d010259dc09a96bf109a1c440af8b271af22dea0afc4f915f62d3c1d69300826b067409a819d0102057a0cec1410eae01e41dc958503270d84044415facca5afc4248847108a1f2c3c4870d02be2c9c5bd8c0918622afc44e8b31038a10dc14b81bf04da31b424585f10bf2124437e924a82bf4c649718afa826b312c58a8bf5155a198c1c68b66820328ec4ee8e6125c5021e0098087020204d46238687072656642d086ed10921dbc1c99599157619e40a094292b9a3014b148a36826b004c0438101072656642d082d30cf20504a1495cd06be5aacb23808107464554424884d0fbe1c443049095118a2832080c1350026021c58a8c47020205042f383952c2a1a6455641358d0e021c0098135164604cc51b814109fe46ac27796c31db2469460285ad1092211c3b7878916ee58a4598889d157606fc14b8d60826b004c3438087026604d2044c4430882022209ac5e7028213fc8d584ef0886110437688490ede1f7c09a807907720d84044c089004d04d6b5585e72c8e1824b4a8ec511925644b148b4e8267050407fc3950c95021e00980ff010e0b4c0a088c723561bfc15f964709460dcc80c96990afe3b12080ca292b222d9a043c0ff2cc2004c0a091ab01020e84043961506e503fe00980350282050c8d595cd0dfe0204251808706e6568cb0a83b90ca6037c027833b290240bc81b83ad16ee2d3c24a8b5c81bf19ac36186bf040e141ca30923902520624a819248810f0ebc9998849108a1f7c386857d0d9e31ca011c5bf0535004e0118bc917661a1c48980130ce200d427f84c1174e13141ee80f300ae021ca13944f235649d448792cf06ce53cc5df876722be211c3c0810102e203fc0278a8101be2bacb9f95c12cd104065e4915f10921f7c8ee85f317861c042dd974d12321a44ace86c51502157484240878046004c5e48671006a13fc26084c501e64a745d38bb3172e021c2e88171284a013c1b38c07108e1e0406f8aeb2e7e0bf44fe9693012e514cae08dbb1bfe13346fd40df8cbe0cbc45e82ea810f2e5c5e48ba70be62f0c46085bf112e457c48c88490fbe2144b1b970713fa2a042ae85df0bfa583cba04023810e008c1164087810e004c011804f23f619c401a84ff09820db41ee805701be46ac09890d711d603fc53840df8026037c1b6973f0046013c8fd8b6728d62d744f58eb90b2e575c8af40df8026008c027808723f61744118803509fe44ec796836d01e651ac56d9481059a197cb4f877c810f008c02780130ce200d427f84c107ba0a8c380913b0bbe2df4b61804f0ce2370c5b38b5d13d6457c424921f0f861f7c9f88ddf0bae4a6c75c8097086e14a2011c36d00261dec009802318ea2df404384ff2e7e30cc51e85e90b82083c15387f50f361dbc3ef95e104721824605809509223a9a043c01300462df41678c75006a2ca4191877715822df45948323059e31d40088c4d0ce213fc6198d7506124a7407980c918de021c3cd879923ba1e04ba6882f05ce19dc63340879866313463783f716fa0c8c1d2868f0ce24c94a02887b026228f42cf864b2356177c69f8e7d062240d418094d10a0d008e0098035004651ac04084ff2e7e5b0c8a98849108a21343e590b70e22021c06f88b518c628a46318a3513d6)) (q (ReplayFast.packedGroup 6 0x222469f84bd09ea369c61f8701149e0e54223445b8192025c22d8381160e13d42df8499093a0ee453385eb05420d2224ec097160e13d40a0835309ba2c4a22dc0c9012e0e0418d837f0022050433884ff111234fc25e8eb5050a3e743808cd5072a048c24e86a129f90c6e1bf814109e213d43e28a19050a2fcc15385c10bd218245ac881906460c6a1c0d3e50191025e1c0809727ca2c0427a81c189a22c3204bc37f1af24f9422d81410946070427f84bd1d6a2d4c5af89ef0926025a22dc4f516a50e062f3891b1092212c3ef870f07024f9422d8a450a15116e0a084f109ea1f144eb8a4523910e0648d884b0e1e0dfc6bc85c70896120428593e5119213fc1c0444ba7ca13c427a8a6b0703050403c83b906c2238c44a40c981920e042258bbd163a31645478ab517fe12642df84f50946309c2f484ff1f3a54dc2d68f9d06920a5c276817302ea3522225c3810192112c58b8ae915f2179c1d484f509324d12225c0c906fe112c1c080c908b60ea427c8495184217cc9a244f98752179c24a934489872164aaf445b86fe0e0406484f51af22d321c0c0c907022ef458e85dd0a021ba41b391ab0262143c5b843818bba1404374836701920e0458b8ae90bce46ac0988ad9059e11721c0c5dd0a021ba41b380c90702112e6bc8b3c8703177428086e906ce0e048d581310a1e2daa1c0c5e7059a0d3eb7e845c819303241a1c4ff12f25392184c4f5032b2a1496692b0832713d424040c983260d0c38080c915ea0db40ca84f9160d065657a843d0a022ccc333890f23562c4ca9b813b15c6125c46d83a51f024e8c7a993b91cde0ce488482648193233c2ef834f0192509425184d106ce06545228b0c81931a1c33384f109ea0e0458088bb116e2b941b385e7103e246c1d48af7148a2964424884d2a821c4426a84d709b60f2c6ba830905560aa494e80c90e162bfc392844a869f199ca148367069e116c1d683a909f5116e28086870de22114425874d0e1e142c2488ea7012a5bf40ae434f8cce50a41b3845b15de0d3c1d684fa88b7199ca1483670d0e0ea43788845216e0d3c8d58add026257ea1a7c66728520d9c34386f1109a1c441e586870de221143a6866728520d9c280834f08b655021a7c43d0a0a180448795371f061adc7c343499496142a0c9c37f0686233c2ef87010692140421e84c3069e2f7c49691ab176254dc09d813f092e2d241918193224e5c145e88a8d0b760eac5ed41939232064c1fb869d1f223d849d18f5327a651121a7c70106860d24261837f0a02177c8d581310a1e2e348d581310a1e10f4a9b82cd151e0d3a287c3a50646579a1a7d1ab087a143c5b285e914f25c140c98b8707ee0d3c7c884d51ea64424796450f892e2d921a7c50d0fce1f8c3e590b70912167cba8834e89870dfc6bc84c309f72d0c343891b108a1d3422d9541092e2cea261c68707521bc442290b72dfa4c921a4c37f06860d242618ba309f313d427c44c386920dfc1a184c309f31c042518e97032b13fc4678667072a12747ce86a1287e4e7c5d4924f2a6e466456f8cd500b611040ca876689870dfc27a8c19050a2fcc2f48b590d1e0e9419183c90f521e9c3d287ab0f961e2485b870f262e473c28684cd0b3e12221a4c37f0686233c3808d790692130c33384ff094623041ca849d1f3a1a849cf8ba902d23352261c4f516710d261bf8d790d0e08ac16683a900b255c4b4f86f10f461f8442283cb079242dc0f7832d06924c942cd859f09f2142c28484d7018e1a1c2618493090225444aa876089f30ea434386f1108a42dc99282cd06fe0d242cf859b2d3e1e8c1e4832d079655c402c8d7909ea130e5a986f11092238446e875f1695120644c891a8687130c1cc87010cce50a4251848109ba2b9c5868b1313b20d0c57b4481873250a427a8ae506da120226ec4d11666278c07f8b0689a3457c425870f0a16437c5228b0089870dfc1cc87010cce50a4251848189fe192c2409693288e12c60b48bd8876b0b341da449da0ae421a24ac48f17ce1264610448f892e4cb2240c4ff0c9605a471b40658dee17e4032445ba35604c427f817109aa0c2407991091ea63a9c04a815a872b13542608309253a31a483f84cd1ddd025e04b8394889747743e583f70d161224246843929d1111e24987c123750ed61da95452e4510fe3448b3c881715c494f8555253a287c3da43f59c7230da1f9c4932e050fc627b81a2862308841dc819d2c39095e12b831087cf19f432d860487ab050c5ca43959c461b8470f41c383862a2a1c6c80516d50dce14b846f064a0f0477d814f1b9d0d7e05293a5014d0d4694e8475087e0f6403790e886973bd47ab814f1b910c967b383251ded0d06afe8f66864b053c6e54007800e284a18fc29914590c6e38883ce84731a1c11c4311a3ce101a180c38717350bc60b48f8885d753cc05c42e7875e46ba165c55d0bfa583a164c5fd05210a6e1d68b3a84eb0d0c50d423ba81e182404a843524a508e633e868916d908c68248e07029e3c52116c21f1c110856904920c841719e410542139c3641c40aa8eba841b47fc712420b835a1b0a103c2cf25aa1e1c18f41d3875e13720e8c857217507263458918838729dc8fd8acc8347301c8a3932683274444202415f98b60a8c5b8414397f647ec5a641338bfa074c2ad41018366) (q (ReplayFast.packedGroup 6 0x37c331878f266e29ca06fcb25171501e60a080790772231c1b08653011213bc27881950a12142c26a80df126107263f187e10e1a426c6c6891b1715057e99f81751ef50206000839d00260a740e4815f057213c41bf86fd1afe139cac2808107c9057e000829d0dfa057a14ec29d039200041ce8013057213c4184808106fe0cbc9718663106608e484d84a71b1646c45ca432f97762accb6c83b481030dfc343808125c6198c1c58833266e0c3ea9a8a7c81031a1cb6c86ed10961c3c2858e31059a0164040844715350c2633585d5042e0acc2b3825f03220c3c205955285db13dc73942b986fe35e414f8f7702ea05cc82491eb075e0ea453d8a8b1b1629f214fc4f709ea2d5a14ec1c906fe0004009843d073a243c27e94012a6e561c4138f6d075e210211ccc25174a4b8c1d488330c52129c43d41c980020e741bf86ff1ef6057c251905d11820ea40ba904c82bf00041ce837f1ef6025e21e84fd2a6d000600984ff012e050422d80010f8a13bc75a85b52b5a0cec192817506ca0d8416d8895026b016c3db40c9abbe44b204bc001012e032457a877b166a0a8c57140c98002116c064815f1779032622d80c9000207245f18135174507261bf80010362072427a84930a161f943f687db0e22428cad68893171d072660d82a316b106c66208bf3026b1a0418440c98002025c280817101922c7459a942709b20e64589850102e22cd446c8b1d087a004433891ab06864a6c09d8b2b11b615d41a482b9165d032604b850102e20004008837f284e0e64b3680c9177a316c55a832f074e58ea064c0110a0205c4a1383992cda10f406483b1065e13643408a851052208c415882d23ba1dfc3878711079e04d42fc8d0d10f23a9a09ac135074e09ac0e48bb0826b197c5468aab158e0b34176977915850326008850102e2509c1cc966d01921a043478b8e8193032409a832f2c862a1209ac43d17c626e44de94df0f76243c8d5929b0f32129c14e829f2a6e04c40bc8c8b0f4615dc766850f0d1a0f2408884ad234e1cfc2ed40c9951a2b3c8d584d9026221b2000c097019200040d885d1026a1dec11c8af916320e04584423982821a1c11c834d06a613641d78e0314b508e627884f5212e1f1452c89d706ce05ea0d8d3e50003032404b800103620cc411c8ae915f229741b6821109ea17d48eb87e121be2c2211cc3310ba21a1c3788847109621343ed870f0e221dec1a984f1212e0d9c1e5829704710d4e34386f110961c3c958834c84731a1c27884f515ca296458190d726fe1364098863f0a1a13bc87c84912c5906c604b8001019208e40d88ae916320db470e8ad883631744b9d823903620d3426c92b11c061f8c3f08ae7216e426c8d8434d9606111c58741b1847213d45818e1d15a900060d880c9012e0d340008ae906a629721a6c367284d00061988001073255fca4b8f6c8003513c2808171069a000470e839486630ebc1d48a568003513c343850102e210f42e8834d075e375cb40884b109a1c3c38883cb053e0a741ca84d906621434248882508ea48f494e890f235654dc0bc89bf0aee3b34723914f00010e565788353adfa435a1a6c8cf0a0205c421e888f14ca296c33891ab284e4a6c26c813b14c2236c2ba834914c60ae62fc8d0c8363025c2fd843d26060d4a064c097019206c42e8813502820dfc6bc82b9069a0e5424e85f3089624142498ab1075e4d12225cbfb08962a4224ecc23153e112e197867d1bad0e5627884f50f8a2fec548966b14150d362e8813500ca4c6c46b8a6f169a0d344f442b986fe35e42e881350d0e0ae41ca81950896111c5aa444b954e2fbc1a684ff097a288a1cac687028213c427a87c51696457c423884d0fb61c44542844b142a0ebc86c42b982820ae209ac141026906c60648097072a116c0d883e586fe0c6c197867d07ca375c27a8905153d06c61bf8687093a13d42238195154e06c45d6449d8d0e29ec37888470fb62a145f78b9f153217cc1da445b8ef6025a223c89b22bd0e561ca823906fe35e418d832f07ca13d44828b5a87cb2e545f383a9213a301a18dcbfb09ea2fec5dc831b18450e56343837f1af20e5426c8a851b522084415909b0e1e457c95884f517250e5611c8b5509ea2d1418d8b60870313d4482431b875217cc6bd42398bf617440e580650dee0e64a3482b30b025a2431940c9a7ca0d4c18d837f1af20324280843d121e54dc59e83a91f09032618d837f1af2025c278817101922cf4537823900b10c6e18d83538732509a18dc097019214040b894270ce2233c21e944f121e46ac94d9537026204ec46d831b0692017418e910922e50c6e343837f012a343412a85e30dda211418d874d075e375c0ad82e31e650c6e34385e3100e0c6c26c8a8886930f948d5431b8d0e178c2fc880712322a2453e857515050326467966c812f032404b8349163a31641bf93e517fe0c6c2df849906a60e8c1dc8bdb15690d4e0a08353146203fc6134349812e0d2458b837f1af22daa1a4c097019205041c093e515f213d42df84990bce0d249a282a707460d4c4ed4381812e03241ca838106fe179c0a08d79092a4d141d18353088e0a9c4f444478a161f9c3ef97090692170450543958702050427884f50f8a282cac885c708950e060a09266812f032404b845b02820e0460c867109fe) (ReplayFast.packedGroup 6 0x49dc7288fa7017e4c722e6c65313390e9e1d38d5281130224277457f8afe0c544d0457f8afe3b322e3d5bf1e9916fe38092488b77136450a45a18c961bf21c5c38b1eb9167e18b8f448b3b044408c8ed08b37366c4ab442b88561a722cbc6fd120d165606c90fa8b23356472645879ebe15fe18b8f3e8afb1bf4268457b9fe233c477645758c2a25f2268cf7b09a23a622b8cd25124d159e23584a28acb11aca3d45639e3e385c0a38eb68abb33ec6da814f1d01156e2e988248ab31be462a45559f2a3a3c0aa8dd28a9f1be4924441b883610644c445419c963a247b244f9928a3dd21d8c4f91ef507260e480508473006c93d83b0833f08e40cf453f990a5a82296c4b9199d14a6039858a8a2750e492445119e1e3a940a490208a1f0c647f244fb867e340c1e08d7089f35b6c78144dda07a3aac0aa8e04895b1374256815102ae3a0a26ecf1b1d66052c830444faa06113c6f244bdaaba12f2209c41315da3b9418b8fe689a3052478144bd9ef637740a98e9889033f3c24081ed20e512b67608f290292418207bc0f720310d36466834c893b052c71d448f9dd239a48158fed0ffa403a240d0731f9e1e84833447f8d92404c7ee82731cbd115e232845681ef405c72f901501ee3c32232c5a92469116e6d68deb1b7a1ff46fc420d8ea61fb441f874b2136142c1068d290271115e31a85d508fe547c1304005931a0454002440b81a6102a225c44b029a054c73f444b9b6605246e0441395da0c541898ed688170034ae443f58a965c721f2d2972bf207720e1c1c315a10f1606a83c4876b4094788814d1c010e2e1c58dca854729e41518a8c8717053477b426b91620e2c285423984d608e2137d02104de3ff2106c20d264e19921c5c7e10716199484d865b04190ec639194f0874f392c6ed439580920f5c3b3438b8fc61f84386909b0dae08368fe820d1c4a45ec54543818b622f4a1bfc24704b616da1a9c99b0f7d0676707819d1e310d3610b832b04c10d268088e6b205a3bac3fe8fee86873bcc0a58e84867723041d481a28663327c66288e8865f39347a28ed31ece1ff47ab432d92da3a4c0898e7886574c14899828a86473d5434b8f5886233c740a68e14861322ac13042cd807a00ec71a42b98832104c828429d93423b22137ce631dca1ff47f3423984de39520e9cf171d5e051c705405998a201620e4c191106d07061d481d2836307e489a41a39d2e39f206fc37f01bd067e7eb8e58801b034c0068464833b051c75841958a4a048c896863280f301e478d415fa09a40a41e0900680f333e475940599f3a1b847b940238f22557a000c001002601640118b37070e13dc0ca839d02be0004009805900462cdc1c38078832b0004009805900462cdc1c393e5166e01e65838d8b1625008e000801300b2008c62e84f725c620fc388883d0e1e142c03c8b7126020eac55a813d27ca123c61340798002004c02c802318ba13dc1bf839d184e362c0af8bfe806717ecb3d40238002004c0118059006613dc971883d0e1e142c41f871106fe4f941428da7027a06546c58a9d00f22d620cac4f725c620fc3888aab16ca01e61d59300806700041ce8013004613dc9718833094e0dfc02c815f006601e46c58ba329be2a7203ccbb129be2aaa019c0010026016427b92e3107a1c3c28582851b4e0e7424892b110761dbc1bf85fb0066362c5d18c1b0cd60c2450c85cb041e067c6068579219900ce000801300b213dc971883d0e1e142c1428da7073a2fcc0d88bb10612289c1078033033e0fd2011c0590002004c03c8022827b05041884023983a13d41bf813d1886124c28587e70fca1fb43e187cb0fb61c448dd881b14aa32545c8868f0646210c1e486912b7606742fe8023193504f66218be5183a13d41bf84930a161fb43888b91042a435203cc43d00b200041bf93e5121e13f41ce8be52a6e08547b640598002004c03c819500b204f458d8af916120e1c6c5413d8d0e04f41c384f70f1e07040e485f322be111c0d182c3108a2c0c4eb870d0cd617540ce86ef15aa296457e81c50a2621942f88afe83932bdc98c883321365d7456b41958002016406f80790026065458d8af91b162c220cac0df027a06545728d8b15cd065627b868707521e2c8cf858f2e96211209ecb0509ea111c5884079a7ca01640008013073a037c03c815e81bf0db41c38af280f30e7421e84f109ee2bcc1d4890f2a6e3db202cc13d000201e41d0801300b20504b0a80de80b300040098079027a016427b92e31066129c84d866306fe46c40ca8b951b1608e20cac001002601e409e805909ee4b8c41984a721360dfc8d88d7922be2cea02cc37f00b22ff45dd8a2f07521904612405986fe1a1c0ca81c9059a0ea402c969f0de21e8c3f0884507960f24284850b216e25ec063832d0656106450b8881110a12043b041c99742111c5d7419589ea2e8450b845717e104f69f2800100f20dfc1d0813d02bf10f427e95371eed04f6000801306fe35e427b8b6f0002004c27b807913e62d1c904864516c5020628d851d238204f43b340798102000400993e500f2067406fc37f1af20a7c06f868702be4b8c3318833266e426c8af8a6c82bf2d5c2238b6280f3000400986ff010205049f2837f1af2037c03c815e81bf2d345ad8d8b16dd01e61bf8d79053e1a1c0e480790a16))))) (q (q (q (ReplayFast.packedGroup 6 0x185415e827d04d61a4a00cc43309dd000e0be8001039e0e4c00286790e021b84044800301063784ad0953f2b72016c1498179098a130496782fd05ee03a425f8463004e05fc0098e330032065c2f7869280333a5419781c10cca239415140038002073c1c980050dbe19e438086e1011200dc26084c505fa0bdc18180e9097e03ec0098003003200fc883401982fe05e494e80190c4e47e43ec40198c3616bc74a80dd0c6207ec145832f038213d446a400382f215040bf85ff0c2618ac3128427011e441c20b8531253a010400c822904d20a2c023842b08de393c76384f513da000c08682091e963cbc6b2803a84130f047a88323099a0c6c60d410d9e663d3c6ab803b805a1d8200cc427004a0064104849f07d900de00081cf000a1b7c38086e1011232a4149831d006e03a467480fb055e12dc3a2899f021a023c01d890a821b00fc380403ba592441c10f82bc806f05fc18e82931952000433c87010b222044272810d025a0d0413286270c56185415e8b83134a325c0478269007604ec8838975043e15545c08037036e1ca45208936839f1bf4002c00505e22224000808929c6492417e8183030e34d466b82dd0171001600282f10112073ca27945324920294053801b00d6042a0e7c18505e20224000867919ae073ca299249041a144a0e7c089030a0bc43b994532491001617891ab08f60bc40c4808900020e7c1dc800505fa073c0528cdf014e007403682931ed607542ce8d52839f000404482f103120e7c1dc800506060bf41aa84b51a6a3dac25984bb0b3a03e407d84e70a7a22cc3498411134a073c15b83951e723e3c7d692770bfe137a208c693116634d42738f6b0b3a34fc250860f1eb60e9c3378fad0aa2104494585d6800b1b549248cdf014e4d4c00244d3a7ba1ce49e2447b91120bc623d944f09d200041c986790dc6174425182f088f702246b444679bc202e222fc7bd0d2510ce2d685a709d50e56308861c839f024c06e83a7008e15242a88a530866073c03b437399de0c5428740058c0e538c05380a500da00740ea800486e3173c89042eb8cf2134a16ec5af0b523c840c44289892a136454a426b824e28e44cf8556841b022414992b6811300041cb86fd0111046e33c82f70cad04561b9834a81130224127809500020e441cb836705be046c2788115273e0344b3e93cd02de05cc0ba818b096a048c65c80510bb60a2c1358cf31a5204e4458820d207205740b084190fa509ae2358790822b046c0008089048e096c1c8826b022a0bdc000867909ce16dc32b82dd19d60a2491e42dd89ce0b742db411582360004044824704b60e4433c84e70b6e0454177865705ba3e2401f856708f63e8216ec3bb051317f4349411582360004044824704b6093c1c880b909ce16dc0c28187077604541448d5284d713a408dc089023603445e995368237022408d8013000219e41288d7d11ea1302128c29305b9046e000811b05fa02241278d5c8237094400086d50112091c12d8679220e004c08d826b05aa4fcc32b854d0d2509ae04f813b09da09ac6be8475063a0e546f4426b810611a49dc90fb00c2242a128c089049e000436a824702fe096c88385f904a20bbc05c42518cf2500a08dd3931d3a0a4c6be40dbaaaa0622044c0010722046c135808901b605a489681230a7d036e044826b047e0944124811b00020e4417582f706e2036c27e84e719a209ee7c4833b1f41036e06d90fb0946117c23385b7273a12a413d827919920a04030818903360f6c073802686e313a404442eb8112046c27485be811309ac124811b00020e5c1c882eb02d24e84896918d02ea048c65c830b05ae0222175c26b047e094408d8001072234d488385ad05d62e24178cfa102fe0cec17842eb81b6147c785426b823600041cb839104d60bac1b893ad279a05cc0ba84b50a8e47dc18185250246062c05d84fd096612ec963858d0ab2386c837906d205e404c7e790671ac641cc22681190f41156619d9037078240622a7c88d067633ca2a3c00105d60e4429fc1751ae24eb46af847708f713f419d437180020e5c08d826b05d60e442a791f705ee0c0c56f854f000219e432b84b3097603e405c8185030e0eeca9d83a70d26011c1448551045a294a175c391072e0bac1818bc485d734d40ba8173275a0dc410993050b5a357c23b8b89067509ae274800102d2046c1cb855929e6357208dc001072e046c1c882b304d60bac23d82f70cf2139c32b803f12f91286273862288f749248c681751a0635c40e086650ad2115e1948a7885d734d4896817502460dc2135c4e9000205a4098811b047e0acc2ea839707220d9c88385ad0c2e11ec0098c551afa12dc2288fab09ee2e8460e90d71535046e000839707220bac08d817302ea47ac2508d7106e213c429f826b08ae17e4925426b872e0e441b3849104d514fe2ea80010cf2008c92584650c6a4ebc2fc82612a3e131a250c5d506063f840ca437186ba084c45884f709ea483c8658ba082370bac2ea8001072234d492482f70606098456f853f0432085c232821d085e151c25084672aaa0eec0c496c10236039c03b8a5306e255aa2a3c42f000219e425d80f92d66195c963806d00b6162c2a38a5285d713a40b4817f05d63152205c5d1081618ca1afd42706bd178e3708eb48bb734dc49e45d7896a) (ReplayFast.packedGroup 6 0x15c68d84150dfe189c6848d0b2e52166202ad1c1021a3d0c32686510d861c8c32a85170a3a015446786e107d20c1c1af4055821a01542d9865506c6145c28e80df01230c1c9a594a880ab04347a1864d0ca21b0c391800106ce03ec07c80f30b661bfc02a804501220614243809b19ad0156008805509e2025428c81890746395c422874d02c1043639185b30b4a04949ab8d21238204344cb82fd0dc20e849408260821b348439185ab0b66195428c851d0472233c37086f729c60d8c1af8011066a5154b65828f2c22043211ccd210d721c8c9ab85b30b4a08e412886071e26097a128c7231a421ae411c800101f20154a2985b30caa0d8c0c496110dfe09446618d1081bf037c68842398b56169417e83a10472093c13395652f4d020632886550c9a05bc04042518b561694b884229acf2352a0dac2550369067e6ca875a823f07a40f18d22819b329c0668d1c801b067c08f80670002000c0bc94530cf232c400685a30c2a1b942be411f80ce514c00180670002061465f811f05d626a20cfc067000605e4a29892680cf019c0018001033e08a416995cd06c6502c2d7808508da513423294270df908a60cf825100ce08a400685fb04a748f4a5042518452067c033800304a2174ca13846b0dfa18cc23285fb089e5282128c229033e019ca81818900060eec2fd85a104123dec925840b198508a6033819f00060834128804c841b46aca2b400d81a6003455e420981aa11ac55e419f80ce13a404180010cf2067c27680130452558c66c82530dfa185c104820c8453067c009800101f6020c001867923521bf41068d9909c9083626095291af9082625b8293185d067e00180010cf246a437e8ca480cf000c03383b10ee21bf2033c4e900cd046e1378413033e070453c40678006000433c91a90b2d00de1c791472685003eb7b8f6c800700dc0b780370236048ca558003006e05d4000811b05fa048c033805707ba16c42d986550b4a05a409a93ad279a1494896836502e6003c23c855323821b842a74195ae9251f4437411b8006145c01b86550a3a00040ca967d0235065632886550cf205a40404067806e000c000806701a252c4b3e86550a2e147408dc30b04aa02769e681b680cf000c01b81690b5616940008067013a046c37081948237000c2d985a5000200dc0b4809d024644b40ba86550aa5027632886550cf2020609a81730e59019e0018783006f000c2d28081006e35cc10480ed23821b8489d40378102000c04e803700ce046a044c0450eb6039c63b4037813a000c46780810b56169401b82290dc2181c3194037800602041068001013a233c2d585b10b66195428b85a50a3a149c37080370c5e18cc1f48cad085e0c2c0388091289e553c0448092813b020400185b3013a08241278de104d5082600180810237514c6ca8208813b020400185ab0b4a082408d8265013a181c37e8632813b024404d809d0dfa16ac2d2862f2d6618ca132c08100060834391411b8102000c2d9800104ca046c135c18519ad0996001808109d20822114c0ed238108362d585a50b3508260bc91c08103000c0408d7328fe000c0408d730e02237a01bc5ab0b4a00dc31741fb80c2017cac4411b8b66169413083031f5d0206001805707ba16c42d280010102046c17e8d210dfa18ac370847519be1d6a08dc00301024d1c02b83dd0b621694565811b0dfa18ac31386e108ea337c0e7c5a50b62015c1ee84750a2e343c670910b06fa2d44685411b9a42000a040c0010006348437e86e1072600442d585b302360204146810c8103146428e808103b9046e00180011a421bf41c986e10b5616cc28c851d030e0eec14781d91952149a08acd0f02223382047c5ab0b66023c148810d8382344a047c05707ba16c42d294e308fa38b2044c05707ba13a4aa44037af4218ca00cc5fb24f9000e001808f00020c0c00c81690e0222240018175279a02245da92d1275e05a481c801306ce335c8d284fd006d023e0018089003205d40b48701011e034499a92b7289e335a047c00302ea4f340448bb50e0205a404740dd9bc635bc28285628033000c9e681690112000433c80dd01ae44b415e81232c260e7c08686e1003104360448001000605a406e80d7279a0af4b098889073d03760008089000605a49e6817302ea0374292810d06060bdca6a86fd0dbe04542fd828b24fa4b242a4811a822b4eb409a93cd0246538429293af02d2000433c91a50ab604540cd8ea8822b076c0ea85f92c96009427984c0821b11947158cd70bde1a4c08d40dd80060374a6a80010cf2006206ec00302ea05a4044800101ba034499a92b72c9e335a06ec00302d205d4047d3cd25a213ea01fca7b11a900ee9cb8cab03a900de99a84a3006e0a2460a4037806e13645058a2f1b16286a01bca511446362c50a4019a57a1312002c8250a620fb2001c0890032538c001800500021bf4370887f05fa0bdc181800129c61bf443f818701f2538c0218895234a066cb2b811480330014000801907261bf200cc00501120e7c37080031d6a0014044839f000621fc6758003000a02241cf86e1000221fc07c830305ee1c0436f8679003200dc3138531235613bc26091a5255201840378075112a57b415e403780021c0433c91ab09de130432b85ad0882117c27940198e0232a41498ce90032)) (q (ReplayFast.packedGroup 6 0xf12033c00b00cd0bae00582ea8637002c2ba400d80160032186c00b06fd0bc6005852c85c3002c35942dd80163c8215bc00b2e790abe005833c8547002c729428d80161aaa144c00b08d909f6005861e84f3002c674426f80165112135c00b04f10996005962684a3002c9ed42438016090a11ec00b186908e60059106846b002c47f422d80160fea114c00b0a89080e00587d081df002c07741ff80165b7a025c00b009507ee0058abc83a3002cbc841cf801644020e3c00b2b090236005808c8377002c29e41b980164c420dac00b0d6106be0059388833f002c8cc41958016443a0b0c00b0b6d05660058656825f179c2f68c8e825b17ecb8d411f883a071a08ec1e303d23ec208ac5d5042e0acc6409574821b03ec0974109a3f62e72076c5e72eb6179206fc00b0a7a49e2066c34d0381026eae68cc6806b193c01a4099926a0f92047c36b0f9102262fe822c810308f47a04071805a137a02bc1130211004668b85348017002c2dc800b010200442d585a500ae367c044943f0ada002ca1f819f0016145c28e88cf279a4e7c0db808e80af02040058071249d002e008800b00ae0f7428b85190a3a026402f8047009207ec68e8bcb1a3e25c44c5911b036e233c27b89a68133004404c865d0016026c65381590006344204dc011291102660088d1c811f004402b83dd1b1e026a044c0111b4102062938011810204d400840818102233c008805b002a43a40058003011101c60058d308023000400885170a3a195408a8071231a0c1c9a5911f02e613a407c871c811313a44cb40718016000408a80110caa145c28e864d09d2265c9a580cd060d004600880890a4a16942d580710c62026432681150dca002c3804089802201c408a80df011101c600585170a32023c0088099022a002c2d2864d0dca146428b80ed021a047c0388529221103b60088099022a03b44cb410d801604949f540ed8b4a193437288cf0016145c28c835f023e53dc0378503014d026600880810a4a0264076800b0b561694318870281330044040852501da004404084b30b4a16ac317800b0fe21efc6ce93572cfa0262076c0810016145c28c808fa79a4eb42c540898b66169412f805707ba145c047408180161bf469040118e4600449cf80808023004408a85a5119e16ac08e810d0c6203b4044411d8016145c28c858501da0652008c7230022002c2d585a5023a366c9d4411d822a004400581690df2337468381491afd03b632a85170a3a03b40dd40118e46047408a800b0caa145c28e81610022447c38181cf195206e2008c723022a04742d585a5025a06d46cd81cf002251dc0ff81ae839f16942d586310b66097c044c607011106d60b0819f80161c0a0cac655061a00020b0c00b0b5616943178d72823b0454391800b0a2e146421894f7295102060b48080821b233c08694a8822b002c001410d8016195428b851d07d20c34a4640ed8022447a066c20326b502761019364813716cc28b85a504c232ec43740998b661694130805707ba145c0ca40718caa01c404d40918c4e1bfa047cd0922165e64437408998a6015c28b810c80ab018402d84a48023015c1ee85a50a3a07fc3eb400b80aa002caab808f0016015432a85170a3a022435d943f00020c1c0088c3b0139023e047800b00aa16c425995368113169402a800b287e19442d5864d0c6602243609417249d023e048808f0cb90246005955700a9023e0058055287e16ac2d2808f0d6e1b8431886fe811f002c02a943f0ca216ac32a85170b4a14643268633000202240e886c0811316ac00585a500aa50fc31985190a362f5c28e86bd28aa1fc44cc8ac48023002c9cf80548017015402b83dd0ca216ac2d885b30caa145c2d28089012203340058161132e1454259847d01321aec08e83071ed2448414780112c2244a4047409980aa0244066800b0966241a005c091019a015404484b3192603549c9844501da002ca32804700ae146428d8bd71a421aec35b81150132328a06fd3572951033602b80550122022425980cd02c20c0c1ee85b10b4a11f42d985171a421adc08e8261147d033602a80910112146428d8bd700ae0354066946501da53cc6f0939324d2011c0058115088a037c65140cd8122015425991c0812319746ca8055011210b42b24089833e16cc32a8d21012202248be89970a2a05fc2908d1303820042044c00100aa1aec0cf82290a32147418184b3019a022428a817f0369024600080551a421aec0cf86550a2e147411a81cf012108d602b83dd01d212cc11c41cf8b4a16ac1148055033e073c3188d21046a1bfa0e7c05707ba19443268cdf0966350a0dac52103ba073a0cfc19f036a015c1ee84e9027608e66609462836b015473b8001045216ac32a85a5129206d435d830b05c218c4bd3865c836b2524114805707ba19442d585170b4a146428e864d0c5a1b040da87eb28aa43d44cc910b18f908d646785e28453015435b8d2082c312cca37411f8caa145c28e816080ab1c8c00080f90b6601540b981690b62047c0498723024658cc0c54161919e1b84451411f80aa52b4391410d9a12344465382351a3d026e10083072211015602a84e90a4d01563918055013601140738c7081bf047c114409b821a3d0c1ad811500161c8c02a89971206193432886c300020b7c06689970dc2) (q (ReplayFast.packedGroup 6 0x1ac03c80d129c2048c64681c912be01ec0a48f1c80f34ba412e83110352014403d406b826a4f349d692e9025253846078311260a01c2008c00f000205d40b492e9098604d49e693ad02de05cc04580110252538412e82ff00f1004603582170022233416492b503b1022e26192e9231a44b40918305049601e60d5833b03a501ae03c82d506b500ce007800102ea05a497484c3279a2ed4019806b01160cec81183c12005022e0ba800102d201d6974807480f70a2c038406b8066003c000817502d24ba49e68bb5266a130c9d6816f02e601d41668e071dca06ac7fe9045046240844d98111096612ec0f782b9165a41041fc894d20860f441ff4033801e00040ba816925d24f345da9335098605cc9da80bb2c7a00cc038833b04d201ac03ac64b198501ae16f8f171cca382c80181d3298e053c17f82f30e5241641178fc90eb212ec0f481a705c22a5a019d2e90c96330c37f904c80630db4460400f8002003c0ba816902e605bc018806b00e601ec2ea808b256a4f349d6803325d24b4403881d500aa5384091807507861442045c03325d246348968123060a447c0d981a926960b5c0388d710c2a1d8c0ff407b80664ba403d918d225a048c18281b303524d2c040c071035501ee9e680330baa4ba495a92d100f3075408d40759d3e05247844073826a003a035c00f00d604a4018964080d7003c99a8031000205d40b492e900d6330c0398123225a1bf40af40738062003c0b486fd00f101ae00781690c95015602a806b1bde36f46d687fd1bd501ae0a683c31e1101566fc814d1e1d00c6007816f02e605a40ba8001275a4f3409a80310baa01540358337035a538406c82631e4a1ae4232406b8002003c02a817502d205cc0b7803100d601cc88f960d2aae4e7c7924073826a4f349d6852502465384792406b801e05d4000816902de05cc01893cd00aa175409a93ad00d6447c292812329c2098c146846480d7003c0ba800102d205bc0b98031279a015409a93ad0ca601ac09194e11ed101ae00793cd000201540ba816902e605bc01885d5256a01449748033023601c409a93ad0a2201aca70807280d705d40b4806b025600d430681fb00e70f0caec4055a87e46348968123223e5834313803480634f34018943f231a44b40918933223e15e4b064031a5d2072c6619335279a015401880711c0e06ac78a82f305fe053c031904909760b840de40718ad20df202ad3cd0bf647a493e857300463972018c031007f4e5c3fb40319986046a007c00f0062029c035806d00de0294042801b003a007cad095c5007e540c00683ff02161b6c45382528063003c01f800d000219e43c68071006213a42738055038e007c00d825328a6042c0398121122101c62ea800f2a06003403881c70bf60accb73938d04061fca038c0711962003c01f9503077633aa038c001001a1e342ea800f007e540ca2b81cb02fe05e474e939300660aec95a80990be201c408d804d0d7608b4baa4071a72601bc0bf803f28ae5e040e0876709da101402683db096e3a2c7c2403f80025434663400f807e003c00681cb000215c466197810baa55d4038803109d2139c02a80f90762007c00a821d046618540b04071866205fc0e096f6807f0004169917d001a15c40a08331006212cc25d819f076214bc351869f140a020472e400f801a00046e68029001e00c42748f730ae23be407c84b301f612ec15c80c500f613e41d8810b1d96039401f834505a60d8c11093d1026e427c137828d0e8e24e497d403f801a072c00784e90ae212cc27c800101f203ec0858ecb02263be407280311ee612ecb188f6f1b9a01ec06282b909ce13c42ff803f04d2071c03881871c8a531c39487270e5e1cf43d787210e3e1ec4083810507c2597409b849b099e132c16784850a665aec60e400f801a072c1988f7702fe003c0a0801309ea01d2038c00d0a5e15c4a2980130396330cb188f6f1eda01c47ba84b31eee01d627b8215174101c6765803d1ee637340628f6d0ae2003434a85ff00020b7c00984d5022638dc27496c103123be407d80b5090e3de40388f3105fe44841c5893b129500fe1dd803f1ed90156006800109d2139ca8681c700aa094c051945300d60aec175810b223e03bc170863480ab139c0e380012a1a0034274857128a60ec4a5182bb1ed21a7c7924031800213a4273879100aa54340e383230062099c100857104fa514c10e80da80ab139c27486070ae2514c02a807504fa088c113808a80eb181c27483b080ab181c00684e90ae212cc00094530976015427383c500ea0e749e8808d01150f16006800128a60154252954f00da06241ce93d10776023610f808c873b14bc07c867914a606dcab5857305d22814075826e81170eec0c495550116023613e83b08063139c00085d52a1a071c19182670ae2514c17f818904ba00c4046426784ce261c1294201801a000427384e904020c8c1ce89270d3616042b2439d8966514c36381890b02553a191d50d038e0eea100c4e70cf2181c2b884b309761b0c363852f231e08049ca8322872b13dc3ff437d83820df20ebc21d03ad0dfe33c9592832b17540ca437d94f20e94546435f806a447a1adc1a9060d0d0625e84d0867b30f41508aa8822b0e7408a839e841319e436182ef02b1002e00582088647002c307431d8016) (ReplayFast.packedGroup 6 0x17601c805b00c212a2024c341194900e609a81b1007213dc00940398092011403386db007201740988013000205040bb884500e505de0d8870d0ffe4aec0bb89170f1a21720bbc70d216e0dec9f693090dad01ce74d91c30be6253a02ec95d0362261427b8039009213a44b388271f2a000c1fb86db135900e60d88049008a0004b6083a300ce1b6c01c89ad11e625c43f484f7108a1c3495d898b0f1a1ffc43b40398086011400a805b2356028c02f806100ba12944dd81b10da2004c03983670092019c36d86952d820e8c0008047031a0e7cb0982d3057a06ec33d81bd0c6a09bc35081e71bb63e6c6e381771c9600e20bbc1b1127e362c4ae4039836213dc2ff80470072010c2f69179058606043b4817710a906f6021804503621b4402f805b00025b040c68073073e584c15e82d300ce011c14681b505c20e9a0c6c18d2b9a0eea0d8c1b1074604d40228067000206b402486db134e27048ba884d0e2206f41dd88ad2a1a436444341bd835a012409a804500ce1b6c4d389c10bda06c447e818d0772330c44396bb125106c60d68135008a019c47e80490db6269c02389c1075a3e247bf8f3f1d9a14ec18b8f870d723d7a0d6c4ff000205c633c85d102e2000c37541a78bce34ea0cbc96510fa0a64454418d842e0acc2fd925682bf1a444c940eb8bf603aa0a1c1412d8104f62f4970a826f0afcad4800882370e1c1b68be082130c7c557410790f6473c19941058cf21d540ac40f786a602ca077c4f7070e460c9fb40eb8baa11c4a3481c70566491c876842f1029023e2f385c1054e083ca6d836b011e203411d40db82123062059c2bf001102be00196f0811b45dc27495da81134984004407d88324f22029c41902321c5a017c543276100260048f5a805b0bdc0ac400982de3b7c0b4817302ea3c3472f901301ca00b47ee827306320024394873d0eca3c1ca5281e11ff63a8c7de801785fe0002004c16f1dbe05cc0b48f0d02ea404c004802d1fba00bc80d812b1cbe09cc145807d020a531c0b680b3017634a46fa876d2032405c21684a9002e0fdca9185f1114900be18c8e5f04e6044c266808d202e1d0439f875d0e56531c0298d29039a406429c956a805b00240b78edf02d23c340728175202605cc72f803d020a011c077802f004a06341b08089032e06448f482911f7a101c0169017099a406c0958d2f01ee01dc80c8915067500be0778269008e05bc76f81691e1a03940ba901302e6397c082802f015e406c09584e52a4619ac6fa816d0e521cd439e8f071ff61aa419c82df1ad605640758ea2815f00240b78edf099a405c082801309ae05d40b980ef119a09a472f81691e1a00f40ec8051226a546c164862f203e088c2ca9511203237d4694802902da1ca4a9e92fb028e3fec0f68ea30252036ca84402f81de09a4004816f1dbe05a478681731cbe05d401e8105081202bc80d84cd202e1084212841f2032407c80a8d29005e531c394953d25f63fec0f681b11f7a271c14840af82e604140b48f0d1cbe10b421484232032405480b83d32a3a02ba077c10503aa05a40ba836101dd03de03e842d0852406480a94eb07a649ca077c17500e2404a004c1691e1a05cc72f807d02de3b7c07281752026002480d80ab0e7e1cac07790191a5253aca7694c7202e3f74134840102d23c340b78edf01ca002480d80ab0e7e1cac0b98e5f01de40646948175202601f4a768fdd298e09a480f9329272e3ef2077c16901dd00260b78edf02d205d480981731cbe041409581370012036408d400982d205cc09b8175020a406400480492a460f646fa929d202a11340328cfd046e513cb0e8cd71986401a004c173203234a40b78edf02d2397c80b80f7020e103400484b71d4504de2168429084603da08dc9b700ee3f7414582730ac103be9d6852501dd041e0b98922820b4f347ad40ef9e1a3a8c0a5833f0aca407206dc2ff1f790316070911905c657c2056c3e90615026631582c4811b039418c8104807f07dc01f407fa5720002035c2a7143201941538a0d1236212c38782a71412125c28682a71412125c15582a9054216ec2f3885f10c6271448d84db09ae212438587cb0fbe1c94035848b091a164c1f783f72e0e0b2c508406b8f96179c36680ad087201fc47884890c7628441f7929f10dd01965ff800100ca282c035950d172901ae0358bf480cb02345fd8bf5018a02648ba8bf701b61e94386839517fa01945fc917f1699036e04c917517ee0e0c17395e915222fe4032806b027a2e5204cc38300022114426870d0e220e545fe80c52bd22fe437b930b013103161d68b4c813301ac5ca408d97fe023433e8001018a02641c9959915220ebcb40884d0e224364a868a0a813313c400082d301310316000869517ea220c176800105a62ffc04cc67d17fa196c99b88c71521023634a83d48117059cae640798006003a035cb4d028601e4505806b17fa5e4c2e58cca80f301e41b4836f15f25cfc5fe40798d120ecc167957107fa20cc03c93ed17f901e61fe87a3076613fc14390d515f101ae1b596bb2dca17b45fc806517ed00ce93a85371a8900c61e587a50f4642dc84d936a800f2b4cb2380070926288414c8aa48023003c000817502d24ba40b98033002200c4261806b231a44b4091830504960c441de844a80d704d49e693ad25d2)))) (q (q (ReplayFast.packedGroup 6 0x56649cb419d80ca2fc460e8b571536071460841918df200ba0c1d13107d617648c9847d085e4ee2019c7cf0bb200ca024c367285201220abc3b3059e1a2442d4127887a072c271927481130afc04440a782ae19e437186e7072619cc143818300260eec2d485a302ea05fc0c381910daa34d46be82f7024e337c05380a509c23df4147806d16f10646ab6817f1a69060e00186e682bf0564354830a82af1b9c33986790dc617440ab839304f619cc33c86e30ba2128a0abc6790dc6169ca9b41538c9e0d62084c2b1021105360f38f6c8293055c7c24129868a0852088c6210545043e21d92e481fb19ac1c440e184320c22067c27918fd03161868258817f3d7476583171e7902f649985790d3502c62e9847481570dcc2bd409d806a193c329815f0d81026679181491d7501f62ae819c8097386c0a98eba809301241bd837714990126501838f17b900fe17781b8807b00f48659502807b00f40b98f00807b061c0c1803f017e02ac0b980491f46012c01e8dd8809707e42834049816202fc01f81730156173402586a101320c94024807c81330bf40fc949c80fb02c405f803f02e602ac7698f8508de173402586a1024e02740fb827f064a50cc18a80bd01f900f605580bf007e02c40b9832500923b4c0728f851e0e1cec088803d00fa3e7406780c503ee09fc04c40c582e611ba024c1eb03de3cd41e3834a807f000406280bf009209fc01f40c58662032c9da4049876a01240a68cb5209102fe0b9800101560cc47a282fd064a02fc1898f84817f02ac000833106063cd417e832503d602f40c18ed2817b0b7c072950b0d2a000a058c1731a6902ae0b98402809337cc70c83c11c0100be7bd802f017605cc73380c1017a02fc82e8e13200e01249d68d5e8093185c0fd8461055d00be1138ee701623acc070810f025208a482f82271dce02ac26690550092417420c80b11d66043c015803d0e6e469c0ea9029018a07940f781f31f963fa480390630322152c1fa802f043a423c13b816083ab089c773803d01623acc015810f0452417c024905d08321cdc8d380ab099a41547bd918d001207c40f18236815708a482f82271dce02c475980e103aa1cc439d80aa83ab089c77380b11d66043c0708129844603d2024c0b1009204a482a842102d20752094c22920be089c77380b11d660384087803d081e08b411780d90252414c0ef844509a6088e16f800083bf003c2514129884e077c111812900b908be0588048845b00ac8d380010e6e5492114c0b11d663dec0b4939f0459075678d80b11d6608a425640b19ef602c4292905c816308c478d823301763dec06b80090196399c0688e13005208bc82f8419047601bc241905507fe009403680b1298e4fec13481d51fd102c67bd823301a2384c1188f1b0176035c00480cb1cce00a4117905f083208ec2419055253a414c226806f07fe0f4439487af016108ee1138ee701ca4d8c394873d25f653640f881e320aa08de83191231fd108be1188f1b1ef608cc0688e13096608ba119d4b11ef508c60b48f7a845f053c830422d99f23c6a114c56519f1089e0b78f7a816708ac0594223a05207ac7e5902903ca07bc0f98fe9200e418cb7f822905ae03e488f421d849a14ac1f4420d8bfe4e8a105c0d500b9055e74681571ed908161d49344840705fc74a4201872656620ffc6ff026d07b632d8d6683d300045408a7f151a07a426c81ff1516196c0f641ff8cf207a434a84ff000646a20f6d2e114d107a653f8a81151a00040f48a8b03fe2a1c48d88490fbe0804278828703da270a100ca8d150207fc543891b10961c3c285849714f907fe54481e90ef62a2a0f4c00115122a3454084f7010e2a1c0f4830f106507a63ff92bb03d1021e043891a83db0a9c2e0813d14f902ce2ff82a7016507a6541878d138506be12381ae83cf3bec0a48e8c83a711940e98c8483c341c41e0903c820b0a840044015802a04120ebc01503ad076600a820a83a700541a341cd802a3aa20e5c0150505072600a8e488383005477f404d802a01320dec015093d06c600a82b4832f00541bc418d802a36420c0c01514a505de00a869c82bf00541024143802a121a09ac0150c8d02de00a876680ef00543aa4067802a5382030c0150e25017e00a8708804f0054013405d802a01da02dc05b1466161a02dc29d1d99011e26d8508808713dc2f240398cf2067c17b84c6802b04d400a805d008e0eea00ac05d02fe02dc0238043000200e402d801500be018427f84fd0146019c1d891f7096612ec001839f0d8e4b1c0af8588816f010c1068d3480bb011c021801300ba5b042748d7d04e23e2403880b722760854039c4f71f55011e000950d00be00e402d80450582010c0398008808b1fe400040438002010c1698135118e0004021950d00be00e402d82c1002a43a4022817f0dfe01cc1c985c6808b050c021c03900b6017c0228135058e010c03983bb00e23d3a021c0390dfe01140bb86e100b6017c163804700860a2c0bf91a52d9a13ba0bbc03900b6017c1638135002a43a4023804302ee01cc145817f0c9505de2e384e9199901160bb80010072010c02281350dfe177c14384e903120604273826a830300041cb85df260e525ca2b4177800200e409a86ff050e0eec27496c080e700e40cb40678072249c20197a72491) (q (ReplayFast.packedGroup 6 0x7060028b90837f00145e341ad800a2b420d3c00517c9068e0028c56833b00145c5419b800a321a0c9c0051879060e0028ac882f7001460e4171800a326a0adc00517b905560028c8e829f00145f8414b800a305a0a2c005153504f60028ba08277001450b4109800a2742081c005149903fe0028bce81eb0c6cb5040f3a34a0d8427783650882110c16d8026810b0014050824f010a335a060c005198502be23280852ee5026e00283a0811f1274714408982963a0c0aa8dc480d727ac00289f513e627a427b89e722be2114386838726864aec99393190bca21bc4f889e5280227ba019c4fd0065016600292091939015e00281e6806f0b4c27888c705a6067c348867b2b9a46ac009803700ae019450489c5142227940e28a1880af016402b8a2715460e1c33f4059800a124c28587e30e1a0c04517844714a900de002838300b205ec01b8057033a111c559405980d6462c0028c1d16b2016454e406b80ae2d9455580598756461201bc0371545015e0028aa918862d8c6128a250d1e0e0c0bd4055800a1bfc044402b9e123b7474f8fd91cb6402c8068ff70056079467a80c100ad012615f810880631eb4378400780aa06aa002c0010cf2001c0d68013027600140a0839305a6228499794292816004427884a3092a0162002c13b000219e402480070026001403585dd0a0250a41b380f30d2a00c45d289fb092e1704153843f034d00c621e83a9011e21ac50d8867092e461c018884b109a0aac154870f0e2214341e4890f023254dc2bb931c80d704ec00280490bce004c00381ad00ca125427a806b01fe08144fd406b84ea2e92024c00500920ea41b680010026001c0d68c21230e211442590b70e1e43840328501050e0e32024c0010cf2001c0d68bb702820e4cae69429198e0044516909100c9001e09d8007013601ac0578667000a06b409e804922be211485b80f5140646ac09895fb13dd03d600280af027a140404d915f109a1c44422874d216e04ec00381ad00d6199c024843d00020b7c8d5890f2a6e04c40be817901ea0ea496140f5937e1a1c0bd891d16860eb41ba83cb0aee391c76681ef064e0a9408187190e2a1ca4399816d01ea056a09ec13b000e026c03581ad002600148af884b0e1e211485b90e1173a284cb5e8b5282775cfc00040078282001c08fd5cd0001001e0a080af0cce06b4000839305a6080499788a12852502c00882bf09e2128c2e3800700b1026e03580af0cce06b4000809b175605041c982d32b9a50a4a058a21002242445f6409b800a06b403580010d0e0ea427f86f1050e211451090b72d7a2d7a035c0050d0e468c426871100d6026c280811f0276000414389f9053646e209dc0af0cce026c10e9428823f02bc333809b2852087400980af0cce026ca14843d0a0201ac00286872346212c38788490fbe06b48d5890f030604fc09d8227092e084c69c886f027a5c9cb1b855f0a1a0a5c0f4891909aa4f5c0e0409b823e01ac00280130d0e468c425870f035a026c46096fb1725026e00081ad028208041c9809b2b9a0afc4ca8144823f001400986872346212c38790e1092e21243ef821300d606b4000850b09e20a1c08f839313ed051600885c680d700141d48145002613fc000836d00620a1c0c9806a828b00040a2814f015e199ca1483670a02001414391ab026221c44f3414f8a021774002808f015e199ca148367002600148d5813110e205e4280843d2a6e06b40c1890f092e1a1c8d1884d0e2221243ef85e70d2a000416f973f1a7221bcb83856b075211741e48ecd05a2542a0a2c5010bba023c00240af835a1c0405740f3835a1c04280843d2c9e13bc0a08222800b001400940c385c20c2a053c2ef0069001627f800102e2000405383932e7e001462c8bbd14620e6c5b840a780025cfc33c94290346047a002c0012e7e0e4c00280c31762289c61f839b16c9001600084ff014e1b7c380973f0cf25a4c25181a301e654dc9d68441026a1a8434f917309820c0c00240f38002325c6ea8f9d05fa514c016814f09ea3d8c76786a11dfa2d6418a8202818700041c984ff2e7e10f44879537018601c4ad48144818713fc21e9537235605e40be89bf027604fc0988033121e00041c980a70dbe0d9c380973f0cf209a406181bf092e34e409e880f102e20643a6870f0e2214341e784d509b6135c8b981c101e60bdc181821f02b60a340cd8239005202544ef8281082e1c2c6a68e42837f293c1ef8bde818709a414b828b037e44840618a4f17be2e341d28d572b720d448a740c382620d9c24b85e91a720a9c4fa8a072bf61a3c1d2879b0f3a081c7c08e470fbe1c3cadc86030a1a030c6e7422fa6f60c720fdc12104a1072e0fd81ca845b26ac2e48c19024f13f4093422989ee1b62113c3970001088e1cc89d5005d041615f8104843b0e4c0004219a86e326a0f3ccc303cd017621780d900b9085622d8dee8213042400442138bd247220fcc2d527e606a418381f906fd07c6169978c83ab17ec318956506e20752073c0e728bd00b633c802c823f13fc325969302d2128c67640c383e200a4061811f02d907ee6db8f0504e638fa0fbc60d0c3205820f9c4e92b9907ae07c84b70301079e1cf802e83c719e4362869111d9052e0a7814b1b71077e00484dd0782084a0eac5a31911072e6db8f088373) (ReplayFast.packedGroup 6 0x1263188004806318d4002401d8026000400e950d0062274c1ca883b0f8600c400081412a1a274c55591bb23562a72018c00100620e8c024801d2a1a17fc27b8387216a4c54388870f07920f2c284850b03de0464063841900ca1ffc419909b2eba467c537406590a6213c3b040318062050401b80f2806300740188acf1582196c27b966f107e1c4402a801d070e0e8c22b83c8806300c41d180558002050400192e88063014c01889cf0026007453a9767072900c600e805300624dbc0354031803a4c7c1c2401d803a014c084401d838a000400e80550092004c0d682010d0e0e0c11583ad2eba00c442582970e1e05041698227006e01ec2d485af20e2142c146970c803b015400082d304020e8c0d681c50d0e004c1c1803106ea0a5c190806506ae00dc03d807f003a0216348819e803b4e5c11581dd03b6007403693cd21d231aa03fc175030a09da03dc4f523560512032c2d3223e0c1ca2981b902ea02fa02ac38301ed0126024807f00aa01940ff4055809201fc0d6810900ca08ac02a40658002012400292b9010e084c05989c8809300040248065042609ea032c0012a1a0152024c39103fe0e4402a800507460e444e68833107e426c388943d237201aa023c269020901164ad8294806737840424027874601ea002c013008a13f4bb48049008e001401987bf0cb62f7c90e802680930014023800306f60642022c013008e1efc0968005008a01240b58bb68093011402380050f7e01940f6804880cb011c3df80db0259012602387bf025a30fc8fd8baa808b014c023821d000a1efc32d812d008a0124970813680a754340004033825a011c3df8683000a196c2e4811f006601940818c38806700cc8d580050b86011c3df812d02822f348fd89aa808f011c0a08005070e04b49f2804502025d74422870d000a004c00082292a1a4bb2023c053025a001400984f7008e2f7cbae88450e1a1bbc98c8bcd0066039a023c00509ee04b40ab89b1136a31641168229074a20cc41e883f094e1c3c38883c9008e0f2a029c3870009011e0f78387106a142402392b10832031c0298793015104b65b58005025a4f941c38b5316be362c5bb412d800a0e1c5a18b8d0d0e0ea400984f70f16467c2c7812c823f00142e18f2b00663182083c1510991040e00288230e1a040c63a92191831040e410909b10461c340028ed922be48645f64101823e07fa054c1ef020e083c1088760804f301c5d54005833a001400081412a1a584c02a400583461a3c0ad8171000a0ecc3df812f03ce064c0a584f5000259d42f98251086e1bd442480a90f861f2c8dd881b0912040c0aa83ef02021a440cd85c50fde114c22c8183033e0f7404a8133026a0b5c1ed8027016e54ea097c1710346056c137868f07661bc442290b70fea040c09787cd030608c40e7412f825e0db41a7427f85a60c1a11ec499092e053a079c14101e503f69d786a9047a09f489e805f01fa1aa40678175276a4e7c000805701960d34038804b005e0bbc0cf40fd8d5208f413e8175279a050407e427d8d7a35b211ec23d276909ee1c3802e82a700d4218815281ef000c13a4049843a012426c80f684ef3d9c2cf8ed2847b1aec9a941e1856617ec238869f2ac905ae194816a833317fc0c8416b8cb60dbc38d415185ae0b5403b83d702ed04f67d581511e05012610e80488277039c59c412d908a1c34114404f85ae013a073c13d070e2e8c3448b9301ce24640968b9d172e2e8c2f9813d09ee0fc48e182c3173e21144fb870d25c61964572878d173104b65d186892c4a04f42de816a81cf2e8c09e80e7173a2e5c8bf84f7108a04ec0cc40e7827a0e1c5d18b930be61a2409e80e70ade2e6433082f881cf2e8c5c9813d01ce1a240968b9f07e22e5a096cba3172604f42f986db07de2e5c27b86ed058621244fb87cb038e04b421a928481cf2e8c0f483b701ce2e745d1813d287a211438685bd027605ae1148b9682770e1c09e40e7974607a41db8689172617cc09e8b9722a6211438680e70ade04ea073cba303d20edc3448b930be604f45cb9153108a1c34073813baec22e62073c5f90b9e19d4b519645272e5b52045c08b2571033e06784b72962034406c84b308e60a4c35082790021033ea58806f0246139425994b101a2036425b84730972035c07382f108a2033c13c823d005e05ac4fb837b0275039ea5880d701b21a9431a80e70d221aa425980d1096e11cc004845103c204c413b8d3316a509de09880cb01ae01b4a9b85ad02ea35240ed80aa83c309dc794816703c109de00980d701b218d413b84f7029509de06b80d902d222fa13ac21f005d0226044835c84e70924195420baab60974baa88f92da210bc10542718cf2076433686c284df056c167819c84cf1abc35180010d76099c27e803f001e084a135c3bb00e20532133c19f05e6131210cc6150c420b72002c00504310646002819083ff00140ff4115800a0452131c00523d9046e002811a84b3001419e412f800a04ba048c0050121094e002829e84a300141f941c3800a070a094c005025109360028cb884770014b4c4239800a34b211bc00519ad08ce002978084630014bb24227800a5872111c0052411087e00286fc843b001437c4213800a1bfa103c005073d08160028b468403001455941e7800a31ca0e2c00514ed))) (q (ReplayFast.packedGroup 6 0x5c080800105fa00ac0ba9038805714140ba8d468013000400b80210202006c17e80cf0d8e048c896801306ce0024019804302ea00aa021c4f109fa06f40c1878f050900ce106805c805741b41e090368043008400b800100360bf40809453008600ec34a819f09661a443638f031daa4ec40728fa702263e62010c0170002004c00d82fd020200ec69a8021008e093c86594a71afa02d487a4021806602e200dc01b0042040401d92488043006c021803b02020084a1f9557036a202a010c1010036010c000803b00420cdc8c6818b01b20b8440540218086000418586790d8e1b0c42b8691004206cc9d680e28043011c01d8017040e05cc015401b8086000401d801700360344b3e80608037010c000867900be057c01d801704aa1bec02381890242042c010801b11ce049c052405f800219e402f811f098d01861858255008e4adc11b405f802e017c08086c7020a43d202fc0430002005c02f86fb0185017e021800110ae004c33c8017020205641708691061623b412a8047025e021c7d0404b8ca607ea021c001002e0bdc329803b0202082402186d5273e0222021c001002e0bbc08086530412054c16982f70076010c92481a51f4213c41b384fd050a01a40768182808713c40008679002e0bbc080801302a60b4c10382f705ea194c01d8367279a4e7c030955715be11dc67e849709320a140a7806901d900ee00b80010076010c354803e8087005c025810109d200ec0218c5502fe119a021c167287e03f49cf81de807705a401d81010002005c05384e90026179c02583671afa31540bc817f02fa56e46f08e9d023e0354100832d096a0e44004844504e20c2c4b4867b0d4e1bb4240884504461c34021403b8076017c0a081a680bf00ec0e08101009604c400b8367068a04a4afd8207094e1e8c1e483cb06420a5c126817902fe3e240558165279a014201dc17f002604040a0803b09d201ca01dc017040e00042de8367045220f43a8813109ee057404a81010096058c0b293ad007609cc1a6805f013a0c2a01dd3cd020216f4114883f0e2201c49d980ef07920aac190803b0271012e0a0804b002e53cc34a800105be19e418182070456019c080835700e2514c36186c720de40bc7e7869102325abc0558ff1031e0682033c01729e6012c08094530d8e05a40be82070202004c033817f11dd019e6be8e71085e05fc035404b8966012c06781011f55012e00b84e100260504a238303096612dc0988367040e019c0258083013e0e040a88c2e80cf13dc27a8253027621c40bd404b9aaa055423940178096019c03a8017019a13a401b8000819b049433580df0d52013200bc1f700ea099c03a804b002e0c84033827b06da06fc05dc36d1e7209ec10280c1000208cc111917f1f12212442683bb0f861f7c3888217079a0a5cb58825d04be03fc04a85e1027613d424c94070a46115203ac067009607dc080945300ea3dac13d898f06da0ef41028f8912a6346203ac04b28a6019c34a80012b3209fc9cb82df02023b547b58d191e920794a8580e502823c0a033c06700ea012c091818b019602ec89681f70202514c0ba8009077e04e2033c0750096048c0c580cb275a4f34033912d002e09740fb8101008e030423f828b003901d69d6804b02464f340338001225a01d400b825d008e07dc06091292b3236aa03ac04b000219ac08080cf006a1b0c36387b3060d012e0fb8001041601d400081c9011607dc9d693cd0256062c8968067019604041198175019a012a095c00102560cdc88f81010069082e0b481c9839213a40808ca48393040426841bb89fa32c203ac04700e906deb3e8238836300041c88040830708f40c141a383621adc0ce4171ac26045208bc1a302e206b2020c137077500ae00081bb2c26007434893b30c7211fa014c8ed0032010424881ad2c1a290c20d83650616009c0db848f0056045c10a8f71045600a43b040878516125c004847f123e07240438aaa84030954adc41ff9ab6241a0fbc101005d024613a8035012258320f7c099005d044e08994d9081e13349914157840e447a037d12f080a01bc61740b58d4a09e2035c15700d602d41a6404783ee07bc08081ff008e00720ffc04703d107be1dc81ee83ef0d140f7c10100ad06be6588403035e096c11741e183c204d2002c219000907b6105800483c3078400240b18162001203cc079000903d607a8004808f17fc02340af815e00120eac1d50009074e0e9800483cf07dc00240198032001205ec0bd0009073eb508004832b065400240eb81d6001208ac1150009003e0078004839317fc12c41c788e20012005c00b000900360068004838b119400241bd8bfe12520dcc2e9000906c679d8004835b397400241a3856e00120cece2b000904460888004833707240024193a99a00120c8c4f3000906360de8004830717fc11d4171836200120b5c78d0009056e0c6800482af17fc9dc41558bfe39ba0a8c5ff1ce9018e0318004829732640024143828600120a2c4ab000904de0e3800482675594002412f8bfe092a096d5070009047e2ff92ee821347ac00241058bfe1faa081c579000904062ff821281ef15cc00240f38c4e0012073c6110009036e3068004817f17ec00240b38bf20012054c5d5000901fe2e7800480f7160c002406b8bfe12a2032c2b30009) (q (ReplayFast.packedGroup 6 0x2cc477840503ba043c00fc34900b6094a002c005003a081c001800902fe05f48bb810900e1007600180050962000488f8679000600240418107001d006e274820280330c2c124911e80230034271800b001a000419b800302f20432006c021001705a40014007800219e4a908002800b13a4001c00509fa000a002d0cb00070034008801b0016003400093ad000e00140048003231a035ca1f82490616194c03c813501ea0762001c00500160034000808b0032002400e83bb003601c400380231ade19e49e693ad0152098467b95d905f606a40d98235018e007c0b08003016605cc0b784050126013c0c084af0052036c446401fa7ce067426386a1043d007600d800b001a00040458019000a00241dd80710046004c06e93af287e068c277401b80160034000808b275a002400280d1273e028c00f8079001e05ac0db83ed0ca600e200cc00d000e002405f800b00ca05cc0ba8290801b002400680190002002cae6867900120014133801b026a10f42738653001e08e4201401b84ce001c004800b000a079c09b802b00e20eec91e814d031208e4025960c80330024006801b0032000200dc0090016001405f80eb035e071a00cc00b2b9a01c4172400b800a002c00c801b0002081c020800b000e007200dc00b000e006c00ec175046d006e00d800100160014069826305a6568c01e401b8002006400d8013003a009413380091afa09f401840258012066cab6401d8002002c00e820705a6001c11b826900360014ad994e306164e5c0128185065d0096002808f04da0d0a00ec0010016081cb09801c8037002c00c8001006e081a00cc0030017001c00092f1018209d4002800b0032099c2684019800a002c49394e31962181c003800125e2002418280190d3604440ea826a8033040c7a3400b8002001400493cd00160064068939f276a447c49981032c190066004800b279a001c00092f1000a006405f801b04ce447c499807f02060584b06943f2aae068a00dc009017e002c9e680010cf2001c00280bd01fa46349da81b90196260c147400b800e00049788032800f00142d485af000e002c00d89270376099200dc00b0136002c003801b000a00240178207044a0b4c012803b008300dc201403b8b5e16a4004828903a206b2017c00b0b5e00240178289015d00be00380052491002e00385b50b5e00240ca81370016091c015c005077601c4aed400b801216d42d78001000e006c0028cb1124e090412280c500160cdc01d81ec804b1ae408180ac803300141dd80c10101001e00d85af0b52001400493cd000205cc0ba8007005e0094060820700fa003c0d5807100324634a1f8091223d006633c80090032051407b893303360122012c007005e00140ba8173279a088400e8d15019235440e580451ee224940a38d4e800f002400d8005004a05d40b9816f279a16d42d7822b032a04dc4008071000e091c121823f2bb23dc473d811d055a1de4392802b042a05b471781471c8100ae00493b50d72036409940078012006c00280250b6a16bc0ca813700e24f34400817502e605bc000800f0056001c0cd803b8d7204ca003c5b50b5e001406280068057463496e4025804a0004015803b231a027488f403b801207140e9955706bd00ae00485b50b5e0004121823f038a074caab80a7061500960008025040e16bc004822504420b4c9e680c9025a074c4d14025801200948c681d2804b00249e680bc803716d40048025003600ac001803a807b07f415e403b804a00049748033818209d2017c0d1256d00ae029813700e10096002821f0002009401584d103e2015a015c5b50012014c020402586aa0eec10b82068037087c002800303dd001600d80090002001417e84fd001d0016a29801b09ce0024012800d000246ac007830305ee03e425984bb006e021410381b1015204dc0c4923d01c2534c0cb82dd000a039c3634025812e52b4091912d0002006c0048079001e0c0c17b80f90976021401b93ad0056081c20280a901c2065a00dc01b295a514c01080250312432c000801b0012003c75a80a92a1a091c1dd80bf026e0c740f04025803646aca8140218012003200dd0cb0036009400080fb0662008400180f902160624015830305ee07340cf83bb0d22439416c4021804a000419883030012000c03180210662086c13c402b800200240b8402582460004004912d019e01e4007830300c600860e684ef1aea00942d385ad0321006e0b9803d00020024198830305fa0c940099453039a13bc1298079030e0d842da81350afe081c0e786912991005e96785e108d2075c13040098036000400b816902ea002400192e9033205cc6ad93cd00ae07e408d823300a219f4145847f004e07a407881c280370024000801702d205d400192e90332356c896811b0466048c256809909e20f9c11140178012356c00b801b00ad005e00480031ab600bc0098001002e13c40f9823302360f9c02c836d0892081407f8329036602ea00dc04700a9005e0048003009a005c00480030036020c6ad8ca5096e13b41498745185d006e0048003001207fa00bc009002e356c09e802e802f000c004c01b004200240008679002e040417e80cf0d861a44363945300264ec409180170202000417e86c7006600ec34a802b21023bc4793908701ca044a015c123225a) (ReplayFast.packedGroup 4 0x205040014001800605a4002800300220034000800902fe13a4276800b000e013425b84e1029602c40ad819b197d001e00580050006001c00984ed09d205fc04180e9001a000433c8009040e0c0c050813700e2003c6ba80171d29003e0018005000e000400694f3005a020c050817f0d4202e2005c0050006001c00984ed09d2020c006800100123a749c995a1001e01b409b82f700e20214101806f03b64fcc0f54007800600140748011001a000433c8009027e05a40bf817d02f213a42768013000e081c08a82f7060653cc0548071010a095c070818102ee02dc0ee83e302b6007a003c00309da13a40b480050012013400784b703250016001817902fa05fc0b48001001a001419a8011001204fc47784ed000e1aa413e803f002a0524007924500e2063408b4005801a0024002800b003200d4079960c8033000400c81568017000c0be80050016004c010801d000600440068009004e008c0a1808d01aa006a011c003000a002c00e802700420034000960d0616447c103825509d245da010c17f0005007600680010012007403d81f52c1a0c2a00ec00d0002002447680f703c500160018169003a004c00181790012081c1268001000a020c6f082390ca601dc09a9245026e0c3403883bb247a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38277 : (runProg 6 (evenMask 217) (s38277,get4 s38277 0) p38277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h79 h91 h96 h106 h109 h111
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s38277 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,Z7645,(R u1 Z4 1)⟩,⟨(R u68 Z1012 68),Z5110,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1814 u103 103),(R Z5687 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2878,Z6835,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z202 65),Z4181,(R Z7822 u64 64),(R u65 Z202 65)⟩,⟨Z1162,(R Z5228 u112 112),Z1162,Z1162⟩,⟨Z1981,Z5855,Z1981,Z1981⟩,⟨(R u57 Z3002 57),Z7058,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z503,(R (R Z4366 u91 91) u127 127),Z503,Z503⟩,⟨Z1329,Z5359,Z1329,Z1329⟩,⟨(R u109 Z2382 109),Z6258,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u127 127),(R Z7303 u16 16),(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R (R Z3315 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4670 u112 112) u127 127),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1513 32),(R (R Z5498 u91 91) u127 127),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2709,Z6570,Z2709,Z2709⟩,⟨Z3566,(R Z7455 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,Z7688,(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z5144 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),(R (R Z5721 u103 103) u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2900,Z6872,Z2900,Z2900⟩⟩,⟨⟨(R Z275 u78 78),Z4230,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1191 32),(R (R Z5261 u103 103) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2072,Z5958,Z2072,Z2072⟩,⟨Z3084,Z7112,Z3084,Z3084⟩⟩,⟨⟨(R u68 Z581 68),Z4408,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,(R Z5398 u112 112),Z1394,Z1394⟩,⟨Z2575,(R (R Z6346 u16 16) u64 64),Z2575,Z2575⟩,⟨Z3373,Z7366,Z3373,Z3373⟩⟩,⟨⟨Z885,Z4698,Z885,Z885⟩,⟨(R (R Z1552 u78 78) u96 96),Z5530,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u53 Z2736 53),(R Z6698 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3613,(R (R Z7478 u16 16) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,Z7733,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,Z5180,Z1105,Z1105⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5751 u103 103) u127 127),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2920 57),Z6923,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4290,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1231,(R (R Z5297 u112 112) u127 127),Z1231,Z1231⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6030,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z3100,(R Z7169 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R (R Z4520 u103 103) u107 107),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5426 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2639,Z6422,Z2639,Z2639⟩,⟨Z3428,(R Z7417 u16 16),Z3428,Z3428⟩⟩,⟨⟨Z926,(R Z4732 u127 127),Z926,Z926⟩,⟨(R u32 Z1611 32),(R Z5567 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2757 53),Z6768,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3672,Z7516,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4142,(R Z7765 u64 64),(R u68 Z163 68)⟩,⟨Z1125,Z5202,Z1125,Z1125⟩,⟨Z1954,(R Z5839 u112 112),Z1954,Z1954⟩,⟨(R u57 Z2951 57),(R Z6991 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4323 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z5325 u91 91),Z1299,Z1299⟩,⟨(R u106 Z2282 106),(R Z6174 u16 16),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3200,Z7238,Z3200,Z3200⟩⟩,⟨⟨(R (R u14 Z678 14) u16 16),(R (R Z4596 u107 107) u112 112),(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨(R Z1497 u125 125),(R (R Z5461 u91 91) u103 103),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2668,Z6494,Z2668,Z2668⟩,⟨Z3498,(R Z7437 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z973 4),Z5086,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1738 u42 42),Z5584,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2789 117),Z6796,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3758,Z7580,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,Z7652,(R u1 Z14 1)⟩,⟨Z1018,(R Z5127 u103 103),Z1018,Z1018⟩,⟨Z1818,(R Z5691 u112 112),Z1818,Z1818⟩,⟨(R Z2883 u64 64),Z6841,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4186 u127 127),(R Z7839 u64 64),(R u65 Z212 65)⟩,⟨Z1173,Z5232,Z1173,Z1173⟩,⟨(R Z1998 u47 47),(R Z5859 u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3012 57),(R Z7071 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z517,Z4376,Z517,Z517⟩,⟨Z1337,(R (R Z5364 u103 103) u107 107),Z1337,Z1337⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z6294 u16 16),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨Z3325,Z7334,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z752 79),Z4674,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u14 Z1517 14),(R Z5503 u91 91),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2715,Z6602,Z2715,Z2715⟩,⟨Z3575,(R (R Z7460 u16 16) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3862,(R Z7696 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,(R (R Z5158 u107 107) u112 112),Z1070,Z1070⟩,⟨(R u68 Z1859 68),(R (R Z5732 u103 103) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2904,(R Z6886 u16 16),Z2904,Z2904⟩⟩,⟨⟨Z281,Z4240,Z281,Z281⟩,⟨(R u32 Z1200 32),(R Z5266 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2081 u103 103) u112 112),Z5974,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z3088,Z7126,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z589 68),Z4416,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1401 32),(R (R Z5402 u112 112) u127 127),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2585,Z6362,Z2585,Z2585⟩,⟨Z3385,(R Z7394 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z895,(R Z4705 u127 127),Z895,Z895⟩,⟨(R u32 Z1557 32),(R Z5537 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u117 Z2741 117),Z6719,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3617,(R Z7484 u16 16),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3884,Z7737,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R Z5186 u127 127),Z1113,Z1113⟩,⟨Z1931,(R (R Z5799 u107 107) u112 112),Z1931,Z1931⟩,⟨(R u57 Z2929 57),(R Z6940 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4298,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,Z5308,Z1235,Z1235⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6054,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z3104,(R Z7191 u16 16),Z3104,Z3104⟩⟩,⟨⟨(R u14 Z658 14),(R Z4530 u103 103),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1469,(R (R Z5430 u91 91) u127 127),Z1469,Z1469⟩,⟨Z2648,(R Z6446 u64 64),Z2648,Z2648⟩,⟨Z3446,(R (R Z7422 u16 16) u64 64),Z3446,Z3446⟩⟩,⟨⟨Z940,(R Z5064 u107 107),Z940,Z940⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5571 u112 112) u127 127),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u53 Z2761 53),(R Z6781 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3683,Z7525,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4154 u107 107),(R Z7781 u64 64),(R u68 Z167 68)⟩,⟨Z1129,(R Z5208 u91 91),Z1129,Z1129⟩,⟨Z1963,(R Z5843 u112 112),Z1963,Z1963⟩,⟨(R u121 Z2974 121),Z7004,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4342 u91 91) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1310,(R Z5331 u107 107),Z1310,Z1310⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6190,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R Z3208 u125 125),Z7260,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4650 u112 112),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u32 Z1501 32),(R (R Z5476 u91 91) u107 107),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2678,Z6506,Z2678,Z2678⟩,⟨Z3505,(R Z7442 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5093 u91 91) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z1752 106),(R (R Z5656 u103 103) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2809 53),Z6806,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3762,(R Z7596 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,Z7656,(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z5133,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),Z5700,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2892,Z6846,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z219 65),(R Z4194 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1179,(R Z5249 u107 107),Z1179,Z1179⟩,⟨Z2030,(R Z5865 u127 127),Z2030,Z2030⟩,⟨(R u121 Z3027 121),(R Z7076 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4394 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1343,(R Z5371 u103 103),Z1343,Z1343⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6310 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3339,Z7349,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),Z4683,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1531,(R (R Z5508 u91 91) u127 127),Z1531,Z1531⟩,⟨(R u53 Z2722 53),Z6622,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3585,(R Z7468 u16 16),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,Z7710,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R Z5164 u107 107) u127 127),Z1088,Z1088⟩,⟨(R u68 Z1864 68),(R (R Z5736 u103 103) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2908,(R Z6900 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z306 u15 15),(R Z4252 u127 127),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1211,(R Z5282 u107 107),Z1211,Z1211⟩,⟨(R u106 Z2174 106),Z5986,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3092,Z7133,Z3092,Z3092⟩⟩,⟨⟨Z599,(R Z4486 u112 112),Z599,Z599⟩,⟨(R u32 Z1413 32),Z5412,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2608,Z6386,Z2608,Z2608⟩,⟨Z3412,(R Z7401 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z903,(R Z4717 u127 127),Z903,Z903⟩,⟨Z1564,(R (R Z5541 u103 103) u127 127),Z1564,Z1564⟩,⟨(R u117 Z2747 117),Z6734,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3629,Z7492,Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4122,Z7743,(R u4 Z152 4)⟩,⟨Z1117,Z5190,Z1117,Z1117⟩,⟨Z1942,(R Z5804 u107 107),Z1942,Z1942⟩,⟨(R u121 Z2936 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4306,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),(R Z5312 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2210 u47 47),Z6094,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3158,(R Z7197 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z662 14),(R Z4537 u103 103),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1473,(R Z5448 u91 91),Z1473,Z1473⟩,⟨Z2659,Z6458,Z2659,Z2659⟩,⟨Z3456,(R Z7427 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z950,Z5071,Z950,Z950⟩,⟨Z1659,(R Z5576 u127 127),Z1659,Z1659⟩,⟨(R u117 Z2781 117),(R Z6785 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3692,(R Z7556 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4168,(R Z7793 u64 64),(R u68 Z171 68)⟩,⟨Z1141,(R (R Z5215 u91 91) u112 112),Z1141,Z1141⟩,⟨Z1969,(R Z5847 u112 112),Z1969,Z1969⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7021 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4350 u91 91),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1316,Z5337,Z1316,Z1316⟩,⟨Z2348,Z6206,Z2348,Z2348⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7282 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4656 u112 112),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1505,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1505,Z1505⟩,⟨Z2694,Z6526,Z2694,Z2694⟩,⟨Z3534,(R Z7446 u16 16),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z989 4),(R Z5099 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1773,(R Z5661 u103 103),Z1773,Z1773⟩,⟨(R u53 Z2819 53),Z6823,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3780,(R Z7604 u64 64),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R Z7677 u64 64),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R Z5137 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),(R Z5704 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2896,Z6852,Z2896,Z2896⟩⟩,⟨⟨Z251,Z4206,Z251,Z251⟩,⟨(R u32 Z1184 32),Z5255,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2044,(R Z5870 u127 127),Z2044,Z2044⟩,⟨(R Z3073 u64 64),(R (R Z7081 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4402,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,(R Z5387 u107 107),Z1358,Z1358⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6326 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,Z7358,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),(R Z4692 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5526,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u53 Z2728 53),(R Z6669 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3593,(R (R Z7473 u16 16) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7726 u64 64),Z88⟩,⟨Z1100,(R Z5175 u112 112),Z1100,Z1100⟩,⟨(R u53 Z1887 53),(R Z5743 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2914 57),(R Z6916 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4266,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1221,(R Z5293 u112 112),Z1221,Z1221⟩,⟨(R u106 Z2178 106),Z6010,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3096,Z7141,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z637 79),Z4502,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5419 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2613,Z6406,Z2613,Z2613⟩,⟨Z3420,(R (R Z7410 u16 16) u64 64),Z3420,Z3420⟩⟩,⟨⟨Z914,(R Z4725 u127 127),Z914,Z914⟩,⟨(R u79 Z1593 79),(R Z5556 u107 107),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2753,(R Z6747 u64 64),Z2753,Z2753⟩,⟨Z3647,Z7503,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4130 u91 91),Z7755,(R u68 Z159 68)⟩,⟨Z1121,Z5196,Z1121,Z1121⟩,⟨Z1948,(R (R Z5813 u107 107) u127 127),Z1948,Z1948⟩,⟨Z2946,Z6972,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z378 68),(R Z4312 u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R Z5318 u91 91) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6138,Z2248,Z2248⟩,⟨(R Z3182 u64 64),Z7220,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4546 u103 103),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1479,(R (R Z5453 u91 91) u127 127),Z1479,Z1479⟩,⟨Z2663,Z6478,Z2663,Z2663⟩,⟨Z3491,(R Z7432 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R Z967 u91 91),(R Z5077 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u65 Z1698 65),(R Z5580 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2785 117),(R Z6789 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3729,Z7569,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4174,(R Z7807 u64 64),(R u1 Z176 1)⟩,⟨Z1157,(R (R Z5221 u91 91) u127 127),Z1157,Z1157⟩,⟨Z1973,(R (R Z5851 u112 112) u127 127),Z1973,Z1973⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7038 u16 16),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4360 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1322,(R Z5354 u107 107),Z1322,Z1322⟩,⟨(R u14 Z2368 14),(R Z6230 u64 64),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3311 u112 112) u127 127),(R Z7297 u16 16),(R (R Z3311 u112 112) u127 127),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4662 u112 112),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1509,(R (R Z5491 u91 91) u112 112),Z1509,Z1509⟩,⟨Z2703,Z6538,Z2703,Z2703⟩,⟨Z3545,(R Z7451 u16 16),Z3545,Z3545⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5104 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1787,(R Z5676 u107 107),Z1787,Z1787⟩,⟨(R u117 Z2833 117),Z6830,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3789,Z7641,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,Z7646,(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),Z5111,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1815 u107 107),(R Z5688 u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2880 u64 64),Z6837,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4182,Z7825,(R u65 Z206 65)⟩,⟨Z1163,Z5229,Z1163,Z1163⟩,⟨Z1984,(R Z5856 u127 127),Z1984,Z1984⟩,⟨(R u57 Z3003 57),(R Z7067 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z509,(R (R Z4367 u91 91) u127 127),Z509,Z509⟩,⟨Z1331,Z5360,Z1331,Z1331⟩,⟨(R u106 Z2391 106),Z6262,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7306 u16 16) u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4671 u112 112) u127 127),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5499 u91 91),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2710,Z6594,Z2710,Z2710⟩,⟨Z3568,(R Z7456 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z7691,(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R Z5145 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),(R (R Z5722 u103 103) u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2901,(R Z6873 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R Z276 u78 78),Z4234,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1193 32),(R Z5263 u103 103),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5962,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z3085,(R Z7117 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u68 Z583 68),Z4410,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1395 32),(R Z5399 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2576,Z6350,Z2576,Z2576⟩,⟨Z3375,(R Z7369 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z887,Z4701,Z887,Z887⟩,⟨Z1553,(R Z5531 u127 127),Z1553,Z1553⟩,⟨(R u117 Z2737 117),(R Z6710 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3614,(R Z7479 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,Z7734,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,Z5181,Z1107,Z1107⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5752 u103 103) u127 127),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2922 57),(R Z6934 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4291,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1232 u96 96),(R Z5302 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6034,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z3101,(R Z7172 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4525 u103 103) u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1446 u96 96),(R Z5427 u91 91),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2645,Z6426,Z2645,Z2645⟩,⟨Z3430,(R Z7418 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z932,Z5059,Z932,Z932⟩,⟨(R u32 Z1617 32),(R Z5568 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2758 53),Z6769,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3675,Z7520,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4143,(R Z7768 u64 64),(R u68 Z164 68)⟩,⟨Z1126,Z5203,Z1126,Z1126⟩,⟨Z1957,(R Z5840 u112 112),Z1957,Z1957⟩,⟨(R u57 Z2953 57),Z6992,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4324 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R (R Z5326 u91 91) u127 127),Z1302,Z1302⟩,⟨(R u106 Z2284 106),Z6178,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3205 u125 125),(R Z7247 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4601 u107 107),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1498 u125 125),(R (R Z5462 u91 91) u103 103),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2671,Z6498,Z2671,Z2671⟩,⟨Z3500,(R Z7438 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z976 4),(R Z5087 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z1740 106),(R Z5585 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2806,Z6798,Z2806,Z2806⟩,⟨Z3759,Z7586,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z7653,(R u1 Z15 1)⟩,⟨Z1023,(R Z5129 u107 107),Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R (R Z5692 u112 112) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2885 u64 64),Z6842,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4188 u127 127),(R Z7842 u64 64),(R u65 Z213 65)⟩,⟨Z1176,Z5233,Z1176,Z1176⟩,⟨(R Z2001 u47 47),(R Z5861 u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3013 57),(R Z7072 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4378 u103 103),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1338,(R (R Z5366 u103 103) u112 112),Z1338,Z1338⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),(R Z6298 u16 16),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨Z3327,Z7337,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4676,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1518,(R Z5504 u91 91),Z1518,Z1518⟩,⟨Z2716,Z6606,Z2716,Z2716⟩,⟨Z3577,(R Z7462 u16 16),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3863,Z7700,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R Z5159 u107 107),Z1076,Z1076⟩,⟨(R u68 Z1860 68),(R (R Z5733 u103 103) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2905,Z6888,Z2905,Z2905⟩⟩,⟨⟨Z291,Z4246,Z291,Z291⟩,⟨(R u32 Z1202 32),(R (R Z5267 u103 103) u127 127),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2082 u112 112),Z5978,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3089,(R Z7127 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u68 Z590 68),(R Z4418 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1405 32),(R Z5407 u127 127),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2599,Z6366,Z2599,Z2599⟩,⟨Z3386,(R Z7397 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z897,(R Z4706 u127 127),Z897,Z897⟩,⟨(R u32 Z1558 32),(R Z5538 u103 103),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u117 Z2742 117),Z6721,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3618,(R (R Z7485 u16 16) u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3885,Z7739,(R u4 Z144 4)⟩,⟨Z1114,Z5187,Z1114,Z1114⟩,⟨Z1935,(R (R Z5800 u107 107) u112 112),Z1935,Z1935⟩,⟨(R u121 Z2930 121),(R Z6941 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4302,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R Z5309 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,Z6058,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7192 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4533 u103 103),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1470,(R (R Z5443 u91 91) u103 103),Z1470,Z1470⟩,⟨Z2649,Z6450,Z2649,Z2649⟩,⟨Z3451,(R Z7423 u16 16),Z3451,Z3451⟩⟩,⟨⟨Z941,(R Z5066 u112 112),Z941,Z941⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5572,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u53 Z2762 53),(R Z6782 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3684,(R Z7530 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4155 u107 107),Z7783,(R u68 Z168 68)⟩,⟨Z1134,(R Z5210 u91 91),Z1134,Z1134⟩,⟨Z1965,(R Z5844 u112 112),Z1965,Z1965⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7005,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4344 u91 91) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1311,(R Z5333 u112 112),Z1311,Z1311⟩,⟨(R u109 Z2330 109),Z6194,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3209 u125 125),Z7261,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4652 u112 112),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1502 32),(R (R Z5477 u91 91) u107 107),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2679,Z6510,Z2679,Z2679⟩,⟨Z3527,(R (R Z7443 u16 16) u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5095 u91 91) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z1755 106),(R Z5657 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2810 53),Z6809,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3763,Z7597,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R Z7659 u64 64),(R u65 Z22 65)⟩,⟨(R u53 Z1041 53),Z5134,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),(R Z5701 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2893,(R Z6847 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z225,(R Z4196 u91 91),Z225,Z225⟩,⟨Z1180,(R Z5251 u112 112),Z1180,Z1180⟩,⟨Z2032,(R Z5867 u127 127),Z2032,Z2032⟩,⟨(R (R (R Z3050 u91 91) u107 107) u127 127),(R Z7077 u16 16),(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R (R Z3050 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4396 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1346,(R (R Z5372 u103 103) u127 127),Z1346,Z1346⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6314 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3341,(R Z7352 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),Z4686,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1533,(R Z5521 u103 103),Z1533,Z1533⟩,⟨(R u53 Z2724 53),(R Z6626 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3586,(R Z7469 u16 16),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R Z7711 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R Z5172 u112 112),Z1090,Z1090⟩,⟨Z1865,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1865,Z1865⟩,⟨Z2909,(R Z6902 u16 16),Z2909,Z2909⟩⟩,⟨⟨(R Z307 u15 15),(R Z4254 u91 91),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1212,(R Z5283 u107 107),Z1212,Z1212⟩,⟨(R u106 Z2175 106),Z5998,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3093,(R Z7136 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u14 Z605 14),Z4490,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1418,(R Z5414 u127 127),Z1418,Z1418⟩,⟨Z2609,Z6394,Z2609,Z2609⟩,⟨Z3413,(R Z7402 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z908,(R Z4718 u127 127),Z908,Z908⟩,⟨Z1566,(R (R Z5552 u107 107) u112 112),Z1566,Z1566⟩,⟨(R u117 Z2748 117),Z6737,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3635,(R Z7500 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4123,(R Z7747 u64 64),(R u4 Z153 4)⟩,⟨Z1118,(R Z5191 u127 127),Z1118,Z1118⟩,⟨Z1945,(R Z5807 u107 107),Z1945,Z1945⟩,⟨(R u121 Z2938 121),(R Z6958 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4309 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R Z5313 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u47 47),(R Z6098 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3179 u64 64),(R Z7198 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4538 u103 103),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1474,(R Z5450 u91 91),Z1474,Z1474⟩,⟨Z2660,Z6462,Z2660,Z2660⟩,⟨Z3458,(R Z7428 u16 16),Z3458,Z3458⟩⟩,⟨⟨Z956,(R Z5072 u127 127),Z956,Z956⟩,⟨(R u1 Z1663 1),Z5577,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2782 117),(R Z6786 u16 16),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3696,(R Z7566 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4169,(R Z7796 u64 64),(R u68 Z172 68)⟩,⟨Z1146,(R Z5218 u91 91),Z1146,Z1146⟩,⟨Z1970,(R Z5848 u112 112),Z1970,Z1970⟩,⟨(R u121 Z2979 121),(R Z7026 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z440,(R Z4352 u91 91),Z440,Z440⟩,⟨Z1317,Z5338,Z1317,Z1317⟩,⟨Z2362,Z6210,Z2362,Z2362⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7294 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4657 u112 112),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u14 Z1506 14),(R (R Z5488 u91 91) u112 112),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2697,(R Z6530 u64 64),Z2697,Z2697⟩,⟨Z3536,(R Z7447 u16 16),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z990 4),(R Z5100 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1776,(R (R Z5662 u103 103) u127 127),Z1776,Z1776⟩,⟨(R u53 Z2820 53),Z6825,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3784,(R Z7611 u64 64),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7681 u64 64),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R (R Z5139 u103 103) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R Z5706 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2897,(R Z6855 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z257,(R Z4210 u103 103),Z257,Z257⟩,⟨Z1186,Z5256,Z1186,Z1186⟩,⟨Z2053,(R Z5871 u127 127),Z2053,Z2053⟩,⟨(R Z3074 u64 64),Z7095,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4404,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,(R Z5388 u107 107),Z1363,Z1363⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6330 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,(R Z7361 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z859,Z4693,Z859,Z859⟩,⟨(R Z1548 u96 96),Z5527,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u53 Z2729 53),(R Z6670 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3594,(R Z7474 u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,Z7728,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R Z5176 u112 112),Z1101,Z1101⟩,⟨(R u117 Z1903 117),(R Z5747 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2916 57),(R Z6917 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,Z4267,Z334,Z334⟩,⟨Z1224,(R Z5294 u112 112),Z1224,Z1224⟩,⟨(R u106 Z2180 106),Z6014,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3097,(R Z7144 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z4506,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5420 u91 91) u103 103),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2623,Z6410,Z2623,Z2623⟩,⟨Z3422,(R Z7412 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z915,(R Z4726 u127 127),Z915,Z915⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5557 u107 107),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u53 Z2754 53),Z6753,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3649,Z7504,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4134,Z7757,(R u68 Z160 68)⟩,⟨Z1122,(R Z5197 u103 103),Z1122,Z1122⟩,⟨Z1949,(R (R Z5815 u107 107) u127 127),Z1949,Z1949⟩,⟨(R u57 Z2947 57),Z6973,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4314 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R (R Z5320 u91 91) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,Z6162,Z2249,Z2249⟩,⟨Z3183,(R Z7226 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R u14 Z673 14) u16 16),(R (R Z4550 u103 103) u127 127),(R (R u14 Z673 14) u16 16),(R (R u14 Z673 14) u16 16)⟩,⟨Z1487,(R (R (R Z5455 u91 91) u103 103) u107 107),Z1487,Z1487⟩,⟨Z2665,Z6486,Z2665,Z2665⟩,⟨Z3493,(R (R Z7433 u16 16) u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z968 u91 91),(R Z5079 u107 107),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1706 u105 105),Z5581,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u117 Z2786 117),(R Z6791 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3732,Z7576,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4175,(R Z7814 u64 64),(R u1 Z180 1)⟩,⟨Z1158,Z5223,Z1158,Z1158⟩,⟨Z1974,(R (R Z5852 u112 112) u127 127),Z1974,Z1974⟩,⟨Z2999,Z7044,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z482 106),(R Z4362 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1325,(R Z5356 u112 112),Z1325,Z1325⟩,⟨(R (R Z2369 u42 42) u45 45),(R Z6234 u16 16),(R (R Z2369 u42 42) u45 45),(R (R Z2369 u42 42) u45 45)⟩,⟨(R (R Z3312 u96 96) u127 127),(R Z7298 u16 16),(R (R Z3312 u96 96) u127 127),(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4664 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u14 Z1510 14),(R (R Z5492 u91 91) u112 112),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2704,Z6542,Z2704,Z2704⟩,⟨Z3550,(R (R Z7452 u16 16) u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5106 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1788,(R Z5677 u107 107),Z1788,Z1788⟩,⟨(R u117 Z2836 117),Z6832,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3792,(R Z7642 u64 64),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3803,Z7648,(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5113,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5689 u112 112),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R Z2881 u64 64),(R Z6838 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4183,Z7833,(R u65 Z207 65)⟩,⟨Z1164,Z5230,Z1164,Z1164⟩,⟨Z1987,Z5857,Z1987,Z1987⟩,⟨(R u57 Z3010 57),(R Z7069 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4368 u91 91) u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1335,Z5361,Z1335,Z1335⟩,⟨Z2465,Z6286,Z2465,Z2465⟩,⟨Z3317,Z7320,Z3317,Z3317⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4672 u112 112) u127 127),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1515 32),(R Z5500 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2713,(R Z6597 u64 64),Z2713,Z2713⟩,⟨Z3570,(R Z7457 u16 16),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,Z7693,(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z5146 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R (R Z5723 u103 103) u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2902,(R Z6880 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R Z279 u78 78),Z4236,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1196 32),(R Z5264 u103 103),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5966,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3086,Z7119,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z586 68),Z4412,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1398,(R Z5400 u112 112),Z1398,Z1398⟩,⟨Z2581,Z6354,Z2581,Z2581⟩,⟨Z3382,Z7384,Z3382,Z3382⟩⟩,⟨⟨Z888,Z4702,Z888,Z888⟩,⟨(R u32 Z1554 32),(R (R Z5533 u103 103) u107 107),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u117 Z2738 117),(R Z6716 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3615,(R Z7481 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,Z7735,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R Z5182 u127 127),Z1108,Z1108⟩,⟨Z1924,(R (R Z5797 u107 107) u112 112),Z1924,Z1924⟩,⟨(R u57 Z2926 57),(R Z6936 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4293,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1233 u96 96),Z5303,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6038,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z3102,(R Z7189 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4526 u103 103) u112 112),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1447,(R Z5428 u91 91),Z1447,Z1447⟩,⟨Z2646,Z6430,Z2646,Z2646⟩,⟨Z3443,(R Z7419 u16 16),Z3443,Z3443⟩⟩,⟨⟨Z935,Z5061,Z935,Z935⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5569 u112 112),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u53 Z2759 53),(R Z6778 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3677,(R Z7521 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4146 u103 103),Z7772,(R u68 Z165 68)⟩,⟨Z1127,Z5205,Z1127,Z1127⟩,⟨Z1959,(R Z5841 u112 112),Z1959,Z1959⟩,⟨(R u57 Z2955 57),Z6995,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4326 u91 91) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,Z5328,Z1305,Z1305⟩,⟨(R (R Z2293 u107 107) u112 112),Z6182,(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨(R Z3206 u125 125),Z7248,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4606 u107 107),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1499 u125 125),(R (R (R Z5463 u91 91) u103 103) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2672,Z6502,Z2672,Z2672⟩,⟨Z3501,(R Z7439 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z978 4),(R Z5090 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1743 106),(R Z5586 u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2807 53),Z6800,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3760,(R Z7587 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z7654,(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R Z5131 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R Z5697 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2890,Z6843,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z214 65),Z4190,(R Z7851 u64 64),(R u65 Z214 65)⟩,⟨Z1177,(R Z5234 u127 127),Z1177,Z1177⟩,⟨(R Z2002 u47 47),(R Z5862 u127 127),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z3014 57),(R Z7073 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,(R Z4380 u103 103),Z546,Z546⟩,⟨Z1339,(R Z5369 u103 103),Z1339,Z1339⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R Z6302 u16 16),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3331,(R Z7342 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z811,Z4678,Z811,Z811⟩,⟨(R u14 Z1519 14),(R (R Z5505 u91 91) u127 127),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2718,Z6610,Z2718,Z2718⟩,⟨Z3579,(R Z7464 u16 16),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3864,Z7701,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,(R Z5161 u107 107),Z1082,Z1082⟩,⟨(R u68 Z1862 68),(R (R Z5734 u103 103) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2906,Z6889,Z2906,Z2906⟩⟩,⟨⟨(R Z302 u15 15),Z4248,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1205,(R (R Z5278 u107 107) u112 112),Z1205,Z1205⟩,⟨(R u57 Z2099 57),Z5981,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3090,Z7128,Z3090,Z3090⟩⟩,⟨⟨(R u68 Z592 68),(R Z4420 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1406 32),Z5408,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2602,Z6370,Z2602,Z2602⟩,⟨Z3388,(R Z7399 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z899,(R Z4708 u127 127),Z899,Z899⟩,⟨(R u32 Z1560 32),(R Z5539 u103 103),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u117 Z2744 117),Z6722,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3619,(R (R Z7488 u16 16) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3886,(R Z7740 u64 64),(R u4 Z149 4)⟩,⟨Z1115,Z5188,Z1115,Z1115⟩,⟨Z1937,(R (R (R Z5801 u107 107) u112 112) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2932 121),(R Z6942 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4303,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z5310,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7193 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4534 u103 103),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1471,(R (R Z5445 u91 91) u107 107),Z1471,Z1471⟩,⟨Z2657,Z6453,Z2657,Z2657⟩,⟨Z3452,(R Z7424 u16 16),Z3452,Z3452⟩⟩,⟨⟨Z942,Z5067,Z942,Z942⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5573,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u53 Z2763 53),(R Z6783 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3686,Z7537,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4162 u112 112),(R Z7786 u64 64),(R u68 Z169 68)⟩,⟨Z1135,(R (R Z5211 u91 91) u103 103),Z1135,Z1135⟩,⟨Z1966,(R Z5845 u112 112),Z1966,Z1966⟩,⟨(R u121 Z2976 121),(R Z7008 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4346 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1313,Z5335,Z1313,Z1313⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6198,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7264 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4653 u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z5478 u91 91) u107 107),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2692,Z6514,Z2692,Z2692⟩,⟨Z3530,(R Z7444 u16 16),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z986 4),(R Z5096 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,(R Z5659 u103 103),Z1761,Z1761⟩,⟨(R u53 Z2817 53),Z6819,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3764,Z7600,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7666 u64 64),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),Z5135,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),Z5702,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2894,Z6850,Z2894,Z2894⟩⟩,⟨⟨Z228,Z4198,Z228,Z228⟩,⟨Z1181,Z5252,Z1181,Z1181⟩,⟨Z2033,(R Z5868 u127 127),Z2033,Z2033⟩,⟨Z3052,(R Z7078 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1347,(R (R Z5383 u107 107) u112 112),Z1347,Z1347⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6318 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3351,Z7353,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R Z4690 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1535,(R Z5523 u107 107),Z1535,Z1535⟩,⟨(R u53 Z2725 53),(R Z6650 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3589,(R Z7470 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,Z7712,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z5173 u112 112),Z1093,Z1093⟩,⟨Z1871,(R Z5739 u103 103),Z1871,Z1871⟩,⟨Z2910,Z6907,Z2910,Z2910⟩⟩,⟨⟨(R u79 Z315 79),Z4258,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1215,(R (R Z5284 u107 107) u127 127),Z1215,Z1215⟩,⟨(R u106 Z2176 106),Z6002,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3094,Z7139,Z3094,Z3094⟩⟩,⟨⟨(R u14 Z607 14),Z4493,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1435,(R Z5416 u127 127),Z1435,Z1435⟩,⟨Z2610,(R Z6398 u64 64),Z2610,Z2610⟩,⟨Z3415,(R Z7407 u16 16),Z3415,Z3415⟩⟩,⟨⟨Z911,(R Z4719 u127 127),Z911,Z911⟩,⟨Z1568,(R Z5554 u107 107),Z1568,Z1568⟩,⟨(R u117 Z2751 117),Z6738,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3639,Z7501,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4124,(R Z7753 u64 64),(R u4 Z154 4)⟩,⟨Z1119,(R Z5192 u127 127),Z1119,Z1119⟩,⟨Z1946,(R Z5811 u107 107),Z1946,Z1946⟩,⟨(R u121 Z2943 121),Z6961,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4310 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R Z5315 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6110 u16 16),Z2242,Z2242⟩,⟨(R Z3180 u64 64),(R (R Z7201 u16 16) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4539 u103 103),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1475,(R Z5451 u91 91),Z1475,Z1475⟩,⟨Z2661,Z6466,Z2661,Z2661⟩,⟨Z3488,(R Z7429 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R Z964 u91 91),Z5074,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1680,Z5578,Z1680,Z1680⟩,⟨(R u117 Z2783 117),(R Z6787 u16 16),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3719,Z7567,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4170,Z7801,(R u68 Z173 68)⟩,⟨Z1151,(R Z5219 u91 91),Z1151,Z1151⟩,⟨Z1971,(R (R Z5849 u112 112) u127 127),Z1971,Z1971⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7030 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4354 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1319,(R Z5339 u127 127),Z1319,Z1319⟩,⟨(R u14 Z2363 14),Z6214,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3237 u47 47),(R Z7295 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4658 u112 112),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1507,(R (R Z5489 u91 91) u112 112),Z1507,Z1507⟩,⟨Z2699,Z6533,Z2699,Z2699⟩,⟨Z3539,(R Z7448 u16 16),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5101 u91 91) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1779,(R (R Z5673 u107 107) u112 112),Z1779,Z1779⟩,⟨(R u53 Z2821 53),(R Z6828 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3786,(R Z7622 u64 64),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3837,(R Z7684 u64 64),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R (R Z5141 u103 103) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R Z5707 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2898,(R Z6862 u64 64),Z2898,Z2898⟩⟩,⟨⟨Z264,(R Z4218 u107 107),Z264,Z264⟩,⟨(R u32 Z1187 32),(R Z5257 u127 127),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2056,(R Z5872 u127 127),Z2056,Z2056⟩,⟨(R Z3075 u64 64),Z7098,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4405,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1364,(R (R Z5389 u107 107) u127 127),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6334 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,Z7364,Z3357,Z3357⟩⟩,⟨⟨Z864,Z4694,Z864,Z864⟩,⟨(R (R Z1549 u78 78) u96 96),Z5528,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u53 Z2732 53),(R Z6686 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3595,(R Z7475 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R Z7729 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R (R Z5177 u112 112) u127 127),Z1103,Z1103⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5748 u103 103),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u57 Z2917 57),Z6919,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4270 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1229 u96 96),(R Z5295 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2181 106),Z6022,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3098,Z7159,Z3098,Z3098⟩⟩,⟨⟨(R u79 Z639 79),(R Z4510 u127 127),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5422 u91 91) u107 107),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2634,Z6414,Z2634,Z2634⟩,⟨Z3425,(R Z7413 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z916,(R Z4727 u127 127),Z916,Z916⟩,⟨(R u32 Z1607 32),(R (R Z5558 u107 107) u127 127),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2755 53),Z6755,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3651,(R Z7511 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4136,(R Z7758 u64 64),(R u68 Z161 68)⟩,⟨Z1123,(R Z5199 u107 107),Z1123,Z1123⟩,⟨Z1950,(R (R Z5816 u107 107) u127 127),Z1950,Z1950⟩,⟨(R u57 Z2948 57),Z6976,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z384,(R Z4321 u91 91),Z384,Z384⟩,⟨(R Z1282 u91 91),(R Z5323 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2264 u42 42),(R Z6166 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3197,Z7229,Z3197,Z3197⟩⟩,⟨⟨(R (R u14 Z676 14) u16 16),(R (R Z4552 u103 103) u127 127),(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨(R Z1495 u125 125),(R (R (R Z5457 u91 91) u103 103) u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2666,(R Z6489 u64 64),Z2666,Z2666⟩,⟨Z3495,(R Z7434 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R Z969 u91 91),(R Z5081 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1712,Z5582,Z1712,Z1712⟩,⟨(R u117 Z2787 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3746,(R Z7577 u64 64),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4176,(R Z7817 u64 64),(R u1 Z186 1)⟩,⟨Z1160,(R Z5224 u103 103),Z1160,Z1160⟩,⟨Z1975,Z5853,Z1975,Z1975⟩,⟨(R u57 Z3000 57),(R Z7053 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4364 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,Z5357,Z1326,Z1326⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6242,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u127 127),(R Z7301 u16 16),(R (R (R Z3313 u96 96) u112 112) u127 127),(R (R (R Z3313 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4666 u112 112),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u32 Z1511 32),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2706,Z6562,Z2706,Z2706⟩,⟨Z3563,(R Z7453 u16 16),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5108 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1789,(R Z5678 u107 107),Z1789,Z1789⟩,⟨(R u117 Z2845 117),Z6833,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3794,Z7643,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7651 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R Z5114 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5690 u112 112),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2882,Z6839,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z208 65),Z4184,(R Z7836 u64 64),(R u65 Z208 65)⟩,⟨Z1165,Z5231,Z1165,Z1165⟩,⟨Z1990,Z5858,Z1990,Z1990⟩,⟨(R u57 Z3011 57),(R Z7070 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4374,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1336,(R Z5362 u127 127),Z1336,Z1336⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6290 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3319,Z7323,Z3319,Z3319⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4673,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5502 u91 91) u127 127),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2714,(R Z6598 u64 64),Z2714,Z2714⟩,⟨Z3574,(R Z7459 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7695,(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R Z5147 u103 103) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R (R (R Z5724 u103 103) u107 107) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2903,(R Z6883 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R Z280 u78 78),Z4238,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1197 32),(R Z5265 u103 103),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5970 u16 16),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z3087,Z7122,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z587 68),Z4414,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1400 32),(R Z5401 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2582,Z6358,Z2582,Z2582⟩,⟨Z3384,(R Z7387 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z890,Z4704,Z890,Z890⟩,⟨(R u32 Z1555 32),(R (R Z5535 u103 103) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u117 Z2740 117),Z6718,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3616,(R (R Z7482 u16 16) u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,Z7736,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,Z5183,Z1110,Z1110⟩,⟨Z1928,(R (R Z5798 u107 107) u112 112),Z1928,Z1928⟩,⟨(R u57 Z2927 57),(R Z6937 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4294,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1234 u96 96),(R Z5306 u127 127),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6042 u16 16),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3103,(R Z7190 u16 16),Z3103,Z3103⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4528 u103 103) u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1450,(R Z5429 u91 91),Z1450,Z1450⟩,⟨Z2647,Z6442,Z2647,Z2647⟩,⟨Z3445,(R Z7421 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z938,(R Z5062 u103 103),Z938,Z938⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5570 u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2760 53),(R Z6780 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3680,Z7522,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4153 u107 107),(R Z7775 u64 64),(R u68 Z166 68)⟩,⟨Z1128,(R Z5207 u127 127),Z1128,Z1128⟩,⟨Z1961,(R (R Z5842 u112 112) u127 127),Z1961,Z1961⟩,⟨(R u121 Z2973 121),(R Z7000 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4334 u91 91) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1309,(R Z5329 u103 103),Z1309,Z1309⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6186,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R Z3207 u125 125),(R Z7256 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4620 u107 107) u127 127),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1500,(R (R (R Z5474 u91 91) u107 107) u112 112),Z1500,Z1500⟩,⟨Z2677,Z6505,Z2677,Z2677⟩,⟨Z3503,(R Z7440 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5091 u91 91) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z1746 106),(R (R Z5654 u103 103) u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2808 53),(R Z6805 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3761,Z7588,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,Z7655,(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z5132,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),Z5698,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2891,Z6844,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z218 65),Z4192,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,(R Z5247 u103 103),Z1178,Z1178⟩,⟨(R Z2003 u47 47),Z5864,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3015 57),(R Z7075 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4388 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,(R Z5370 u103 103),Z1340,Z1340⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6306 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3337,Z7344,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),Z4682,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u14 Z1520 14),(R (R Z5507 u91 91) u127 127),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u53 Z2721 53),Z6614,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3581,(R (R Z7467 u16 16) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R Z7704 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R Z5163 u107 107),Z1087,Z1087⟩,⟨(R u68 Z1863 68),(R (R Z5735 u103 103) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2907,Z6892,Z2907,Z2907⟩⟩,⟨⟨(R Z303 u15 15),(R Z4250 u127 127),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1209,(R Z5281 u107 107),Z1209,Z1209⟩,⟨(R u106 Z2173 106),Z5982,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3091,Z7131,Z3091,Z3091⟩⟩,⟨⟨Z595,(R Z4470 u103 103),Z595,Z595⟩,⟨(R u32 Z1407 32),(R Z5411 u127 127),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2607,Z6374,Z2607,Z2607⟩,⟨Z3390,(R Z7400 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z901,Z4714,Z901,Z901⟩,⟨(R u32 Z1562 32),(R Z5540 u103 103),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u117 Z2745 117),(R Z6733 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3620,Z7490,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4121,Z7742,(R u4 Z151 4)⟩,⟨Z1116,(R Z5189 u127 127),Z1116,Z1116⟩,⟨Z1939,(R Z5802 u107 107),Z1939,Z1939⟩,⟨(R u121 Z2934 121),(R Z6944 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4304,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R Z5311 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2199,Z6078,Z2199,Z2199⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7196 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4536 u103 103),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1472,(R (R Z5447 u91 91) u112 112),Z1472,Z1472⟩,⟨Z2658,Z6454,Z2658,Z2658⟩,⟨Z3455,(R Z7425 u16 16),Z3455,Z3455⟩⟩,⟨⟨Z947,Z5070,Z947,Z947⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5575,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u117 Z2780 117),(R Z6784 u16 16),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3691,(R Z7538 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4166,(R Z7790 u64 64),(R u68 Z170 68)⟩,⟨Z1137,(R (R Z5213 u91 91) u107 107),Z1137,Z1137⟩,⟨Z1968,(R (R Z5846 u112 112) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2977 121),(R Z7015 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4349 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1315,Z5336,Z1315,Z1315⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6202,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R Z3233 u64 64),Z7279,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4654 u112 112),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u32 Z1504 32),(R (R Z5479 u91 91) u107 107),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2693,Z6518,Z2693,Z2693⟩,⟨Z3531,(R Z7445 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z987 4),(R Z5098 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,(R Z5660 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2818 53),Z6820,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3778,Z7601,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R Z7672 u64 64),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),Z5136,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),Z5703,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2895,Z6851,Z2895,Z2895⟩⟩,⟨⟨(R u14 Z248 14),Z4200,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1182,Z5254,Z1182,Z1182⟩,⟨Z2038,Z5869,Z2038,Z2038⟩,⟨Z3072,(R Z7080 u16 16),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z561 4),Z4400,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,(R Z5386 u107 107),Z1349,Z1349⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6322 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,Z7356,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),(R Z4691 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1544,(R Z5525 u112 112),Z1544,Z1544⟩,⟨(R u53 Z2726 53),Z6666,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3591,(R Z7472 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R Z7722 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z5174 u112 112),Z1098,Z1098⟩,⟨(R u53 Z1874 53),(R (R Z5742 u103 103) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2911,Z6910,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z321 79),Z4265,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1218,(R Z5292 u112 112),Z1218,Z1218⟩,⟨(R u106 Z2177 106),Z6006,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3095,Z7140,Z3095,Z3095⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4498,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1436,(R Z5417 u127 127),Z1436,Z1436⟩,⟨Z2611,Z6402,Z2611,Z2611⟩,⟨Z3417,(R Z7409 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z913,Z4722,Z913,Z913⟩,⟨Z1571,(R Z5555 u107 107),Z1571,Z1571⟩,⟨(R (R u117 Z2752 117) u125 125),Z6740,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3641,Z7502,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4126,Z7754,(R u4 Z158 4)⟩,⟨Z1120,Z5194,Z1120,Z1120⟩,⟨Z1947,(R Z5812 u107 107),Z1947,Z1947⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z6970 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4311 u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R (R Z5316 u91 91) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,Z6134,Z2247,Z2247⟩,⟨(R Z3181 u64 64),Z7217,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4542 u103 103),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1476,(R Z5452 u91 91),Z1476,Z1476⟩,⟨Z2662,Z6470,Z2662,Z2662⟩,⟨Z3489,(R Z7430 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z966,Z5076,Z966,Z966⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2784 117),(R Z6788 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3725,Z7568,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4172,(R Z7802 u64 64),(R u68 Z174 68)⟩,⟨Z1156,(R Z5220 u91 91),Z1156,Z1156⟩,⟨Z1972,(R Z5850 u112 112),Z1972,Z1972⟩,⟨(R u121 Z2981 121),(R Z7036 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4358 u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1320,(R Z5352 u103 103),Z1320,Z1320⟩,⟨(R u14 Z2364 14),Z6226,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3301,(R Z7296 u16 16),Z3301,Z3301⟩⟩,⟨⟨(R u79 Z743 79),(R Z4659 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u14 Z1508 14),(R (R Z5490 u91 91) u112 112),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2701,Z6534,Z2701,Z2701⟩,⟨Z3540,(R Z7449 u16 16),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1002 68),Z5103,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1782,(R Z5675 u107 107),Z1782,Z1782⟩,⟨(R u53 Z2822 53),Z6829,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3787,Z7634,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7687 u64 64),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R Z5142 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),(R (R (R Z5718 u103 103) u107 107) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2899,Z6870,Z2899,Z2899⟩⟩,⟨⟨Z270,(R Z4228 u112 112),Z270,Z270⟩,⟨(R u32 Z1190 32),(R (R Z5259 u103 103) u107 107),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2068,Z5954,Z2068,Z2068⟩,⟨Z3083,Z7109,Z3083,Z3083⟩⟩,⟨⟨(R u68 Z580 68),Z4406,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,(R Z5397 u112 112),Z1367,Z1367⟩,⟨Z2560,(R Z6342 u16 16),Z2560,Z2560⟩,⟨Z3359,Z7365,Z3359,Z3359⟩⟩,⟨⟨Z882,Z4697,Z882,Z882⟩,⟨(R (R Z1550 u78 78) u96 96),Z5529,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u53 Z2735 53),Z6694,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3596,(R Z7477 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,(R Z7732 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1104,Z5179,Z1104,Z1104⟩,⟨(R u117 Z1907 117),(R (R Z5749 u103 103) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2918 57),Z6920,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4286 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1230 u96 96),(R Z5296 u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 Z2182 106),(R Z6026 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3099,(R Z7162 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R Z4512 u127 127),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R Z1444 u91 91),(R (R Z5424 u91 91) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2635,Z6418,Z2635,Z2635⟩,⟨Z3427,(R Z7414 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z917,(R Z4730 u127 127),Z917,Z917⟩,⟨(R u32 Z1608 32),(R Z5566 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2756 53),(R Z6764 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3671,Z7513,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4141,(R Z7762 u64 64),(R u68 Z162 68)⟩,⟨Z1124,(R Z5201 u112 112),Z1124,Z1124⟩,⟨Z1952,(R Z5838 u112 112),Z1952,Z1952⟩,⟨(R u57 Z2950 57),(R Z6981 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z387,(R Z4322 u91 91),Z387,Z387⟩,⟨Z1288,(R Z5324 u91 91),Z1288,Z1288⟩,⟨(R Z2266 u42 42),Z6170,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3199,(R Z7237 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4594 u107 107) u112 112),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R Z1496 u125 125),(R (R Z5460 u91 91) u103 103),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2667,(R Z6490 u64 64),Z2667,Z2667⟩,⟨Z3496,(R Z7435 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z970,Z5082,Z970,Z970⟩,⟨(R Z1734 u42 42),(R Z5583 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2788 117),Z6794,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3756,Z7578,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4178,Z7819,(R u1 Z187 1)⟩,⟨Z1161,(R Z5226 u107 107),Z1161,Z1161⟩,⟨Z1976,Z5854,Z1976,Z1976⟩,⟨(R u57 Z3001 57),Z7057,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z493,(R (R Z4365 u91 91) u127 127),Z493,Z493⟩,⟨Z1328,Z5358,Z1328,Z1328⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6250,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u127 127),(R Z7302 u16 16),(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R (R Z3314 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4668 u112 112),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5497 u91 91),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2707,(R Z6566 u64 64),Z2707,Z2707⟩,⟨Z3564,(R Z7454 u16 16),Z3564,Z3564⟩⟩,⟨⟨(R u68 Z1010 68),Z5109,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5679 u107 107) u127 127),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2859,Z6834,Z2859,Z2859⟩,⟨Z3799,Z7644,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38277 ok38277)
