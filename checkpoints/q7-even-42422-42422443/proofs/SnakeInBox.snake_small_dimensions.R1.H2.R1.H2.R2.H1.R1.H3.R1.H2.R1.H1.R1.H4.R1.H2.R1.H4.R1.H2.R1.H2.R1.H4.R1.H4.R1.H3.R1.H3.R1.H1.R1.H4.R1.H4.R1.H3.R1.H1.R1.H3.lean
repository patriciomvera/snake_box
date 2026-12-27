import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s29381 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342685) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 1117004865827602460) (lf 11745435815) (lf 11745435815)) (node (lf 1663051) (lf 1144052852273938532) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 78071634313230) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646745) (lf 102263641554972) (lf 1646745) (lf 1646745)) (node (lf 8707709974640019669132) (lf 9298122878036193493036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071970524325265550) (lf 124804636852246) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566517) (lf 7969714100451206758426) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 918836587491065914) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 9150422829054728552500) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 1022435875017654328) (lf 14564384969) (lf 14564384969)) (node (lf 140754603131118) (lf 7674728330355460833316) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 18143888236557) (lf 1135030260326170720) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248526521) (lf 9150512914241415659596) (lf 17248526521) (lf 17248526521)) (node (lf 1153045214162190496) (lf 6493974566855176880140) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227941) (lf 972891881338503248) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 3408231) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 123152013983772) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688581) (lf 1022425976460066828) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958063) (lf 693635712783958036) (lf 1958063) (lf 1958063))) (node (node (lf 7453250302387237781643) (lf 783720902088310828) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 7600869301964008489006) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 1022408385615937568) (lf 14027448465) (lf 14027448465)) (node (lf 16712130791) (lf 7969786161343779700768) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925139) (lf 1144016568994218042) (lf 12147925139) (lf 12147925139)) (node (lf 1107986675349635222) (lf 9150548929844295155764) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14765605018) (lf 1022425980218163268) (lf 14765605018) (lf 14765605018)) (node (lf 3162371) (lf 140748628934694) (lf 3162371) (lf 3162371))) (node (node (lf 87971266216078) (lf 1135043454465704056) (lf 87971266216078) (lf 87971266216078)) (node (lf 13624729795) (lf 9372062994310682837068) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 7674638245168773726220) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326257) (lf 990910671452045374) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 783720899873718316) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 1022431474152505358) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919729) (lf 990895282047385620) (lf 17248919729) (lf 17248919729))) (node (node (lf 9961593089371192508422) (lf 837765192095219717) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879702697) (lf 7600977388355065577518) (lf 11879702697) (lf 11879702697)) (node (lf 16443285653) (lf 124807187562532) (lf 16443285653) (lf 16443285653)) (node (lf 136905641238745) (lf 990879885126254624) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214797335) (lf 1008919575154917454) (lf 2214797335) (lf 2214797335)) (node (lf 16711622825) (lf 8265060181606887161914) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001999) (lf 1044959922079203408) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162383) (lf 1153035865627951152) (lf 3162383) (lf 3162383))) (node (node (lf 15100813465) (lf 918829986595848220) (lf 15100813465) (lf 15100813465)) (node (lf 127007486189767) (lf 9150621001731984375886) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282128667113555558440) (lf 1044912086343729164) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162431) (lf 972891875030270032) (lf 3162431) (lf 3162431)))) (node (node (node (lf 598041) (lf 3408255) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 9371783753541599313964) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784527) (lf 1022431474555158548) (lf 52232238784527) (lf 52232238784527)) (node (lf 974899) (lf 7969732112650693017622) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 927840484519739397) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 9298122879135705120814) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215052822) (lf 140752723427366) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088513050675347548) (lf 1044923081460269088) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 14563942553) (lf 14563942553)) (node (lf 103366643826858) (lf 9371909862027747311674) (lf 103366643826858) (lf 103366643826858)) (node (lf 12986944728738600517712) (lf 6493920523659648335884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293463) (lf 936849883871707192) (lf 3293463) (lf 3293463))) (node (node (lf 88253503491431971867082756) (lf 1116991671687872540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 9371981935014948159574) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 8117288046444081840142) (lf 1958125) (lf 1958125)) (lf 3457357)))) (node (node (node (node (lf 286727) (lf 3342687) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 1008919572671741980) (lf 15503515811) (lf 15503515811)) (node (lf 5302214723) (lf 1022395190134030348) (lf 5302214723) (lf 5302214723)) (node (lf 16980484269) (lf 7969885230639977381902) (lf 16980484269) (lf 16980484269))) (node (node (lf 1006739467) (lf 117656804573212) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 9150593961442522431532) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395921) (lf 1022407285701640218) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712114357) (lf 990895282450038810) (lf 16712114357) (lf 16712114357))) (node (node (lf 10134659219) (lf 963872580610506757) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 7896125296833490157620) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930391) (lf 140752723574840) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249067261) (lf 1153049058962374692) (lf 17249067261) (lf 17249067261))) (node (node (lf 51129237069837) (lf 126452763508836) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416589985) (lf 9150548943038434689100) (lf 12416589985) (lf 12416589985)) (node (lf 1892579) (lf 7674566187574735667212) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 140751448539216) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 1144037459110920220) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 124803965763596) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718383) (lf 720657308400746516) (lf 17114718383) (lf 17114718383))) (node (node (lf 80999653353768227677749252) (lf 918828890909671468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071953480082866318) (lf 8486313017503677579310) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15101206729) (lf 124805307678752) (lf 15101206729) (lf 15101206729)) (node (lf 2089207) (lf 7674674284960909033504) (lf 2089207) (lf 2089207))) (node (node (lf 1252013892092182534) (lf 1008918475643289676) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 66524279119913) (lf 8486511179185817124916) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555702301) (lf 124807723860036) (lf 53332555702301) (lf 53332555702301)) (node (lf 3383707) (lf 8560118009296671146032) (lf 3383707) (lf 3383707))) (node (node (lf 10738647182) (lf 1144052852743716988) (lf 10738647182) (lf 10738647182)) (node (lf 11953832472922519257092) (lf 8486466157483194499150) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 846777894411108364) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522869) (lf 17180639294) (lf 3522869) (lf 3522869)))) (node (node (node (lf 122887) (lf 3506553) (lf 122887) (lf 122887)) (node (lf 11611234443) (lf 7527082324569524437036) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 1044959917650018318) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638077617) (lf 990873288056487956) (lf 15638077617) (lf 15638077617))) (node (node (lf 11745239183) (lf 927837185984806919) (lf 11745239183) (lf 11745239183)) (node (lf 11879686313) (lf 9298077843139431333934) (lf 11879686313) (lf 11879686313)) (node (lf 134154915709076) (lf 1022435873675477028) (lf 134154915709076) (lf 134154915709076)) (node (lf 141303956054201) (lf 8117450185926272122912) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3825410069) (lf 1035941173053407310) (lf 3825410069) (lf 3825410069)) (node (lf 16711622837) (lf 9298077849736501100602) (lf 16711622837) (lf 16711622837)) (node (lf 1576312652513853518) (lf 1044959922616074328) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3293455) (lf 990888681353740336) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 95664222879772) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 9372062995410194464846) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257833) (lf 8117504218126684389388) (lf 15638257833) (lf 15638257833)) (node (lf 3547567) (lf 1153042464845299792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 9150503889449974857772) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 1044959918052671508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023669) (lf 7969822184643240591382) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 963869285364187188) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 9150593962542034059310) (lf 1466531) (lf 1466531)) (node (lf 135804116066455) (lf 1022425978875985968) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347548) (lf 1153012775078117412) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 32437539397651) (lf 1135024762902249558) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107381) (lf 9298167921729048674362) (lf 12685107381) (lf 12685107381)) (node (lf 123709890961617) (lf 666609716973174796) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244315) (lf 990893079400251448) (lf 3244315) (lf 3244315))) (node (node (lf 99517413531813) (lf 927843783054671900) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094345) (lf 1035951066443448416) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 747675609777618958) (lf 1958115) (lf 1958115)) (lf 3440975)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 1135020364117164060) (lf 2751782949) (lf 2751782949)) (node (lf 1679563) (lf 1022405085738827788) (lf 1679563) (lf 1679563)) (node (lf 7449927759) (lf 1153035863346249742) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 126452763508764) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 1116987273641754668) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502292496) (lf 1022424877887946778) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 140747823890458) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1008908580172857402) (lf 12013756563) (lf 12013756563)) (node (lf 12416606359) (lf 9371864822732938641460) (lf 12416606359) (lf 12416606359)) (node (lf 15101272217) (lf 124809066807384) (lf 15101272217) (lf 15101272217)) (node (lf 17249050873) (lf 1153018272770555942) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 138547391594596) (lf 51129237020685) (lf 51129237020685)) (node (lf 103366442483872) (lf 8486511192379956658252) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076773038304280644) (lf 1153009474932572172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 120958896291932) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 1135033558256893980) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947084) (lf 1022399588314824718) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927409) (lf 1153009475469443092) (lf 16040927409) (lf 16040927409))) (node (node (lf 81000834017453136398098436) (lf 94566926286892) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11215841098488869093392) (lf 7600896323561772761134) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832836805) (lf 1022435873407041568) (lf 14832836805) (lf 14832836805)) (node (lf 2039929) (lf 882808891795603488) (lf 2039929) (lf 2039929))) (node (node (lf 1253527) (lf 1117004866700378188) (lf 1253527) (lf 1253527)) (node (lf 11511308765289616048152) (lf 1144013269855141940) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12839492374438441746460) (lf 1022435875957178438) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3260681) (lf 140750106263600) (lf 3260681) (lf 3260681))) (node (node (lf 53328528777233) (lf 1008900880973791260) (lf 53328528777233) (lf 53328528777233)) (node (lf 918844288368394372) (lf 1008919572940324942) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 882808890453426188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277113) (lf 1153035866970128452) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1171591) (lf 3391869) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 9150395803058917769260) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 1022405086275698708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986469257216176) (lf 1153035863748902932) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 13892968591) (lf 1008901980485435399) (lf 13892968591) (lf 13892968591)) (node (lf 1450153) (lf 8486430111093989425198) (lf 1450153) (lf 1450153)) (node (lf 48934106587207) (lf 1022413883576811558) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812229816) (lf 8117504229121800667168) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5973155865) (lf 1144027563976278094) (lf 5973155865) (lf 5973155865)) (node (lf 34638576115755) (lf 8486430117691059191866) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690051105) (lf 140752723869788) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227925) (lf 103366441549880) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 1144009971319816220) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 9150593984532266614870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 990868890144440332) (lf 909421) (lf 909421)) (node (lf 3342661) (lf 140751984640088) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187973) (lf 139646903238663) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 927836087949836332) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 1022407285433204758) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023603) (lf 140750106050582) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 98965107015732) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 9371981913024715604014) (lf 1482805) (lf 1482805)) (node (lf 1108004270018969750) (lf 1044959919931719728) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609204125884) (lf 1153018272636338212) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1270046982634954762) (lf 123152013983749) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 16980091061) (lf 9150620990736868098106) (lf 16980091061) (lf 16980091061)) (node (lf 123709890896033) (lf 675616916227932172) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490077) (lf 114361826410558) (lf 3490077) (lf 3490077))) (node (node (lf 810742502000967812) (lf 1035930175722176540) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564270279) (lf 9150621011627589025888) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 846777894545326094) (lf 1859755) (lf 1859755)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 1035945568885194780) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 1022418279878557708) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 140747018584078) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 138546786828293) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 9298276000423524368428) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 1022438072027676698) (lf 14027448525) (lf 14027448525)) (node (lf 8523800679) (lf 8117315077937450762272) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182728842672787832836) (lf 1116994971095728186) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16577257623) (lf 9298086853637220974644) (lf 16577257623) (lf 16577257623)) (node (lf 14832722075) (lf 127558584074344) (lf 14832722075) (lf 14832722075)) (node (lf 17249018081) (lf 990895283255345190) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805797015) (lf 139647037456484) (lf 10805797015) (lf 10805797015)) (node (lf 140749837828256) (lf 1144026463994675276) (lf 140749837828256) (lf 140749837828256)) (node (lf 57731273252903) (lf 8117306059743079727116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 17181409374) (lf 3178801) (lf 3178801)))) (node (node (node (lf 172037) (lf 3424627) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 1144052852273938460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713566560397) (lf 1022418280012775438) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919785) (lf 103364025630740) (lf 17248919785) (lf 17248919785))) (node (node (lf 918828891447050372) (lf 1135001673023848492) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369121227842846736) (lf 8486340039101441851438) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564237461) (lf 140752723378208) (lf 14564237461) (lf 14564237461)) (node (lf 13872496543863466033208) (lf 103364831199264) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14429642899) (lf 1144026463994478599) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 9372062981116543303732) (lf 16711622837) (lf 16711622837)) (node (lf 2072797) (lf 140752723689542) (lf 2072797) (lf 2072797)) (node (lf 3195149) (lf 1153029268558086192) (lf 3195149) (lf 3195149))) (node (node (lf 1297089471455658000) (lf 1135001672419213340) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98531217785703672605851654) (lf 9371954909019137376334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 103363489021964) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440955) (lf 972886377472131142) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204817) (lf 3506557) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 8264979109117012951084) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784587) (lf 1022418280415428628) (lf 52232238784587) (lf 52232238784587)) (node (lf 974965) (lf 6051252714582900473878) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 1135002772535476270) (lf 2214731791) (lf 2214731791)) (node (lf 3557187619) (lf 8265105211006091182126) (lf 3557187619) (lf 3557187619)) (node (lf 52232641470535) (lf 1022431475763118118) (lf 52232641470535) (lf 52232641470535)) (node (lf 1024123) (lf 972865486751203360) (lf 1024123) (lf 1024123))) (node (node (lf 10805780629) (lf 1008923973335646294) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957843482) (lf 963872581550260282) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555800657) (lf 6124958620587021942796) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162391) (lf 882806686598283320) (lf 3162391) (lf 3162391))) (node (node (lf 29140078338083) (lf 963869282075574300) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528773) (lf 1135024762163855446) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 846758103335731214) (lf 909355) (lf 909355)) (lf 3260743))) (node (node (node (lf 1253521) (lf 98964972404764) (lf 1253521) (lf 1253521)) (node (lf 6936768500368374268044) (lf 8265105209906579554348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936862535504150670) (lf 1022425977131155478) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389599349) (lf 1153040261929697302) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879587985) (lf 1116991672695062580) (lf 11879587985) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 7600896326860307644468) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769417) (lf 124807187726392) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902398014) (lf 103365099372580) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269899) (lf 1117015860944044037) (lf 1269899) (lf 1269899)) (node (lf 174826577149998) (lf 9372062984415078187066) (lf 174826577149998) (lf 174826577149998)) (node (lf 1153045214430691536) (lf 7674539165976971395084) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3244321) (lf 140750643232836) (lf 3244321) (lf 3244321))) (node (node (lf 88859811084653856798556166) (lf 927853678659469340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 9372063005305799114848) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 936852086116188174) (lf 7315693645) (lf 7315693645)) (lf 3211609))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 1135019264605519900) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302231115) (lf 9372063008604333998182) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 140747018321934) (lf 2072813) (lf 2072813))) (node (node (lf 1646761) (lf 113258623778844) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488437388) (lf 9371909854331165917228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1044959918186889238) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 720660609083113498) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 918836587625283642) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 9297996781644673400884) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711885015) (lf 1022438074040942648) (lf 16711885015) (lf 16711885015)) (node (lf 17181958390) (lf 7969876235535350530084) (lf 17181958390) (lf 17181958390))) (node (node (lf 51129505521691) (lf 1135030260460388448) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685025441) (lf 9298086866831360507980) (lf 12685025441) (lf 12685025441)) (node (lf 827491) (lf 846764700271378444) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 990906279848018000) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 1035951066443415580) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 1022431474018287628) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 1153006176934510612) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 810742499852582956) (lf 1155085) (lf 1155085)) (node (lf 792729753094504590) (lf 7896017207143898185774) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027432137) (lf 1022413883174158368) (lf 14027432137) (lf 14027432137)) (node (lf 16712130775) (lf 8117360113933724549152) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147957909) (lf 927853682350473292) (lf 12147957909) (lf 12147957909)) (node (lf 135252279607446) (lf 9298122882434240004148) (lf 135252279607446) (lf 135252279607446)) (node (lf 1654938) (lf 1022431477776384068) (lf 1654938) (lf 1654938)) (node (lf 3195139) (lf 1153040263003439142) (lf 3195139) (lf 3195139))) (node (node (lf 87971266216078) (lf 1144050653250650117) (lf 87971266216078) (lf 87971266216078)) (node (lf 1017924579749298371) (lf 9372081008709192351820) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 131407277777095) (lf 8117360102938608271372) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391797) (lf 118753564753982) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 9150368781461153497132) (lf 11745468587) (lf 11745468587)) (node (lf 130306960662733) (lf 1022435872199081998) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906513073) (lf 103364025892884) (lf 15906513073) (lf 15906513073))) (node (node (lf 81605370723237347941498886) (lf 837765197128482862) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702697) (lf 7896125293534955274286) (lf 11879702697) (lf 11879702697)) (node (lf 134155184308420) (lf 1022424878559035428) (lf 134155184308420) (lf 134155184308420)) (node (lf 136905641107641) (lf 87967238963232) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825410071) (lf 113258623959118) (lf 3825410071) (lf 3825410071)) (node (lf 16711622809) (lf 918836585276473402) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 140752723771472) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 8117540266714912718896) (lf 3211535) (lf 3211535))) (node (node (lf 1319057) (lf 927837185984806940) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 9298194954321929224270) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757233557544) (lf 140746884104204) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3244351) (lf 8560262142076933308496) (lf 3244351) (lf 3244351)))) (node (node (node (lf 598057) (lf 3441023) (lf 598057) (lf 598057)) (node (lf 103915728511147) (lf 7896125292435443646508) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104534087) (lf 1022435872601735188) (lf 52232104534087) (lf 52232104534087)) (node (lf 811059) (lf 1153011674626949142) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 927840488210939956) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 9371909855430677545006) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 1022418282294476848) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756268) (lf 140748226543648) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 1117010364258517078) (lf 14564139161) (lf 14564139161)) (node (lf 103366643826842) (lf 1008908577824047162) (lf 103366643826842) (lf 103366643826842)) (node (lf 12986944728738600517664) (lf 846758103201513484) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326231) (lf 1153035866164822072) (lf 3326231) (lf 3326231))) (node (node (lf 88255274378863047984037892) (lf 1135006070465789980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 9298276023513268551766) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 1153009475066789902) (lf 1941731) (lf 1941731)) (lf 3490125)))) (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 113256409186332) (lf 15503581351) (lf 15503581351)) (node (lf 5302214667) (lf 1022398488668962828) (lf 5302214667) (lf 5302214667)) (node (lf 15906480301) (lf 8117459183229922230286) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812045835) (lf 123154228576284) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 9298167914032467279916) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632502292552) (lf 1022408385213284378) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2072821) (lf 103364428546074) (lf 2072821) (lf 2072821))) (node (node (lf 10403094675) (lf 963872583764852794) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 918833286741590068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 124807724630084) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249067257) (lf 6789194543922755797030) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143888187405) (lf 126452897726564) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248493745) (lf 9298122895628379537484) (lf 17248493745) (lf 17248493745)) (node (lf 1859779) (lf 7969714092754625363980) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 990910677894529112) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 138546787418140) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 1044959917515800588) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 7674566191972782178324) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 927836090164428844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071953480082833550) (lf 9150395804158429397038) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101206673) (lf 1022424878290599968) (lf 15101206673) (lf 15101206673)) (node (lf 16577781975) (lf 7969822190140798730272) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777027746147745798) (lf 112156897542149) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279119897) (lf 9150593965840568942644) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057693) (lf 1044959921273897028) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178761) (lf 1153022671488221232) (lf 3178761) (lf 3178761))) (node (node (lf 10335993998) (lf 918828887084204060) (lf 10335993998) (lf 10335993998)) (node (lf 97926681079912863791333380) (lf 9150548944137946316878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 828739303558807564) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178809) (lf 140753058463806) (lf 3178809) (lf 3178809)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 7600869300864496861228) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 140752723230734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248690353) (lf 140747420975124) (lf 17248690353) (lf 17248690353))) (node (node (lf 13892722831) (lf 963865986695086126) (lf 13892722831) (lf 13892722831)) (node (lf 11879686289) (lf 9371864819434403758126) (lf 11879686289) (lf 11879686289)) (node (lf 134155184144532) (lf 1022438072698765348) (lf 134155184144532) (lf 134155184144532)) (node (lf 136904835801273) (lf 1153029267484344352) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972893717) (lf 1117005966212005966) (lf 5972893717) (lf 5972893717)) (node (lf 16711622825) (lf 9371864826031473524794) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 140752723837016) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 1153042462697816112) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 1035923578652311580) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 9372081009808703979598) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016073) (lf 1153035863212032012) (lf 16712016073) (lf 16712016073)) (node (lf 3195205) (lf 140751447769168) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253511) (lf 95666437472263) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 9298077842039919706156) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929432590) (lf 140752723279892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007267) (lf 1153022669743390742) (lf 2007267) (lf 2007267))) (node (node (lf 9731956877) (lf 1008905281503756340) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 9298167915131978907694) (lf 1466515) (lf 1466515)) (node (lf 135254427492550) (lf 1022431476434206768) (lf 135254427492550) (lf 135254427492550)) (node (lf 141304224522429) (lf 6789194542823244169252) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 32437539397643) (lf 1144031962022789206) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685107373) (lf 9371954898024021098554) (lf 12685107373) (lf 12685107373)) (node (lf 141302345474265) (lf 1153002877862707212) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277083) (lf 140749837156408) (lf 3277083) (lf 3277083))) (node (node (lf 6641602578041397330052) (lf 963872580610506780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 1117015860944076896) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 1153012773601722382) (lf 1958091) (lf 1958091)) (lf 3457359)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 1144027563506122780) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1022407284762116108) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 1153040261392826382) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 136348368306204) (lf 11476770955) (lf 11476770955)) (node (lf 91277957880799342247591950) (lf 1135001672419672108) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396644407632502259728) (lf 1022425977399590938) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 846766900636844064) (lf 8523817079) (lf 8523817079))) (node (node (lf 801725406134829203) (lf 102263507681338) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12416508055) (lf 7896134304032744914996) (lf 12416508055) (lf 12416508055)) (node (lf 16711885001) (lf 120958896332892) (lf 16711885001) (lf 16711885001)) (node (lf 17249050873) (lf 8560118003799113007142) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875818004) (lf 139646433263621) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140750106329264) (lf 9298167931624653324364) (lf 140750106329264) (lf 140750106329264)) (node (lf 107598678076773038304280612) (lf 846766899294666764) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 1044956072446328924) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1144040757645852700) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114897932) (lf 1022401787338113038) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248936145) (lf 846773496901402644) (lf 17248936145) (lf 17248936145))) (node (node (lf 95117487743115) (lf 94567060504620) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369121227842879528) (lf 7896044228741662457902) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443482329) (lf 1022438072430329888) (lf 16443482329) (lf 16443482329)) (node (lf 66527500640313) (lf 936852087324147744) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429659287) (lf 1135019265209892940) (lf 14429659287) (lf 14429659287)) (node (lf 1405189058262794264) (lf 9298194940028278063156) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1843421) (lf 1022438074980466758) (lf 1843421) (lf 1843421)) (node (lf 3293449) (lf 96763331985456) (lf 3293449) (lf 3293449))) (node (node (lf 1297054836503805968) (lf 94564711235612) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1630279) (lf 8486511193479468286030) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 936852085981970444) (lf 1908841) (lf 1908841)) (node (lf 3309881) (lf 8560262135479863541828) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 9297969755648862617644) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1022407285298987028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153052362329948336) (lf 990873288190951444) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 7600842263877932630150) (lf 95666437914670) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450129) (lf 9150512897748741242926) (lf 1450129) (lf 1450129)) (node (lf 52232775721031) (lf 124807187578918) (lf 52232775721031) (lf 52232775721031)) (node (lf 9187586568371679461560) (lf 936836689732173856) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10268893333) (lf 1144027563506122759) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 9298086856935755857978) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 127558583386206) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277077) (lf 936852088934760504) (lf 3277077) (lf 3277077))) (node (node (lf 12013887651) (lf 837768490630152220) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 9298167937122211463254) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 1153042460281896972) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 1153049062452035672) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253509) (lf 95666437472284) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 9150512896649229615148) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 1022418280549646358) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859763) (lf 140747555192854) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1035926879268028468) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 9298276001523035996206) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360244374) (lf 140749300326448) (lf 135254360244374) (lf 135254360244374)) (node (lf 1139544861982818492) (lf 828752495550857252) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12550627475) (lf 123154228609120) (lf 12550627475) (lf 12550627475)) (node (lf 16980091053) (lf 9298194943326812946490) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474209) (lf 1153003977374351372) (lf 141302345474209) (lf 141302345474209)) (node (lf 3522845) (lf 17181409342) (lf 3522845) (lf 3522845))) (node (node (lf 810742502202318980) (lf 1116994970222805020) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15638012103) (lf 9298194964217533874272) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 7305739393590442262542) (lf 1663147) (lf 1663147)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 1117010363385823260) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 103363489062924) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 1153049057485979662) (lf 1958119) (lf 1958119))) (node (node (lf 13624270987) (lf 138547391594524) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 9372062976718496792620) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 1044959918455324698) (lf 14027448521) (lf 14027448521)) (node (lf 8523800663) (lf 1153012774809681952) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 1135009369605242938) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101167016493206) (lf 9371873829932193398836) (lf 101167016493206) (lf 101167016493206)) (node (lf 1802442) (lf 17181728956) (lf 1802442) (lf 1802442)) (node (lf 2105593) (lf 103365233852454) (lf 2105593) (lf 2105593))) (node (node (lf 10805797007) (lf 1117019160351539302) (lf 10805797007) (lf 10805797007)) (node (lf 1153024871049330848) (lf 9298194953222417596492) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 108203214782563847118798918) (lf 1153011673955860492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 140753059151976) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3539315) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 7600842279266732589100) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 124807187382286) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906709713) (lf 882808890990297108) (lf 15906709713) (lf 15906709713))) (node (node (lf 918828891648401540) (lf 1144008872278605868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369121227708629008) (lf 9150422825756193669166) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16443449493) (lf 1022408385884373028) (lf 16443449493) (lf 16443449493)) (node (lf 141303956299993) (lf 1044938478381236256) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1761431) (lf 963883578881130574) (lf 1761431) (lf 1761431)) (node (lf 1515689) (lf 9372080995515052818484) (lf 1515689) (lf 1515689)) (node (lf 15101305037) (lf 1022435876628267088) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 1153030368069730352) (lf 3244301) (lf 3244301))) (node (node (lf 1297089471455625232) (lf 1144008871808172060) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217821732469624815622) (lf 1117005965339426894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 1044938477039058956) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473723) (lf 1153040265150922822) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335889) (lf 3539325) (lf 335889) (lf 335889)) (node (lf 11068532859376786292772) (lf 837764095402262572) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232238784583) (lf 124807187431444) (lf 52232238784583) (lf 52232238784583)) (node (lf 958547) (lf 6789122477532624715798) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 1144009971790233646) (lf 3288473615) (lf 3288473615)) (node (lf 3959840803) (lf 963865984480493614) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 1022435873809694758) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 1153040262600785952) (lf 1040507) (lf 1040507))) (node (node (lf 12416393365) (lf 117656670470230) (lf 12416393365) (lf 12416393365)) (node (lf 11585104749883086422042) (lf 8486466146488078221370) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555800609) (lf 639588117061419020) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211543) (lf 1044936275599540280) (lf 3211543) (lf 3211543))) (node (node (lf 55528894275619) (lf 1008905279020367900) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416071) (lf 1144031961552814166) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 1153002877996924942) (lf 811051) (lf 811051)) (lf 3342663))) (node (node (node (lf 1384593) (lf 98959536390151) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486564) (lf 963864884968865836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781587041621250719886) (lf 1022431474689376278) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131109) (lf 140747555454998) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027071633) (lf 1135006071070359604) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447603) (lf 7896044232040197341236) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691792317210438467608) (lf 1022424879901212728) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544365527102) (lf 936852087592583204) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1532059) (lf 1117015861816655968) (lf 1532059) (lf 1532059)) (node (lf 174830805049390) (lf 9372080998813587701818) (lf 174830805049390) (lf 174830805049390)) (node (lf 1013430876934635680) (lf 693631314737446924) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277089) (lf 990900782289879110) (lf 3277089) (lf 3277089))) (node (node (lf 10847144904496058220550) (lf 963882476215304220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564335817) (lf 9372081019704308629600) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 103363623239694) (lf 7315693613) (lf 7315693613)) (lf 3227993))))) (node (node (node (node (node (lf 90119) (lf 3277151) (lf 90119) (lf 90119)) (node (lf 15503532199) (lf 1144026463994478620) (lf 15503532199) (lf 15503532199)) (node (lf 5167996995) (lf 9372081023002843512934) (lf 5167996995) (lf 5167996995)) (node (lf 1941709) (lf 7305793436785970806798) (lf 1941709) (lf 1941709))) (node (node (lf 7379454317793767374980) (lf 113258757996572) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 1008900881242652716) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 140752723296278) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980582645) (lf 1153009475872096282) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 927843786745823290) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 9371783757939645825076) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384921) (lf 124806918553656) (lf 14564384921) (lf 14564384921)) (node (lf 17181958382) (lf 1153040262869221412) (lf 17181958382) (lf 17181958382))) (node (node (lf 15944730714125) (lf 1144037459580928096) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248526513) (lf 9371873843126332932172) (lf 17248526513) (lf 17248526513)) (node (lf 843875) (lf 720652910354235404) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 114361826525264) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 1117015860944044060) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 1022435872064864268) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911023) (lf 6493974571253223391252) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217674763) (lf 810742499986800684) (lf 42334217674763) (lf 42334217674763)) (node (lf 1071953480082866342) (lf 8264952088618760306734) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 15101206733) (lf 1022418281220735008) (lf 15101206733) (lf 15101206733)) (node (lf 2040055) (lf 792721501656055840) (lf 2040055) (lf 2040055))) (node (node (lf 810731505810817156) (lf 963882479369502796) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135251876954262) (lf 9371909858729212428340) (lf 135251876954262) (lf 135251876954262)) (node (lf 1810525) (lf 1022435875822960708) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 140748629196838) (lf 3416479) (lf 3416479))) (node (node (lf 10738679958) (lf 1144050653720461432) (lf 10738679958) (lf 10738679958)) (node (lf 1613893) (lf 8265105228598277226574) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 792710506539778060) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424565) (lf 140751984590910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 11611234467) (lf 9297942734051098345516) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 1022438071222370318) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248886993) (lf 1044938477575929876) (lf 17248886993) (lf 17248886993))) (node (node (lf 9961593105863934074886) (lf 837765192095219719) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879702673) (lf 8265060175009817395246) (lf 11879702673) (lf 11879702673)) (node (lf 120960776175764) (lf 1022425978070679588) (lf 120960776175764) (lf 120960776175764)) (node (lf 141303956185305) (lf 140748226281504) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5972893719) (lf 1035941172919189582) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 8486421110491804434490) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701903) (lf 1022438076188426328) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 972874282844225584) (lf 3244303) (lf 3244303))) (node (node (lf 1843361) (lf 963865983540641820) (lf 1843361) (lf 1843361)) (node (lf 118211393151171) (lf 9371981930616901648462) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712016103) (lf 7969876222341210996748) (lf 16712016103) (lf 16712016103)) (node (lf 3277119) (lf 1153040265822011472) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760605869320014184452) (lf 3473791) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 1022438071625023508) (lf 52232104501263) (lf 52232104501263)) (node (lf 679987) (lf 846773497035620374) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 927840484519739399) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1008901980754280494) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 124807187660848) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756252) (lf 1153049058693939232) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 7969822190145161576596) (lf 1117010364392734806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366643761306) (lf 8486511182484352008250) (lf 103366643761306) (lf 103366643761306)) (node (lf 12986944728738600452128) (lf 666609714825691148) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162395) (lf 972878680890736696) (lf 3162395) (lf 3162395))) (node (node (lf 88255274414891845003001860) (lf 1144013269854748700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 9372062999808240975958) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 7305649321597894688782) (lf 1941707) (lf 1941707)) (lf 3359055)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 1035941170838618140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 1022399588180606988) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 8560181040999756775438) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 123151744991239) (lf 1812062219) (lf 1812062219)) (node (lf 34637770743823) (lf 9371954890327439704108) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553310987325458780586000) (lf 1022418280818081818) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980549813) (lf 140750106083354) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 963872583899070522) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 9150503893848021368884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272265) (lf 124807858847814) (lf 15101272265) (lf 15101272265)) (node (lf 2105599) (lf 792724800190939174) (lf 2105599) (lf 2105599))) (node (node (lf 51129505521685) (lf 136348368306276) (lf 51129505521685) (lf 51129505521685)) (node (lf 17248493729) (lf 9371909871923351961676) (lf 17248493729) (lf 17248493729)) (node (lf 1859747) (lf 8117288045344570212364) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 118759873036376) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 139646433263644) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 140752723214348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248936169) (lf 7969714097152671875092) (lf 17248936169) (lf 17248936169))) (node (node (lf 81000834017446539126980612) (lf 963864887183458348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 9297969756748374245422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8265082710607389065360) (lf 1022425977802244128) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023655) (lf 828750298675085344) (lf 2023655) (lf 2023655))) (node (node (lf 1252047977019793414) (lf 112159112331340) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1405154423310975000) (lf 9298167918430513791028) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 68725718491165) (lf 140752723673156) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211529) (lf 103365904678960) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 927836086473162780) (lf 1318945) (lf 1318945)) (node (lf 13758931139) (lf 9298122896727891165262) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 1153022669072302092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211577) (lf 7969930296323065118788) (lf 3211577) (lf 3211577)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 7896017206044386557996) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 1022399588717477908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153052362330144976) (lf 1153029266679037972) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 11745222795) (lf 963865986829303854) (lf 11745222795) (lf 11745222795)) (node (lf 1450157) (lf 7896134300734210031662) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 1044959919126413348) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 891800693458386976) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3825475609) (lf 1117005966346223694) (lf 3825475609) (lf 3825475609)) (node (lf 16711622809) (lf 7896134307331279798330) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051161) (lf 124809334472796) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178773) (lf 140749300285488) (lf 3178773) (lf 3178773))) (node (node (lf 11476967587) (lf 1116988373152940060) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 1008923970986836054) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016041) (lf 8117540246923703418892) (lf 16712016041) (lf 16712016041)) (node (lf 3227973) (lf 990910671586295896) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384583) (lf 9060515845) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 9371864818334892130348) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 1022401787874983958) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007219) (lf 936852086653059094) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 98964972798004) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 9371954891426951331886) (lf 12550824099) (lf 12550824099)) (node (lf 118761685827734) (lf 1022435874480783408) (lf 118761685827734) (lf 118761685827734)) (node (lf 1153060609204256988) (lf 846773497975144484) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1270030489893355530) (lf 1144031961552699399) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 16980091067) (lf 1035930175722520634) (lf 16980091067) (lf 16980091067)) (node (lf 123709890961569) (lf 7674521151578461880332) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 1153049060304551992) (lf 3375389) (lf 3375389))) (node (node (lf 774711505958748292) (lf 1008908577555300380) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512069) (lf 1135030259721994336) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 792711606051405838) (lf 1958059) (lf 1958059)) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3539297) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 1008923970718318620) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 1022408384273760268) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 990869989656068110) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 136347495137287) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 1144008871808630828) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396644407632368042000) (lf 1022431474957811738) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147495) (lf 7231862355198526914592) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1035930177802911802) (lf 1220629) (lf 1220629)) (node (lf 16577405079) (lf 8486430114392524308532) (lf 16577405079) (lf 16577405079)) (node (lf 16711884953) (lf 124809335242844) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 1153022670817132582) (lf 2105597) (lf 2105597))) (node (node (lf 10478164982626875817996) (lf 139646903238756) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140750106329248) (lf 9371954907919625748556) (lf 140750106329248) (lf 140750106329248)) (node (lf 107598678076771388835266596) (lf 7231862344203410636812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 140752253845596) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 15637815465) (lf 1135043453861691420) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301387) (lf 1022405085873045518) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248936113) (lf 8117360107336654782484) (lf 17248936113) (lf 17248936113))) (node (node (lf 774698310208405636) (lf 1035922481221517356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 8264979110216524578862) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832836757) (lf 124805307940896) (lf 14832836757) (lf 14832836757)) (node (lf 13872496543863466164312) (lf 972880884343177248) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14429659287) (lf 1135019265344110668) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 9371981916323250487348) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101305037) (lf 124807858077766) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 140749300023344) (lf 3326217) (lf 3326217))) (node (node (lf 10625756950164750401552) (lf 1035922479140667420) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687948871) (lf 9150593980134220103758) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 972880883000999948) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359035) (lf 1153042464039993412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 9371756731943835041836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1022408384810631188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153052362061512880) (lf 1153042460818767892) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1187857) (lf 1035923580867362862) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 9298086850338686091310) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1022424878693253158) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854497302006923448) (lf 1153035864554209312) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10805780631) (lf 1144027564110495822) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957909034) (lf 9371873833230728282170) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 17181728862) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293461) (lf 103366441812024) (lf 3293461) (lf 3293461))) (node (node (lf 8338730055520019054755) (lf 918833285130780700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 9371954913417183887446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 140746884366348) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 140752253075548) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384581) (lf 95666571690012) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 9298086849239174463532) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532684431) (lf 124807187447830) (lf 131405532684431) (lf 131405532684431)) (node (lf 135256306630834) (lf 1153030366324899862) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 11879456909) (lf 1116991672560844852) (lf 11879456909) (lf 11879456909)) (node (lf 11363716797751741530148) (lf 9372062977818008420398) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777753) (lf 140752723509296) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 8560118002699601379364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269907) (lf 1035951068523839584) (lf 1269907) (lf 1269907)) (node (lf 1135011022429913260) (lf 9371981919621785370682) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345441489) (lf 6051225687487578062860) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178785) (lf 936856487249707076) (lf 3178785) (lf 3178785))) (node (node (lf 1368103) (lf 1135009369000722460) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 9371981940512506298464) (lf 14027399365) (lf 14027399365)) (node (lf 1071986468854513834) (lf 1153022669206519822) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 1135024762163740700) (lf 7046766629) (lf 7046766629)) (node (lf 1663115) (lf 124807187365900) (lf 1663115) (lf 1663115)) (node (lf 2089199) (lf 846761402273316884) (lf 2089199) (lf 2089199))) (node (node (lf 11476885643) (lf 138546786828295) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 9372080991117006307372) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206735) (lf 140752723329050) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 846773497706709024) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931263069331460) (lf 1135009369739460666) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135252279705766) (lf 8265105214304626065460) (lf 135252279705766) (lf 135252279705766)) (node (lf 1802394) (lf 124807723647038) (lf 1802394) (lf 1802394)) (node (lf 17249018081) (lf 140750106181670) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805764239) (lf 1135033558861054054) (lf 10805764239) (lf 10805764239)) (node (lf 4765294659) (lf 9371981929517390020684) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 747674508118507532) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 990906273405468734) (lf 3260721) (lf 3260721)))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 7895990184446622285868) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 1022424877082640398) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906709681) (lf 936852086518841364) (lf 15906709681) (lf 15906709681))) (node (node (lf 1171471) (lf 810743599364210734) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 9297996778346138517550) (lf 11879702701) (lf 11879702701)) (node (lf 14832672917) (lf 1022413883442593828) (lf 14832672917) (lf 14832672917)) (node (lf 136905775456473) (lf 140750106132512) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253401) (lf 963883575726948359) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 7600977394952135344186) (lf 1515673) (lf 1515673)) (node (lf 16980386013) (lf 1022438075651555408) (lf 16980386013) (lf 16980386013)) (node (lf 3260685) (lf 7969930285327948841008) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164750401552) (lf 810743593928343580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217821735768226848774) (lf 1135020364117344334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500754985) (lf 140750105968652) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506491) (lf 140750776680518) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598033) (lf 3359103) (lf 598033) (lf 598033)) (node (lf 11068532859376786292748) (lf 8486340038001930223660) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523106831) (lf 1022424877485293588) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 7969714098252183502870) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 837768495663366196) (lf 5435957263) (lf 5435957263)) (node (lf 3959840787) (lf 8486466139891008454702) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 1022438072832983078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007675) (lf 990879885260718112) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 117656804687958) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 9150548933142830039098) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555735073) (lf 1152999579327774732) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227927) (lf 140749836894264) (lf 3227927) (lf 3227927))) (node (node (lf 55528357437477) (lf 98962757812252) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286983) (lf 9150621006130030886998) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 846759202847375374) (lf 614443) (lf 614443)) (lf 3375437))) (node (node (node (lf 1646737) (lf 98965106622492) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 8486466138791496826924) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074416656526) (lf 1022435872735952918) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121131061) (lf 846764701210902554) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027202705) (lf 1135006071204577332) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 8264979113515059462196) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900407449987383320) (lf 1022425979412856888) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 115457101795695841518534718) (lf 103365099634724) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627467) (lf 1117015860944044039) (lf 12550627467) (lf 12550627467)) (node (lf 12685090993) (lf 7896134317226884448332) (lf 12685090993) (lf 12685090993)) (node (lf 1153045214430691488) (lf 1153006176397639692) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326241) (lf 1044943977818423366) (lf 3326241) (lf 3326241))) (node (node (lf 10847144907794660253702) (lf 1008918473160097820) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638077641) (lf 1144040757645852772) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 1044938477173276686) (lf 8389501005) (lf 8389501005)) (lf 3277145))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 963883575726948380) (lf 11745419427) (lf 11745419427)) (node (lf 5167996939) (lf 9372081032898448162936) (lf 5167996939) (lf 5167996939)) (node (lf 1941677) (lf 1153029266276384782) (lf 1941677) (lf 1941677))) (node (node (lf 1138699) (lf 117656670355484) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 8486511174787770613804) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395977) (lf 1022405086678351898) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 1153018271965249562) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 927843786880041018) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 7600977391653600460852) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 1044959920468590648) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114775790) (lf 140748494979108) (lf 17114775790) (lf 17114775790))) (node (node (lf 51129237069845) (lf 1144037459715145824) (lf 51129237069845) (lf 51129237069845)) (node (lf 17248526497) (lf 8265105227498765598796) (lf 17248526497) (lf 17248526497)) (node (lf 811075) (lf 7231844329804901122060) (lf 811075) (lf 811075)) (node (lf 3326245) (lf 1044949475376562256) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3228009) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1135030259721961500) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1022438071088152588) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 846764700808249364) (lf 17114718415) (lf 17114718415))) (node (node (lf 42334217805837) (lf 837764097616855084) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 810743597149618222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 124807187529760) (lf 14027432081) (lf 14027432081)) (node (lf 17114783959) (lf 1153018272367902752) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 963882479503720524) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1008905279289163828) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 1022438074846249028) (lf 68725987057741) (lf 68725987057741)) (node (lf 3514795) (lf 846777896827027504) (lf 3514795) (lf 3514795))) (node (node (lf 10738679950) (lf 1144050653250650119) (lf 10738679950) (lf 10738679950)) (node (lf 55530505183301) (lf 963883576666538062) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 1153018271025725452) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473717) (lf 120952588042302) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 12550774955) (lf 9371729710346070769708) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 124804099981326) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248886961) (lf 140750106034196) (lf 17248886961) (lf 17248886961))) (node (node (lf 9961593105863866925062) (lf 918829990421299246) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1450159) (lf 9150503890549486485550) (lf 1450159) (lf 1450159)) (node (lf 134155184308372) (lf 1022431475628900388) (lf 134155184308372) (lf 134155184308372)) (node (lf 141303956185273) (lf 7674728328156437577760) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214797333) (lf 1035941170838618119) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 9150503897146556252218) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 124809066037336) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 1153040263674527792) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 1008901980485435420) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 9298276019115222040654) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257865) (lf 1153029266142167052) (lf 15638257865) (lf 15638257865)) (node (lf 3350935) (lf 990906273539784784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 918828888695078956) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 124804502634516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111830139851395718072385586) (lf 1153018271696814102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 963869285229969460) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 8486511175887282241582) (lf 1532083) (lf 1532083)) (node (lf 135804250415255) (lf 1022424879364341808) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065690716) (lf 8560036937906308562980) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1269787) (lf 1135024762768031830) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 9150593969139103825978) (lf 102816283967642) (lf 102816283967642)) (node (lf 12986944727638820388896) (lf 7674512144379207122956) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195163) (lf 1153040264211398712) (lf 3195163) (lf 3195163))) (node (node (lf 99517413499043) (lf 918836583665713180) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 9372081014206750490710) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 1153011674090078222) (lf 1941675) (lf 1941675)) (lf 3408207)))) (node (node (node (node (lf 286731) (lf 3473761) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 1117005965339246620) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1022401787203895308) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 1153030365788028942) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722763) (lf 123154362794012) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 1035922479141126188) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 103364428587034) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007221) (lf 1153040262198132762) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 1008908580038639674) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 9298077846437966217268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950553) (lf 124808529936464) (lf 16711950553) (lf 16711950553)) (node (lf 17249067233) (lf 8560081975002093977638) (lf 17249067233) (lf 17249067233))) (node (node (lf 51129505521677) (lf 136347495727111) (lf 51129505521677) (lf 51129505521677)) (node (lf 17248428193) (lf 1008918473428697164) (lf 17248428193) (lf 17248428193)) (node (lf 57731139018789) (lf 720652912501719052) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 140751985410136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 1117019159478976540) (lf 12416524453) (lf 12416524453)) (node (lf 100344237589254090412032012) (lf 1022398488803180558) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927441) (lf 720657310548230164) (lf 16040927441) (lf 16040927441))) (node (node (lf 81000834017453136196747268) (lf 1008900883457245228) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 9371756733043346669614) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1022431475360464928) (lf 5839151171) (lf 5839151171)) (node (lf 2023639) (lf 1153022670414479392) (lf 2023639) (lf 2023639))) (node (node (lf 1252047976952643590) (lf 1035940073407561804) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1405189058262892584) (lf 9371954894725486215220) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1567305453124812828) (lf 1022431477910601798) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3227913) (lf 103365904941104) (lf 3227913) (lf 3227913))) (node (node (lf 53328528777241) (lf 963864884028997660) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758963909) (lf 9371909873022863589454) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394278) (lf 103363488759820) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227961) (lf 8560226106682844512324) (lf 3227961) (lf 3227961)))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 810742497637990444) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1022401787740766228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153052362330144944) (lf 8117504222524730900500) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 13892706443) (lf 1008901982968873006) (lf 13892706443) (lf 13892706443)) (node (lf 11879686289) (lf 8265069182209072152622) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721043) (lf 140752723410980) (lf 52232775721043) (lf 52232775721043)) (node (lf 9445854497302812360888) (lf 7969930276531855818784) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5972959257) (lf 1135020364721520718) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 8265069188806141919290) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 1044959922884509788) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195157) (lf 1153049059767681072) (lf 3195157) (lf 3195157))) (node (node (lf 12013838499) (lf 1135002771930857500) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 8486511197877514797142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129196200) (lf 1153040261258608652) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3260741) (lf 1153042465382170712) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646727) (lf 126452897726469) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 7896134299634698403884) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967751) (lf 1022405086409916438) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023651) (lf 103364160110614) (lf 2023651) (lf 2023651))) (node (node (lf 11879456911) (lf 98962757812231) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 9298194936729743179822) (lf 12550824083) (lf 12550824083)) (node (lf 135254427492502) (lf 1022438073504071728) (lf 135254427492502) (lf 135254427492502)) (node (lf 1153060609204256956) (lf 8560081973902582349860) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1270046982634954770) (lf 1144031962157006934) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12685058221) (lf 1144016568390025274) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474257) (lf 7969669056758351577100) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473693) (lf 107764756545598) (lf 3473693) (lf 3473693))) (node (node (lf 810740302977712260) (lf 102261292744732) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399367) (lf 1144037459110953056) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 1153018271159943182) (lf 1859787) (lf 1859787)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 117654455762972) (lf 7046766631) (lf 7046766631)) (node (lf 1695947) (lf 1022413881831981068) (lf 1695947) (lf 1695947)) (node (lf 8523735087) (lf 1153042460416114702) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 136348502523932) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 9371981911925203976236) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573325) (lf 1022435873004388378) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147479) (lf 846768000148488224) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 1035930177937129530) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12013854871) (lf 9150512901047276126260) (lf 12013854871) (lf 12013854871)) (node (lf 9150593986187843141784) (lf 15235252318) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17249050849) (lf 103365233590310) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164980977407000588) (lf 139646433263623) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140750106263712) (lf 1135019264605716556) (lf 140750106263712) (lf 140750106263712)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 127555966140510) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 1144050653250650140) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1022407284896333838) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040730801) (lf 1153018271562596372) (lf 16040730801) (lf 16040730801))) (node (node (lf 918813498284261508) (lf 1116987274514333740) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369121227842879504) (lf 837765194913890350) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16443449541) (lf 1044959918857977888) (lf 16443449541) (lf 16443449541)) (node (lf 13872496543863466164280) (lf 990895282852692000) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237139) (lf 1144026464464650316) (lf 1237139) (lf 1237139)) (node (lf 1515701) (lf 9298276004821570879540) (lf 1515701) (lf 1515701)) (node (lf 1810637) (lf 1044959921408114758) (lf 1810637) (lf 1810637)) (node (lf 3178765) (lf 7969876242132420296752) (lf 3178765) (lf 3178765))) (node (node (lf 1297089471455658008) (lf 1116987273641295900) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 98530627489893313900199942) (lf 9298167932724164952142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 990895281510514700) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391803) (lf 1153035867104346182) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 7896044227642150830124) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1022413882368851988) (lf 1695823) (lf 1695823)) (node (lf 1153051262549885104) (lf 140747421237268) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1140973581) (lf 1116988374025961518) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 9371873826633658515502) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1022425978204897318) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854496202495295672) (lf 8117540257918819696672) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14563877015) (lf 1008923973201428566) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957909018) (lf 8265105217603160948794) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 140753059471464) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326229) (lf 140750106329144) (lf 3326229) (lf 3326229))) (node (node (lf 1351717) (lf 927840484519739420) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1117010363385938006) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 1153049057351761932) (lf 909411) (lf 909411)) (node (lf 3227975) (lf 140753058463838) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646725) (lf 98959536390149) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 9371873825534146887724) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416656582) (lf 1022424877619511318) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007157) (lf 1153035863883120662) (lf 2007157) (lf 2007157))) (node (node (lf 14026940557) (lf 1116991671687872519) (lf 14026940557) (lf 14026940557)) (node (lf 11363716797751741530132) (lf 9372080992216517935150) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 66526963769431) (lf 140749300523056) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 1153022670682914852) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627467) (lf 1035951066443415559) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 9298276008120105762874) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 846761401736445964) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211553) (lf 107764756758596) (lf 3211553) (lf 3211553))) (node (node (lf 10846892702916925472774) (lf 1144016568389681180) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270277) (lf 9298276029010826690656) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 103363622977550) (lf 8389501029) (lf 8389501029)) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 1144031961552699420) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 1022424876948422668) (lf 1679437) (lf 1679437)) (node (lf 1958095) (lf 7674539170375017906196) (lf 1958095) (lf 1958095))) (node (node (lf 13624369291) (lf 139646903238684) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 6862999539014284247086) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573265) (lf 1022407286104293408) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114800375) (lf 7674638256163890004000) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268876947) (lf 1144016568860000314) (lf 10268876947) (lf 10268876947)) (node (lf 135252279705750) (lf 8486466143189543338036) (lf 135252279705750) (lf 135252279705750)) (node (lf 14765605018) (lf 127558583386174) (lf 14765605018) (lf 14765605018)) (node (lf 2105569) (lf 91265773846566) (lf 2105569) (lf 2105569))) (node (node (lf 10403111055) (lf 1144040758115811430) (lf 10403111055) (lf 10403111055)) (node (lf 13356277955) (lf 9298276018015710412876) (lf 13356277955) (lf 13356277955)) (node (lf 108203214755541699262988326) (lf 846773496364531724) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309873) (lf 140751447654462) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155205) (lf 3375481) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 8264925065921484406828) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 1022425976594284558) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248919761) (lf 972880883537870868) (lf 17248919761) (lf 17248919761))) (node (node (lf 9961448974183116652550) (lf 810743599498428462) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 9371783754641110941742) (lf 11879702701) (lf 11879702701)) (node (lf 16443482261) (lf 1022418281489170468) (lf 16443482261) (lf 16443482261)) (node (lf 136905775325369) (lf 972865486348337184) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1677910037) (lf 963883579015348302) (lf 1677910037) (lf 1677910037)) (node (lf 2039993) (lf 7896125300132025040954) (lf 2039993) (lf 2039993)) (node (lf 16980353229) (lf 124808529166416) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 936845485825196080) (lf 3326221) (lf 3326221))) (node (node (lf 1319065) (lf 837765192095219740) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 1144027563506303054) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738601) (lf 990868890009976844) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522875) (lf 8117540284307098763344) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335897) (lf 3383707) (lf 335897) (lf 335897)) (node (lf 11068532857727317475340) (lf 9150422824656682041388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61029271347279) (lf 1022425976996937748) (lf 61029271347279) (lf 61029271347279)) (node (lf 974947) (lf 7674584207470803320854) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 918833288956182580) (lf 2214731789) (lf 2214731789)) (node (lf 1482931) (lf 9150548926545760272430) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215151126) (lf 1044959919260631078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 1153042461624074272) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 1035945570965700694) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 9298122885732774887482) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287299617) (lf 6051198665889813790732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 7969930289725995352120) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 1035926877187244060) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 9298194958719975735382) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 1153003977508569102) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391821))) (node (node (node (lf 1384601) (lf 102263507337244) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486540) (lf 9150548925446248644652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074416623758) (lf 1022438071759241238) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566565) (lf 7674566195271317061658) (lf 8389566565) (lf 8389566565))) (node (node (lf 7674638256168252850316) (lf 1144013270325116980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996995733) (lf 837768493448773684) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 1022431476971077688) (lf 15101272279) (lf 15101272279)) (node (lf 140754603131118) (lf 140750106165284) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685090977) (lf 8265069198701746569292) (lf 12685090977) (lf 12685090977)) (node (lf 1153045214430625952) (lf 6051252709085342334988) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3195173) (lf 140750777450566) (lf 3195173) (lf 3195173))) (node (node (lf 11342766243) (lf 1035940071326973980) (lf 11342766243) (lf 11342766243)) (node (lf 15638143177) (lf 1144050653250650212) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 140750105985038) (lf 8389500973) (lf 8389500973)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p29381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c8b2c35b04be0be40c2889a9047184c01f80431045458e8a485c5133a184c4c8803f00861a9419f831d064619b416f86d111f6077c45c8823859a09f42f686530e0215dc4d489810d32208c09d854312cd458643490a8a2ab4554163914ca2bf207441b87a6a2bb077c8ab515b807e010c8acc2bf048609f28aac8d922aa455c4c891490b660cfc1cc86830b060abc16688b90bf608f42c9881b108a1e4412d5155a2aa455e47d913b8d1244ea8aac99103be22e4166914ca277010402182df2275454e0ef8cc0a2a3084466f512580ca4494058514f867e0c728a6c33f0731452e01f80430c9e17b413e51498d0e45028a3c61b0b5d451602080450992132c27a85250ac1450e31082c70c9d450619f86a50d9d208e01f804305060dbc47d827d0db608ec123891b06ee1bf416b88610f6e0d523f4c823108a1fa289fc50309d544f641b881ca2770cfc18751398a1e13223a0c04910961d0406051378c1e166a89ac7f1106a1dea397c83d0e5e0192899c7f3036a1f1c3be5131892643de87b8064a1fb019487e81e0a25f19fc2fb8583061e075c2c986e3225b206c4228854a25713940d45107a212441c36851298fee1d664258758a20f057c8835127836a443e887875c8ff31fe43a7c84d0e9d4496885872c8ff71fec41e91238ef206f2890c14d20c9447e081812a8e731ebc3cd417182e21ce288ec3d10901446e0298055064944663419117908a20e433347a390a61e8a88ac83d0ff5444e3ba911190961d02887c83d0ef1443619f86d0a217213439c510982c2441e07c8084a20b014c02a8320a2070cfc367510181f6021287fc5150da143f63bf872ca1f713f4398c0650e621ff287bd0f70e5d43e63fd90f7907a1fba87ac05105591e0641e8780933326544cc8084a1e703c404250f182c60212877c50309dd43b616982d1010943ae15f90e98c420aa226fc14302a2137a873c21903c143961cf84c2a0df14e483747f5908a1fd2871c0fd010943863e487bea1bf20dc41250758bbe41d43dd485d90ba1ed437bc6db0dee19841aa50dd8a4a146a86dd01f109d1f7e3ef90d990a6203283bc58520ed435e34c860f0de943561da859a9fe7180c7f950d38a521804053900ea1a3126423d50cf87f20212866c7750ecb212c3b250cb8ef643263988064a18f17cc29050c58ef21ebe41e87ae8f67201c3d950c389fe13ba860c5a70b9d42fe3108652906320c42ef46ff8c3a1bfa85ec607082e42b285dc6210549427617682ef213a148a85cc5f30a3542de299851a8e4b1c9442847298e52213c37150b581a211f2855d0ab0fe91bee36d86faa1670f2c7f050158c2a1bea408c4111fb51f9680a87e48e4f1c9c40850a78bfe429c37a5099a13241aa858c6af09e542be357813b064942b630f85f4a157211443144158832105401946e18db61b8483d90a98db61a6430786f68b4316142d050a7a0f61b9a852c5890b1a0832416c729105a177a851c6e92143177c427885f1059427e38a868b0ddd427620e841b0065426e209840f006542662f9907ca12f05ec1b150958a661472849d07910c542462c5858d0065423e1738366a11b1044291508b882241f2844c69b0a8e1bd23f0c8370fc1421e111821d1de5421636d86f6a0d309348344dc39d8a392c0c58dc2a10709341545081882e41f283fc6af02760c7a83ec17b0a4541ee833885ca0f321144115077876a168283ac837106141ce166827aa0e31abc09d84f28deb1b6c37a453d8a7a41be34586eca0db15b40d4506b85ce41a60bd8366a0cf217c4274797906e1e5a832c33300ca1ec4398c8350e6116961cf83ce853701542d2829b0419418e0218225039607ba05ac03f04e202d2830c74f02e321343bb416f82e200340b7505f81be06ca82ec10d0ce9416e1708360a0b30b7c18f505780820b7c17581249fc31ab47f050558ce213aa829c04102b602122d4c5890b5217d2828c1cb03d9413e347830c8743015c1d0840d0799413602a8243048a0832825c227044a09ea824ccad07b632ba823c1d104a9411602a82290109410e0858124a083087c196503f8216056c092503da05e02dc81dc2430c1640e620885f4a06f015c1f98084a06b09dc817503382160c140925031a05e02dc305827aa05f00fc05a477f909a1dfa3e9c84b0fa540b634f86290e010d361a5834d010940ae1fe8084a01b05ec80650298a66143c2be48338a6640023f1c7e30bbe1c9c41950278c561202812c17502f200ca811cfe90a46408620d83cea03f217c3da501d896619d280dc20105820aaa80cc1bf026206a280bd0030ac1405642f880aa02704ec0d55011835a069a807c485080610c27b8c3731fe53dbe7b78daf084e3dc2806c24706d60d927fcc6011ff1402e36d83770c2e090437d8ffb06b13fd62c186830bf63fd2804c13b09dd401e3ae883d0e8940161738674a0073f9440546f18e261bc20f4c1e90109400620b851a9fff10442904ffd8d0217fc3714fef85ce0d821abc3570cba3fba7fdc8610f6f214c3db4ff9814e097a7fbc2d706a93fd60ef85949fe714e43794ff1890a15827f7c3590baa1b8a7f6c74110961fb27f5c2e706c53fa620b85229fcf19e42fe86e29fcb217c42e4fe38d161bca7f0c5890c4a082c2d84fdf87420f527eec6a90e0d3f6e29c851a9fb3150420183b508cd) (ReplayFast.packedGroup 6 0x1abc80448378dba3fda41ac04b223d20c62c29136905f181c8b6482b8c0e458a414c2e7229d209e01d90e6903f056c819459f8b0a167a1acc6dd06b116462c18590822f00e408b459b8b0a166a0f1c03b03c5079601d81e483c300ec0f043ab807a0eaa1d4c03d075102b601b80ac815f00dc05740a9806e02a2055c037015502c601b80b08257012c095412f809604ba096c04b025904a60258128823700e408d40bf809202fa061c0490185030602480c0818f012406340c5809203120fcc04d03f107ee02681fa83ef01340fb411d807204720fec04d03f9046601c81188773013c1dc43bb809e0eea1dbc04f076d0ef602783bc8df31b6c37c459d8b0a167240cc8531031204e42f881e8f9f20d43e74783906a1e0a39ec8350e791e7641a879c8e8f20d43a347f1906a1fc23ecc8350fb11f5e41e88268f9b20f43e6478d907a1e323aec83d0eb91d4641e87508f9320f43eb47a98f921ea23cac7c90f291dce3e487728ee3204c3b8481b906e20c2404c84510851e9642287a4900f211440d47c78f8e2022400c7c710011f463e387d08fff1f1c41547f38f8e1ffa3edc7c70fe51f2e3e387da8f83201c414479f900e1e7a3c7c8070f1d1e164038784802f213400b4789909a1f2a3b3c84d0ecd1c8642587208e6b212c3e0473390961e22333c83b0ccd177e41785de80cb1cd4032472d8e660192395c72d00c91c8e3958064802f1c8c00b50158db640521aac6dd06a90d7636e835c86b71b741ad46e98db21ba2373c6d90dcd3f9e36c8fe68dfb1b6c37e45938b06164a2cac5830b29408602b9020a1b3162c86c51478b12451a826c499209920963028824a0eb181483a50eb848643aa14dc227053502d607a80b48b4b015c2d250898c2a4222828c22520a140fe020903ea0870104821517b812240d2106c05504190f4602b83d087ab015c1ea43cf80ae0f3a1e6c05707990f4e02b83d29fbf015c7ef41ed808607b205cc03f017102de01f80b683ab16340ea43a38b160e8a092c0410249034e02880d28b6316242d840bb807e02ea2d7c5890b5d16b62c485ac83d7010c0f541f3808607ca0f7c04303dd07c602181f0876301141d84ffd8db23ff26c2c0431b09456e303915aa14b0154852502d8e1640b2390c721002d45e604d85f4a2ef3d3c7a386b31e5545d61e8858b0ce945ce33a8113014145c675e8f890abe3e3a050c5f10bde02848484f199ef6166478c516f8c1e16728b5c66b0cde1b32742c58904163a128b0c5fb03be096a8aec05709d911a6201848508d143fe34390fe97bf1a6434d8bde9e43380c1448f20a297452c2a285431759452e5db854717a5452674381811b4d44e635186870a061b4288ec6170c1e2bba724c02d0832447236bc68722711b5636a86690dad36fe6df8e4903163b0286cc3f107ee0e8a826c61f081a11f2729c6870ce938a6714818d031e35a2714ce53031637421a0c6a50b9a0d043674d8580da00940f748cf9b0a38a40c88ec0904b187c24c865286871a941a18131063d1efe30f85cb09361932033d13b00cd1ca63df87c922c1108636c872880cf019c163842122b61e4619f882488430b1c12682e70d4a0cfc847831f03320e62033d13b0f22019c34f8421117a23b446e88ff0bee21fe33f885184821b8a41cc6a5229d1b8e1bb916a88431e4403386e3084120961ba83928dc70cfc12b837522b91086340869f00ce1b6401f804300ea108446989131162265416b82cd229609f41bb8617103a16cc8268ff713121eec3dc87bf0b0a1a6441b88450f92209441c88690b36199c37e84d912b61a9419f813b064510862fb86810db200fc021807508422284166827d0d4a0cfc40e85ed209a0e644398653063a06b4241866d0da213d42bb88cf0a561b8c2b390d910a1108634f8067007e010c03a842122920ddc43f88baa29300fc0218075114e21fe166827d0d4a0cfc40e85f3209a0e6419186e18332148a210c5f70d021a7c033803f008610848a48617059a09f411d87eb059a207434080670dc20cfc0e283988dc32454487887f0a561b828b6c2cd050545ae30b87eb8db21faa8aac041008a45528a4c6810db2228445388b11fee17dc3944421932a22ec166914b103a16cc210899e80cf019c03a801d229145a633f85f722cf1b6437151658b123a128b1c2cd048e09f28a4c6a505ce453c10685c522911a7e34f86fe8f2720dc3c9515d8082010c8abceff1c8e0bcc7ab51558a1e131283ac03f008a129422a50678c3e127423f46e58db21b927fbc2411fed3a162e286a1228d0a4640e81f5055e0a4242ece311b220614742482383be3bfa40ec5c5102f186c32747eb8dc6419c42e47b5906e1faa3d3c7a71b06061473e47a782fe062c6bb44218bee160c34086d9007e011448f87a711b6090416b835508021ed442f8817109e164437485250842114c49b47298e521ed23d3c91f11b6090416b83550c2641d23c8d1490b8a26742d98991104618848ad88b9058e40b44d4915d22ae183c34c86db0bf6160c3418593102e206c40e885f108a20dc3da881f0f221e9c2ce81f5054a08ec126891b05ae4592411d15522ae0cfc35288d900ea019c8a485c5003a08348b1899d0b6626442c18683063a0c8c33682d505ce1b4448d86dd0482208c45c85fb0b26205c40d881d10be211441b87b50f22)) (q (ReplayFast.packedGroup 6 0x8ac47b52bf809e383c8048df5009a37ac8ba83f107e6458c70990631c36381c4c78de691ef0fcc2e744c18d0e263c3598e0711ee130495ec2f31bb54aee0848124a5730da47f552af8d1e01346f58c4b255d430611590c0931f1acc2c7898ea56f1f3c3fe52b585e6163c47752b3882e11f2274c4e90ce94ac63bc81baa55f0c6490a52ad839607aa955c0f5205d4aa6176825106c14a9e0ac8124a54b057482152a39b723bf412c8f2ea543181425380f308a14a7e1ca864b07214a7632186370be94a6e02980510355427643a887320fb05ec84e907ca00b1a1c8025299882214d428f461d8c3a3f7294bc22f03e545b62fb85b522d9471e2c486ab238d4a562648449098d4a4e3a3876aa5231a9418f528fa30a1bd2946c68b1fe5195e87686558cae178432a484b8b0a212a945c6e9229f453c35a52898b361ad41d984f509d5189e3138fdca2471cbc89150058d4a4012943c40308cd4a1641989c2a0fb41f40bd85f306cd4a0e38d85c522814a067f290d6a4ff071438f8398a4fb0dbc185527ba4e6273a93cc2df24ef1abc18f48138d6a204c2cd5275a10a17641aa52738e2e142e301853c838307042858580a4e34784842526f846207ca936c3f9076126f61da90890a8e21943da84668de31aa490b4371a4da49bc4e789c90d0626f433b853906e21bc2936d26d139949be33f89c8a4db19ec4e4526b88360ec28b6c86510c644f440485930d6e075c8b652698ce20c2a933c28304fe079c1248032a4cb45a44e452638a561b9a553c67f0d022a9a930c3a50a4a130a92fc6a50672416292ec68122cd496e2e680670109496614781f6a4af0bcc0f05255876e494e3e5874aa4a318941525247a48e1c8a22ac1030235113622a85e5089944ce07391330919493e08b832d249b1ecc3aa42a1854246ba0fcc59903f1492e0739122a493001405552478eb204a221fc43f0761491606f80370096040c39592438e9e490231dc18b016118be31d862f0be949060c58118a47f04140bf81188ff71fec27d523d8d960ffc2e7447f8f961d8a23cc47908fd0ad6396879f056948ee2af8fd0a47301fc28b503180f2145a7e9d0311fa548de094801303ed48d63548702a46719a426351af8c1646ba918c4db1cf148be0b085168e8302343a0522d87be1cba8f9c2df23e548ae3568625041616ba914c5e50be609ea913c437088e17d2191c21b0076012c0a190c886370c8c338831aa44b135c09547858392016402d878f0f661e140fd83310b6a079225bc4b70ce9488e23880d2a443014c02881a8a43f12d428d521d8206046290dc103243304648ea8834a42f0b7c33a4309846200bc82e830903dd0c5608b800d01510c4618a83110ce9485618b8674a4271abc2775211820a061408c520f873e0ec2906c7471009482e04880b6a413022406080ab240f442c3a15205822e4754095520385d600ca248c4910e894806083816d02561d743b451ff82da1d9439b46f79fca407c37b43218ce619bc19051fd8dba198c40d87bb10ca1bda331c65f0cc647ee84291f99ff60d528fbc09301ee02da8fac22d03dd47ce352831ca3e31d7409550cf808a433a8f7c3e70abe039c89851ed8d1e13228f5d12d0b2147a604680c09e6f0f9c1f08f3689231d74094448b8916017424851e78d5a16c28f2c61704821faa3e0c3e71a81170e39687c10b85478e0898032a0130fb480451e19012218a8efc26d03d94776022803f089d0b662ff86e683b30b640ec82f8a3b71a9472951d9a0f61b928ebc0f3017547563a7875aa3a703ac05d51d18c2e1bf28e7c6790dc9473639e8752a397082c19251c98bfa1b9a8e3c68f0ce9471631186ab079616b28e1c1df0d06164a8e0c337237f0b7c82751bd86d20e528d4c6a5235146ee19f86850da11bbe34a91168d1b1a341b886eea3730ba410651b785be0ce418551b5848609fa8d9c243055146c615781ad072146be12185f4a35b0e3418f51ab83be0bd28d4c68722190d7e1af8674882b10542fa470b8d02469a34fc70b0d3d1c1e3148706a34f17fc37451a58d021ba28d1c68906921b428d0c25306c9467e34086e4a197432c0d9519d8cf2439a8cdc5f304fd466603e83b0a32f0b5c1ad50f7864e1ae2247c3e9044643dc247505b8bee19fc3744247848e416a8cac1e704f540f6208903ca327125c29a857ea32321643b88194a0b70da482d518f9fb61794837518d8b6616b28c5d07b0de94626406880b0e4a3f9437485d10de9461e27a86b4a30b41ec8b3518381e20aa28c0c39f0799428e29390e7090a428c42c517f87521f440324813902620fa8bec8090b661ad28b7c537098545b6193830aa2c71a1c28986d0a29f1c9442042cb88060b2a89bc15b02493b9682e81249d5f3b9476d86b31d5d408e396879f05713f5e8118fd6a25f1e241d4512582561d6439142c5858a0b04042511f882214dc28d47058c521c12873c52721ab17f43744843890a210a853d0db06b1428e3938560a07b14d428d42cb8db2090485142c985960b2404242bb8e5a1e7c15d503389ee1ad21aec24106b911e62f58478a0633c8c2cc8fbaa0473dac3598fd0a0130e7c1e84ff7806e44927ecc6d9225d392636c90a690bf00847244853807e40f2426c03f20610d5e36c835690971a7486a484580ae408a421c6111fb120f62c2916e9077) (ReplayFast.packedGroup 6 0x13f29fac03d0f9a1cbc00583a8a7e703d49e553f181ae0224230855726be3fb424653ef8bda17cc24053ed85e604729f5c0f7088a482a9f4c42b24114f9e2f085ed04f5009e02280f70882021401383b0a05703c4069409f846a40aa04ec09f013a17d29f2c5a308de0f3a9d1c0f727454f8e1718032a7c300c40f653df81e212b2880c15522014ade95b83a8885b100c216527d85be49f29eec58b0b1219bc27593db87de0f3a958c0d925614f6626284c30d1e410a9ebd1e9020e1242818d1110eb203040068128855701f481842a3855617b415153d595da3f845fa53c984860af425b827e90d31a949e446fb90d21bea9e9c71b0b8a1b529e1d3c308954f4617393c8a79f0cdc82c53cd8cda0c7a9e5c091205d4f2619f831ea78f19e494753c5a2962fea9e1c60b205e11329e0c80b1fca42229dfc16d0eca1d32986c10326194de61f0839d08b64de290ec13f2439471e8e381248dff1c3437f53bd8cd213229ddc25703e14ee6198934302514ede1758112a76b02249da41fd851e07f2086c10d20fd4ed606b80aaa71f0e749c753b38a9e15229d8c1c903ed489e91380b6a75f00f41f090c8a75b0e741ec83a8a7574bac055505d87e20212361c08d26b11afe35f86c320b94ea60279122a74f0fbc23883cca74b107c24653a3888202da988c0f7262107f62cc81fca74305fc0da539f85e64d22141c3ff273509e613c85e705054e76178832ca73705849aa52b7a56e13ea9ccc449016d4e5e07980b6a72b03cc8175393888212b29c8c08b01554ce60a39338a71f0f6c1db51278282449c095538d846e02129c5c14304464e26094833326871ecc3b0530d827e4d0c986538781124e1606b80c0a70706cc8628332a703058c822537f87e20f329bec77703794ce60819338a6f7023c07580b6a6f3136c1db5377846240da9bac48d0fde1fb43e6911107520044060537387f615dc28b5371809e48b200dc01b0046021200cc019004202129b7c3db08b6123218ad10b06294936926811ca6db10ac055536b87f603ec2565369801a02aa9b3c04f073a45fa9b2c2370b9d44de31185ae86070c0c89b523f828e48fa9b1c303207d024e04980950be94d8601c81bd0eee1de43a7872f000e04629afc46101814d7614780bea55b0894956535b8ef206ca9acc45d01814c7601c931c859f181c167535781d640ba9aac03f01e60212239c46d08e617d214ec3d9073a0edc1d487890fa90a5e14b829d0be94d4e08282f3022d4d4601883c704194d3e10a832c8e5b1cb49a6c7b3065907ee02683df0b321cb43c781faa6970504083912702511fe60a581190ff213ea9a4c21b06594d1e01680d2a68b140c34384c8a43304fc081818724314d0e8ea8118a6831f648648003076d4cfe256933d8c0a114a99dc099052e034a99cc18d266f06d48308118a05703f48155335807a0f8c8645333811a02fa998c4d7190518ee06f863aa65f35242aa8d52a65b025c8485309992e157c64a48efa61223ba140c5f105014c5e98b8cf8a65703646204281850247d413f53298cd64c9e1d284c8a64b166458a5323827e4c360818128a2a34c3469583e11a8132ee65d915119994c8600981e0a63f053c0a38c62a63b43243a981189ee318243358f70a633010c01f828091ef17c4339858d0cd609fc13d88f726314c5686486b326294c6e04580a8a3eb16348fa453f8a7e0ec298cc30d03dd4c5e62d82f319814c563d88330a627343c2af8d10a623111405b4cbb843a085c65d530f807a00ec661530d87d20f9469150fd839243f2985c0df01ce308a512d2e914490c563a78314a613008403480b6860b0c1495753079a82157c6a45305866e4aba66fc08f01a533466688cf10426337a668c221042e3342981cd47196232d42a98cae9a8f351c69d85551a7d351e2af85571a8d4c06631855f18c14bfe3af812aa5fb32ac0bf8c90a5f732bc0bf8c94a5f3206c3dd835aa5ef063463f52f583320c7a979c12b25e344a427d52ed83024bb295dc15325754bbe88880bea5db037c04580a925d705c40da52af8b1a4aba974c589144616d451052e7984a1acc60c52e59a061acc6a24c89991a32241798c4ea5c711c41e752e18b1e32aa96fc14102554b7607282baa5b7013c0258c78a5b302dc0148124a5af19bc27752d5819611f2969c58d10fb08c40f742cf859e194a15ac289056921e643c887d01094b4621e92cf87ea0ec2966c22b06394b2e0aa831ea20b19bc339910491ef010447b52c98cde19cc18f52c7999a31a41798d06a58b080411c472986ee1ca441b52c3a586309c0c58c64a58706340c78c0aa58332fc2c78cfaa57f058c0428233045e09f295ec0f709594ad60bc817521214abe11781eea42b051c10b9244a183329464f82f318a1320669a8d4709ae320270dc2bf0c9d23de08588ef81224242384c7090dfd1cc61f990c0862f012c18b8dde8b571cc427d44c18e5a1ecc82044b78bc2179c1544317809a37ac625804f1c1e0c5c2d59215009e383c0268deb062e169c70d85ab255e312c336831320c637d46f384c11c2612dc25d8e07256a376a18bd2af009a37ac0278e0f00a6312c18c8317062637d447784e509d244e4709906311ee379c2608e1a91df37d40268deb009e383c8048e07257e1a1c8318de711ee386c260858f1c2623bc25d92bc91ef))) (q (q (ReplayFast.packedGroup 6 0x386e30386211c35539e30a9440a50f0ecc2429286882b187c20a52f3828a4bcaa6ec68f0986131c1d794dc90fb072c43e54e38b0617e4a7154e58762132aa71c6dd0c2e090440d50f7901243dc1c854e1893a15faa6fc3f7099553760918084a85b090ca1953e78cf617e42c951f78c0e0b3413c93e704f647dca1654cf8c56533aa66c4852999536e06882bd0c5646caa66c529299a403aa6cc2c724fd535e1218621057e0a92a6ac4ef29a71aac2d254d189fe13b427786690d56169426454cf81a20a9aa66c1810ac9214e04988529fe315147f854cb879613ca37ec6030e2a450a2d7c6150a8e1bf229ac5352995141e2f285eb0c9d09be35586250b5d0986130826f0be907060e085810a0e43b21e1c5c70d56186c1e185aca99712942bf5413858e504aa64c0cd0551531ea04918488d7120c23554c5a0f6416aa61c6070c9d436e1aa90db0dd147763028045007e51d48ee54c1808a00fc22941b98cce1bd20dbc1b700b206e2a5fc3fd095952f6120882ca9771b7411f944188065102412c2cd104951863569460a97302449cb54b785ae0be28afc1df2386457c17c50bf858e42faa5ac2d70d2647ee1bb8617048247eaa59c0d10c5652c685a85f3055152be828831aa95b0b7c19b831ca957093c156482d8c32100c41654a9835a0e62a53c69517e9529616382a2a94703440d454a1a21e04b2231c5ed04fd102e30b93c68813181c13e43518c1e16141bb90df06a20b7416d881b0816102423180170b4220c43c5821703ed527e103831ca93b480ca4dc41b0a45526630a85ff278d525e15e827ca843507ca10851aa92b0b341c854938b6a20f2a48c60704fd523e2da91c28b43183c2d0548da032406c04246e3847e17fc371548b858e0e42853d0a70dc9522616b948784820d6a260c21f0981521612182bd2869480e1749202a63317cc20d841d263200caa41c0b9285e025429054818bde146aa3fc5850c224282a3ec4f307e24082129c0b9285e094c847547b81a20a8aa32c61f093219422ebc6db0bad49d630b9084a28f1ab48a3503b844a0832333c61728c9176e310903a8baf175c333911721c2218c93a45d78bb6175aa3cc1a9034a51de04b80d2a8cb1854567540da81a20daa0dc621283505f60be94649cab3b7c72a818b1ba5477603b8045007e01c499f91dca88f181424c9446a8eb1264a39c40d089d1f8e2fe8b8e885b1f8c21654718d4e1c1aa37c13b03513ac66c18eb3084e3ac2a36c41108a151ae356831c8ddf161437754698b6a2e72a33c5b30ca11ea63d4885aa23719bc173908f02ee446ca32c1732121518e2f78674a8c3188c2d6545fa7c619d2a2ec58f0755516e1f4872ea8b31a842d642cb8bfa186416554578b6648aa2d8c05500ae16c2a2ac5f304f9514e8048476a8a3072c106544fa22606d29d5c08b01be06049d5544d820a045aa13c2e9284d46de20b90b48d131a248db40ff819203faa25c16706b538ee758818b1c7551260fa83270639177e40385dea83b0b8ca0e524b8e5e492aa0ec245283918a63148fdca88f103422850398c0a40e2a22cc050b6a300212ec0a70c020972a21ce411b6e062c75b54418c02206aa1fc1911d6d50f604980b69b7f03d405d4d6580ca1f6c24648cf9b7e233c0c6818f1ac950ee02b83c9006550e6114820ca86f17ac2914fb9876a3ee2a1ac20b24a1472e35691caa86709fc9bd91b2a86303440d350b58c5642d2647c24d06cd306e60d8c8f285f024405c542d859a50ae3038652a4d319a49345195848a4652a14c20b0d5a48ac18e85b3064e1adaa13c24b040e0752a12c5f70cfe164aa11c3c708ed508620e8032a83f106c28d541d83ce075297cc6dd25f1502e42785d928150a461489164a837090c30385f4a8333f8491583f30799505e0538d928f2b1e5442d5185a30a4212a0ad25d21b620daa09c1c5072d458616b823f06aa1eec3dc87930f4a1a0c0ef916105ea0abc1938392a6c3051c9b0525b8b96496a95bc3e3256d504610d934ca487051c9215337828e4cda9b3c3d926cd4ee60a193b883f7085c0fd48f78bc623da9a0c04f2681493e0a4924ea3df053c8f7517580ae45d29fdc3eb27f54fa606b93e8a24f041c89353f782824d220fec21703f94f1e34993c6a743154499c524582824e8291ec141248926f630a89bc8cc708dc91e45d78bae198a9f6c3eb27ed4d7e0a493ec804f0fd4013510180a6440293ec33724f94d4e0a493528d870374361535981ba4d6292bc0dd26bd48960a2922491df00fc4775241828e4902904c0d7241107e610b81f8a377086c92b47138e2646ea9f2c231280910fe1fe843ea6e70fcc9f2536b82c24dca977c12123d947ce2bb936a8503178c14051df867247ca425c6111095427611691de907b1a6441e4835827e20d2418c699106120a63528828903f010440f479981b60ae49778798937f42744df5357811e4d5a99dc0ef26750c5e024831699bf03ac66f518187da46022d2c3ed0b4941460219050a81f18ac06882aca7c70b949f151b5857e46d2a06d0e110b61b92a05d01f06a950262e885d523f543c611990f0a80f03dc05d540587f2173aa01c04b028a1cba0f1c2170b1e07240f1517981de034c99d9178a803004406153ff8bca11f29fec1050296061c08c53fb8446054439753f98c0e19429fbc1510d66) (ReplayFast.packedGroup 6 0x507c812851ca0bb1714a2c47a9a33e1ea417c501b80864dda5fcc71b22812fde053919097e3014c02b84f297d71abc174867497a3140c41d4bb589a6135c73d4b67816e02ec30380929657015c82e4ae98be6179ca604a898b4a13b24bfc0650e5e1f2c3a29401077125f611f837704df185c137497b824e07d418d4979814e36ca32cc65908ce2fda422c3ef07a11fae34e90768cb3187409a462b8d1e17bc20e945e8baf518c29145d38412479a20cc419019e12022d1c5830bee42848b4442188420d6a219c595100e21548b4442f8866174c21743518b12173a09ac1350bee2faa09acbeb17f20d4484c8b6706ee2ba42d18bf10c420b1c8b48857109e437c7f2901f026a08ec15482a501a207d45da85a121120ecca9741358c1e161484c8b6706ee2ba431086dd12fe25ec40d813508022ed485a80d109361284a4645a3a90a1ab4915820b15122fac2d994ad22d22cac42b913d23850d465fc83510c2a2ed43078bf10c2e2ba484c8b67281625ec91590b317d62f4433f869b0bae0b54a92435197f242645b3826f048208fc5748a892a5a213c7f290a9290a2fc2137c7eb04de19748fc426fa10a19643f54135a1ae1a6484c8b670dba25f44bc835106b6059c4bf897b0c562f4441d90710a460fc4422820b04de168c2f981348c5725ec8448bb5082e18ac85a80d129e250c480d81ab07de4402a99c35b02ce148aa98c525200154be8388bd0aa5b45a45f542ed846207b2128c2ed04a20d9a8c8d1910e1554ae95d831ea0ef184483b509785c2425aa94c41b0745469629685fd2349531e0488032826b0a941628135067a0c6aa05c6650cb617642e8842106a95026a0494c72816459aa93c1a5012e06a2a92c6ad0c4616c410580d1236e472c1518131013d3f76347804300820c3a5b6c2df16d91bc63478fdd0bd21bc2a80c40d2a01548e2da884a90271a5c1da8611102540ce34b9032aa430fcc1e7551f8c26166a8dac607236952f636e94bcaa3b073412a52898d2a4a22a8dcf390b1e3bc2a8cc5411425532e82390388797188c1e594cb033e12024a3d22b128d38ee38f864c9b6338ec6d85517907641c41f88844906316d441848138b6a204aa12d4250659544e30f8476a99f05ec7ff54c584be038412d54b18362064aa12c5bf043650929a6d34d0ec1512633b866d285150de30a861715614316862832ca81f48ac570538d8d36286a8c5c5cf0ca9425e1b49096859714b4165509fa86e3f72837c8551012215c86f86950cee19b4334859d28921ada80ec621207118f631e85f496eb013c02685a096e70f142794b7187d21cb25b6c33720fd2d963d8832c96b71c3c91a4b5187e20f425a2c2cd29212ae6811821f04421ada52ec3fd2719245620b94f09023105c7ed41ff83fe119e7ed85e50e2a41ba0ffcb7310222dcc2338b6503fe2d6c48a84f509ee2dc44f8c71b235124565b9846716ca18745ba81ff16b61a6c2a189150ac2120c4f8884f299d27c65b9846716ca18745ba81ff16b61a6c2a18fe521121bd45a88617236e2ae248ad1890cfe2db2408c467122a2d92233c81108ce1c3c5ba481188ce48d45ba4713867e1a94368470982620cf418f446788ce40f45a2446796da07fc5ad883316a227c4844852d29890b0e34986f483ff07fca8a8b6483ff119c5b9870916ea07fc2a282c30e262dc434986f510ca1f842338b7310222d144f890d314ba245e3048373213d1c4e2338b730a061c4a48ac52b13e1119e233911f1689119e233861d16e9119e0ff82c30a8a119c5b8869323164672233c6a303fe151424284030586140c27595130766119a384c6a70e1107fe5a8813b122a245c0ff9071215e0f1417582e9281d07fe09d86af122a245c80e822903fe41fc17584f3078a503e01980cf204a06aa80ec917122a03e4852820d05d21abc41d901d200103e609d86af01a206a407c940f040213bc0b0808507e20fec23c540fa0e242bca0783c5049e480a07cc0d10c5603ec07c94b0aa2b13fc41d55138a4e1c94a67d05b16d90b0e30682c31572185c7ee8b74858751c45ba861516a246dca388b750c2a2d4448b891501a20b0c09d81a92a260efc35784a1010a058427742c3aa2a51c45ba861516a20b0ca8b8201299d409e0688417204a0f148135517a8e22dd430a8b5101a2245448b824b27de0f148125515a8e22dd430a8b5101a2404aa89c4ed08f20fec0b084a1010943f610890fca46f1d743c69236817f022405f46ed84e24fca342c6850dd954461fb804500a203bc878524581b249148899332aa1f056482151dd88224772a86c6350125542e27b90a28bbb1774218512da84a44b482d550982064c72a09c71f2825523e2fd948ea8bb0f94a2e543f831650fa2d7c69b0b5d477683a91dc8b431a642d054758c0a51d288dc5f12235470e2fd91c28e271a94389468d8c061a32a83d037010a014423c5247809a491a8b6c67f22d9119e3f38466aa0b51e407781a89c5338a476e8e2f0322363aa81c3fb0959540624c8476a9ff08b41cd54fd8b12186c3288093059a4aaaa7dc51b200240823efc7df0ac153e60538a76a9ef01e4256468d8e2a1a32a7ad42f017253ce20e8522a9e30344813442d880610b2a77c08d240148160819204a9db09041aa54cb8d56532a7f1cfdb0bca3f8aa75d12d0dd153a62d9848327f1)) (q (ReplayFast.packedGroup 6 0x53482082590f5630ac39a935721060dea154c4f904ae0bdc88280270cde17a42f8867311fe0dd4847831f063a043c84880970b3a0aa455790a50456420a2cec5890b1a264a27cc575004e19ac47b891d1346162454b8a950cde19cc2c6831d03ea265c33f85f70e361c7c8b48a9b151a215c42a8695227a437c40486b50d6e16442cf859d206613e40a89425073a18443d589a78fa60eda4d1c66f0ce61624335927d059a2cc459a85f70cfe0c7c1cc92bb0e3645a459c885710aa1a5489e88090d6a164427a9326923b2cec93e8a9c91ef15d401388f705e2441433785f10ce616242c6908f201a0c7c18e810f11764aec84892c7012e08ac10682c71239265e1cc899385a20b1c10648f78ce619bc18e831f05e20bdc2ba80270cd60dd495d82cd258e0e64115871b06a20fe41ff84c88b6f19bc2f486730bc61944329871b259a0d4217bc66f0ce60bdc1c845758cde19cca46858d0b6e15d40138d190aea19cc33591050cde1634176823111ee175a2bac66f0ce60dbc828831c865f19bc33586d30c8a1b42013c66b0b662fe401342b3994a328c1978739056509ee22083b083d334cc2ae8d2e816716242c584e507a1009e01385b30bd2178c4d186510c9e02cc1fd857503d102ce2d985e30bd2268c328952101662ffc33c858917fa19bc13d84a907de126c2518bef177e2e6487388570f6a210c2758bda84f7269c2d985e30bd2268c327865101662ffc4ca80270e3e2fbc13d86b309ee2f6c96b9101194a1554682427b8b66178c2f4865119da09ec601899884f716245fe85bd0b76265c4c9866f0ce604f460e8cb101ca408c142827a983b19bc33992ca980734042c48bfd0b7a16ec4cb899301aa03ec07b84a7196230945cc814d25ba029c86549a7934602cc01395210b66178c2f4864f0e3e020c5ff81e90b66178c2f4864f0e3e2fbc04186510b16269c1d8843d25ca14ac51649a78b66178c2f486510cd6130c2648c030a6e269a601c07f0cde19cc335831f063a0424112927d0249269e5cc8a95145a501c05392e69347009c19045b7845a0b340f640b3804e02cc190c66f0ce60bde16882c704f7429418e40b3804e54842d985e90bc61944327871f01660fec0f4c66f0ce641fc3848516826b267c2da89a4816716cc2f185e90c9e1c7c328858b01660fd41d8843d088204d42da92e50b1209ec5fa41358b12300c4d189a7026a16e42db81e904f714ac71841e99a06309c6a28cef02a2038483240b3816619ac8b740b38b66178c2f48651090617dc88285890b1a162c33581e90992130c13d80b30082149419080830936416c977830703da215c93387e1014610c42018bc90b6a2f120f4d469174102ce2d985e30bd2194433f85f7220a163433584c909860104292905b10ae44f413d81d70b2a00f41f282f70212054c1908307016607b48289407041e334c67c8c1d19ca344402680e102a21acc83240b3a122178c2c59267016607a2190d2bb05ef0c84a2c906284f719ac264866f0ce609ec93e952a84f719ac261852520b6215c89e84c90cfe17dc339858905ee09ec18591531f6d09ee2c482f72582088c2d985e30bd2193c328866f0ce60e1c18f92e1280e4aec0a682f1065a1ec413d858f19ce096460f427b829a088c6648cbd0b2a1acc07289a72669009ea9780272a4a16cc2f185e90c9e17c42c4858d06760cdc1c081ef1f6e09ec8a982f7953616d454b40278b6619ac5fc952f2a4216245fe8bff0d2a19e42d985e30bd2193c32883270be21634335833b066e0cf41c081ef1f6e3fbc13d8b6f152a0b5c7fe8cc119ca215412c87a51012307417b86b9004e0454a9ac4f5099154be1c5837d1a3554b629d83b0aa4b16cc3358bf8aa4319ac2d98c010b1230142da8bf9180d4b869708c9ea9e30bcc92754eb8d3a1672a60c0cf08f95236831831ca8c753ac2c8545f86de07b2a2cc337259150c695d84c8a4c3416c930859085eb0b5c17a540b999e33d412c8c2ca803333c68482f318d54ffe11590a4a78316242c5952084d716341359377845a07b2879c5e90be243cc964532d87ee131a940c00d248147e6087932ca1e7067415450839892347c1458cf0a0cf0ff41a844538a6e423420886050896114c25393ca9f6f2ce459885b5166938c651b8a2d0b6a28ca708c5e70bda193a490c0df028e062c0d9491d8c42420a405c80b1c62063c6b5480b831a202a483c3fb21e5240e86b90930b41202e0c88d908fd33b7c7e485571fa91c5e2f093fe8d4f210c3f4884a8b97172c2e680848a171a9c488880b0a161a9c48887171017447c405891c910338442328fb690171a9c488880b16b62482405c9031102014402b86a71222419c483880b00a2015c83389070e3e46467e58fbd08ba3862440c05100ae1a9c4889067120e15d42b48b5b124246447ea852d1101464635389111017151c27f890c8d4f1a9c48e854b00d601bc405851721a31c448c7480b8d5e2fc2353c05700a642c435389210a9601ac03784f5121a145c2a1911f1206149c8688907082e202a868d3c11fe11a9e2a5806b00de1a7c28b86a717e1202e488805700aa014448185270c3e11ec241856122ca202c94081fe881b187c02b8051081a434285ac40313790b0e30a82c2a1430fc41fd84769dc342d442294f09d9b3b842cc8ecca10b187c20b8476a0ef) (ReplayFast.packedGroup 6 0xad68b78caa8563079400382b1183e062c8a842b19a3e0794003917525f907963c58cfb022a087c10d8ce71a1a330a003c78b000e4b2205ac78b19f6163417882f31986342c13b81f0800f0ac4691878b19f6052408a80390ce6162433580531a22264c3d88753016a001c61e80490e561dfc15a8cc3061e0bcc9a981171922040400981e103ca361460f825919ce277c1988d051a2d36162c6858b007e531a15ac2b11a4602d401c8d110f1633ec0a48007187a0124395910b13261d4c02981150bd2178c2c6858b0086343415a82f1022e04040068105006632440488c1f0152095c1768650856b1e2c08a8d0d19ce012467d81490072163483181f119aa095c15a40078562348c05a89930ea63444029878b19f6052401c858d22e6339c0038cc3008647e46488105022e0bc483192d303e2342c66a8d2b04ae09dc6ab8c1f22163612003c9930ea645cc67382b11a4602d468880530f1633ec0a4803905e64d4c08b8c91000e004c8fc872b007e1dfc60f825903c145ce3c58cfb022a34346619353033e32428a8cd1f1955264e15891511325441e11382992149264e01c82b11a4634443c58cfb029243240268cd5000e1e2c67d899320c6330c179887a9a230f5c1f383db1a2234924c9c2f1249d0ac61588c91020a1e2c67d899305e2441c927499385623244082878b19f605244c981170eaa1ecc883832c9b0b022c07080a893270ac4648878b19f6441c0a48115007219bc33985890b1a162c33582f31986342c0218d0d03de4b4c6c281f120c609dc67380831a56095c66a8c1f01c2013498d873b0e5e4dc44c98d2125c645ca158c2b119561e2c8a9c66f0ce64bd2158c78b19f6052408a82b101ca037c06c8ce7183e30f4686803f0dda01448fc93171a5231dc8399204a20f088c10f8d2b0c92339a158c78b19f605240d9878b19f61de43bd879d220e330c15882f122a50ac63c58cfb022a3434673821f029200e42c4858d0b164b4c0f8906303de34ac12b8cd501064dc41588d2105120f3c2388c3ca2a71e2c67d8115220e330c6868ce7043e1de43d781490659441e3bc87af0f3f05249cf478b8f3e454c6738ff31956051c3c5925b0ef2441c69586451a59496e07281b2a20f454c67382211fe632ac07281471a8a00e43ae872f1326441a8f7c22126e11e2e3c5879f0316063460f93eb1a4d45d63768d0a8f173fcc6558c910f16420e3a7923e8f3f00e4841879f19aa45448a98ce71fe632ac0a38d1d042601341439022a2df15cc696515386fa342a8a8cd23016b03a406e80e319ce30f460f80b51a151e7e8418d23045242943cf80e901ba339c14c8c3ca1070f5c841479f8f3e0c4c63b813f1a8a00e4864875f26453fce1c68d2c8f3f08a485282850b1a3fcc3b0875f0f3e1d1c8a88ce7053230f405f80c5183e115c22e909d1a42330c9e0821d1a55454611490a5050a163410c8cc303da095c15b478b8eb63fcc3c5510798ee16242c583d7210633948338d2b07be34841e884cd1069419e11b86cb20cd33961eb866f0ce616243358d2507ba4b5c67250838b12348c1f391511a4a1b2c9b2478b99aa1e2c8418d2b042e441c0fb81c9260a330a883cd1d1a5a0a1c1c58ce6a1eb039c0da50839a52347433785e91a5a33542f785f10b121b1c32293650c8e348c1f983ff19ce0a94690847709d6349414384d308b62b3283fc66f0ce60c92839c4cd0b12162c26a84db1a4a2d446904ff386264c8c63b4d57809a085c3954d45809a012c66a831318ed347e1c78d2c9a2f16d4695499387ae264c1ef8d1181663482686c6730cd609ac18691f49a0b191c6964cf984ee4d5a05ac08f016933be04485890b16495c9c28d2308ae11949ed8d2099cb45d46904ce1842a07da669c2c70e360cfc8798398998317a42f8805100aa0ab2190c32100aa17a42f890f5064319cc1904c8f808216342c58097021600ca29ec5e30a7930765988d2e9347268c6564c0388ae16923e0c7c107d60fa469d47c18f8235225ffc58b25a12cc66a0859919b1268e6508599196d247648e8d5693270f941f58d24923b33842cc8d38864305f4647431d8d8e08dc337866b220e167a013c66b004e1c547f9891d063a08dc19f906713250c7601387150cd63fcc48e866f0ce60c841cc831d21e64ffa48ec5e90bc6193c48e8320803300648174997846a0d4247bc58d26ed0aa62f785e30b1614fc22883b0804f0aa401382370bd2178c2c4833f066e173c8338735255e0fcc1ff930f132633046878d111a1a013c47b90bf0ca64ffc1c48cd3194e08448f7845b1a2d23de9578993198223dc38f838d194e4c4c5f78b2f03be2a324c9c5e90bc60df41c08652804f0aa4013891d8bd2178c1be83810c9d009e0138d1891ef17c42f190728e6b162411b94048b6f4a541d8459f8bd2178c32886c70ca516768ad88ba8aeb30446518259193d13e60f6830104fd0bde115820c85530c841549105004e19bc33985890b1a0c7c18e815505ee0e1c68c822b21e6083217bc5e90bc61624329864f07fa03ec115925b0b9d0aa62ba80270cde19cc17b84f904ae0c8415482f106ea0c7c1cc92bb258e19142db807722350aa627c8575004e19cc33582a91fba0c3c882866f0bd217c433985890b1a0c7c18e81090b3a42442cf822b299208322cfc2571a0e33c46668cb71a3e)))) (q (q (q (ReplayFast.packedGroup 6 0x14dc1d843618b12115c2d2859085030a04013430d827e4812140ccc100da17c433985e30b1a19ac37983610a160c340f78281262e1fb243fc5e90bc6419c1c683890c9d1fb645f88a511fa23c42fd887e8a7b02243cc40c3800e2ffca4040a18a7a001c05080c3195a1fb42c485a5017a282e2f485ef08f91fb62c58cad07da0ec420f827b24123042061c0070b16030c1fa827b0762107c3f6920918411fb62c583f5076214fe2c482a989321692061c0bd000e030c05e85e90bde11ec50585ef0bd202f423d858b000e14fc1fc83b10fda0aa429b8ba88553001c1fc88850b160ec42d985ef219e4d5495082a90a4a34823f6c0bd0bd217c411a822b19d2335c1538289138514fe05e85e90bde178c2c480c308f634dc5068a0b0b6a283c38d864c818717a42f785891901028629e80070a7e32a43f68cb50b160fd41d8841f241209ec02480bd18560f7c6888c1701b60884050819904f630340618c0b19ab04fca8440c384f630341d985e90bde12e461292d709ae120450340a181b60fd413d8045181e028460691e90e8a1d443ae8cd48143303c046822101b60f7c07d8049017a014c8808155014204040848c0b263a052460c9045045e305460982890392030c0fc87498f1e1d2268ec4db2401344613d838f18591fb62c583f90762107c1d980bd0bd217bc9048d1108f6308c2248ba9110a4d5411a822b0fda33ac1448cd89a2309ec3228c2c99ab48740838c0b244a12e461247ed8b160fe41d885e90bde17c423d8c23089222145d489c30fda4d52654c58b195e0fd45ff827b0762304420f80370112035c055873b0e6e4444061828519524ffc65082890c92328a654c751009232dc1ef8cd5196212e4628921d18de32a4652814904461cba654c31319420a3c6544cd587be1e34024866b09ea4fec2638ca5060a327c10e940318de0c4c65481fd194114fe1d9853d017a17a42f7848308f6344466a8007196612c41d9858b1416347c68e85b307f214fc690cc7d1421347e65883b30cde31bc27884d7140d34762c48a0d141619bc3358cb7134616d450783130da533560038cd5290217bc682852299ab001c29e85ef076617a405e848308f60f5466a84b10cde13ac0cc86eb140d33562f785e308a2335468bc58b0cd64cb41d84d118a4a52023f6c22b054d1d0606e85890b4a115c24687410fd9330e26b92f2996b17a42f18651071e19325d4c0450b16020403f806b00f205845d483b0990311f42d2453d8a7a0f525d4d4dd003719ac1d784c702b2006c09245b98cd6131a13dc58b07ea09ea29ec5b90bde146c05e80070bd217bc2c48bff08fa169429e8591998634fc22e8d348a7b001c25885890b4a19bc27581990dd62ffc29e8ba90b2131f633f8c7c975316245d48ba70a4a1c6c5d5867b0b6a31f438a8bac98fb17dca3145919a8635542a98d4a8a7b001c5ff8525174a15cc29e85908dd7320437584d309aa31e2375cd3109b631f22c8c5e90bc62e9c5d685f70cfe1ba442b913d0b2216cc32645b999ca012405e80070cde17a42f78589196a314401c8cef08fa32bc2d280dd08c232b482494810a4a12c4658930309d6052c2698ba5174e2ea42c08ca70dd62eb42fb867f20b6215c89e85910b7244c2682c58b012211248cc939899f7014c0878d8499df162c1fa8bff076232cc22081911821339e2c5866b07f216da672c00719ab17bc25e851a998711842328d2e800f17bc003851a856b481c05440b5a52605b2003c007056a001c05a8cc31a4502d6003854b016a34a2661c56f1a5932ae337805300ae13c2648c28b0f31323e0ae8c5d87f6145a61ec55d031e27f260fc66f0ce646b24c9c445280d001e2f780070a350ac62a8818f028206d20f2c66b0985001e694800718ba079415883d5021612d49f58c771a4a307c61e8555006e012406b8cab1a5a3fcc953838f19f606641788ce702a2339426043d58cde19cc33585d6856334a40f282b11a4a264c0038c5d0cde19cc33585d727d6307c63b83d5187931de0288c8e9327133426988451a410f5669485890b16264c9ee8ba507aa119469049939a52115c677920d0a9121162c4858b10891e2e53c80a7170d0ac600384b518b907960f28d231a52001c62e8553056107960038c5d0f1632ac0ac866f03ca32448218199279d07960038c5d1a4634a40208167096a34944c981e50fee44443ac8cd518ee014c0848cc32122023c04392571879335608390730255330e0208053021206740504993828a054463b8cfb000e31743d8c33725751e2e0038c5d0f16053c158478b9a46039c0038c5d03761de488a81e5056312d469241e59a4634a40038c5d07ce13ec83981e5021231da0f2cd29000e317402085e90bde16242c584cd20e6134c63b8d2100a60f54a609090816b039c0038c5d096a34940a783e703761de43d7911503ca0bc405a8cfb1a8a0c14661930f0e5e13f427d8211043a1ac42698cd51a561cc469041e5800e317495d8c7720e613ea05ac14f065a088c10f8d2b1a0a339a003c78b19f605240f280070562339c3d88c1f016a264c65592fd01ca063469393eb1a4634a42ab8d0ba18a06ea4c9cd1d0f62307c05a82b119ce1e2c67d81490cde19cc18f904122a606743d58c91187a444406d828b26651ec63c581e5000e0614648818b22a632aa198d0f32149) (ReplayFast.packedGroup 6 0x874671864f197d1fb6683821f043633c43278ccc86c31cf400d80df000e52045ff87c106c21c4425e936118d11c4600d8007031612f46344361a902006c00383610e22062c25e8c588e23001ca408bff06c21cf400d80df006e19bc33586d3075e1f043f693a919f90d8639e801b0cde19ac36983af000e52045ff87c10e220d8425e8c6286c3006c06f8037000e162c359865906c212f487d804f18bd1c4639e801b01be00dc337866b0da60ebc003948117fe1f040c587ed0e221acc44a91228e231c4469847ed8b160fb41d8853b14491cf600d800729022ffc6a347118446006c0c580df006e163402793710e561cec3a79241023a4d7c00682f119924eec0544701a76a0a2439b9111017d1bce2f485f10b121634114820d208a03f48c1430598260c1460c46c789a634fa323c647193205fc63246478306063462745bf9a7a063463045bd808e16fc2da85bd10da01922dfc0470b12262c43785bf00c916e6341915e8b6f0f9c24690f909f515d607280df182d1036027804d19ad0ebe0a7814d1a010c7610790a519750ace073932a850330bc62f8c610273117489940af807200ec62940a19a924cc469b401b803602bc09c80a083f7320c1ef8c788273067460f40a1815e006c05083871875047e08392f2815f006c05080070cd630d4057811f0c8e07ec09c8bff063a131a0fdc6c70e6904e6003801b014230d408f8c51194a052465780390b1602bc1fc83b1083e16cc3358ca301d2087c09c83510d621b143888cb119ce131c1f38c11050214940fd8c9f25a60bc41598ca1009a1cac885874f015a003408d42b3994a328c10f93ff050a0aca0fdc5f10ce6178c33581d705e60c3c13e8a5318fa293a09ccca5195e31440a4858b07f20ec402880450bde178c2c6822b0462328464f90c1027232c42588451011e00cc080811b28221d5209cc04d194603a4628803909ea0f9c673828121f9047e2c580af07f20ec402880450bde178c2c684b9097a32c409c8caf08a20f9c075808f00660404084811f024231bc86792d3028a083c1158235193e3284651803b01d2491a09cc645015f04e432583f501e209ec5ff840d193e19ac2ba81fb18a2131c67780ae83f72ffc2f78c770a4104e62cf8139195e0144022858d0b1607ec0718c11011e00cc084838b259107ee2068c9f220e32840778139097232c463b8cb7195e0fa410e803b00a201142c6858b03f630440478033020204246378145248d07ee650804d097232c465b8caf07d2327c10e803b075e43243fe81fb194a12f49f68559196507ee65b8c9f194200ec1d781c90466414c1f681fb19590ebe25c8cb102a23294119905307da268c1d78c870b1212f46598429031227fa09cccb7195e0fa462881391822038c2cf85b70292052c6529511196116de2068c9f220e32840268cb7043a00ec022872b0e9e16dc9088c868b6f441c65080510b1a162c04b91f9006631bc0809246827331442f485e3027205240a58ca519625444328413980a2162c2c68045011e00cc08080eb18a232bc65b840d193e087433585b701d2328c8838ca1039204e414285b923f2321c3798701022e1d343a987330f0607e40f08cad04ae0fb4059929523a51c061c590c08de7061c9cc8cb28b73441c83f4139a20e01442c5858d008a023c019866f0ce6337c19285e90bde162409c94528b6f4dec65b840d193e087401d8caf07d216dc395874f00a2162c2c68045011e00cc0808c51089216e408d90c12a22167a2dbc58b0cd6013c0258cad18de0fb405985b6881b32dc206859f04d6329a327c4bd1a19167e2f485e30ca11646224937a881b0144022858b07ea2ffc07883b1081a08bc957808502c65372206c589018632b41ef827b182200dc2c68ca5081a095c47b81f120a2328c1788ca101c2329c1838c5119de052408e874f1aad103665282230b12030c65683df009e162c1fa83b1083e09ec6088591097231446868cef0292328c0708ff68037028400d8cb8815f12e4628858b0762107c6088045081a1d4c39e8783016202bc070800f194646eca888ca4881b314402885f10bc6162490e935f18de32940598157257e41144d189b4863b09ec1fa86490502304465180e10b160ec420f84b920ce31446528cef029202c439d8751023a0bc496990c08503163412b82ed0ae9006e003866f0bd2178c335859f00361bcc1fc87010da20e24329401b800e006c2cf866b17fe131c13d8c4b18ee354461681891939006e003859f0035030e23885a48037001c14080c30b1619ac18e8bff07f20ec4324827b01f619bc2f885e30b12006c36893e5093209f4a0589ac8037162c1fc83b1046e1cd41a4801a863b162c1fc83b1008a19bc33587010da20c7420688848187030c379436187da54b2140c3610502312c2c8c3f517fe19ac263858b076231dc846428186c201141fa8bff04f612e407d828102c216442e5805300a230c49868c2e8b230d842c484570b4a19bc9b587ed18950a062f485e30c9e058443f90ed0706164414047ed833a13ca1b0c0450bde19cc2f1858d0b160d8425c84b11a2e11446258051011e06740cd91e28b3f12c425c911f1a2d0d86337866b06c21bcc38086d10712167a380c5e90bc6265c32946f38bd2178c326436187f232d2050c0a1000e030c1b045918cde17a41c787008a17)) (q (ReplayFast.packedGroup 6 0x2cc61f804f07b6193a09cc01b028e014c02b828103da001c00184b10972345c20f801b18f230c41ed813881ab03d42c6909d000e09ec050800307ee006c02280d504d6544487882b300a607a463a831d803607b60a381ed24390a0600d82b3000e000c2588d3d267231ea0f4c05700aa011c029801b0566001c00184b103d2343c00380030962006c2ae83db199631fc66e821119a909ae00d8007000612c41358281062b1574182c5571a990a0600d80d5028e163484e8007000612e498b80a1023a1d543d9827b19fe4d24663426b800e000c06a80a10036051c2c6909d09724c5c08e87550f6609ec135805b01ce0cb467f426b800e000c06a80a10036051c2c6909d09724c5c08e81ed8e9e4df206ac007000612e42c6909d015e03d413d80a109620fdc00d804518ca31842ae80e701aa014c0ab80b321e2021462f8c59041e013c1ed814d22450356003800309723134964801b0282001c00184b904f631842588c650aba03d40508d17083e0fdc022951121e2015c62f83db050102860038003096212e400d92c300be1bb462d8007000612c400d818d1a29017e0038003096212e4323801a8007001ca40858b00060fe428540038b121634001820f00be35240508221042e33b466d909d04d6083202fcce50006083c1b0800729022ffc3e0801b0bd217c42f185890b1a162c06a821d00be11241d883ed060a08341898315255e07b484e830128650c566298cc718e233142af810319850c162c68cd1213a32ea02fc00301aa085c6728361000e52045ff801b060a33642af805e860b339400180d5043a0d841078221062a016c1898304862b17c42f1858d197a13e495743058b1216341068285220e09ac6298c1318e230dc05f9007264509ae2c681ed04d646d202fc05f00b6083c2c68c55182a32ec95781ed05e2095c0c5830481ab33940018361000e52045ff801b260e31a406a92af06023462182c31526f9035602d801b000e32ec18e8ccd050a08641898cf11906441c9918c490ebe49143a38c9b017e341461540a19a9208746644003800e520425e800318c6006c98f836101420ef4003948117fe34ec07387c10c9e325c06a8d0518490356001801b000e52045ff931f18c634ec07380a10072352469893710ef21cf42c840a18e7a006c003948117fe000c69d80e706c20c9c3e085890b1616941f68457076212f429d841f08924c7c631848d184a0c140c587ef111a1cba001c00729022ffc00d80d50036000c2af8361000e52045ff87c1075e0ef40a7858b014200e4395806522161d3c3e58711076201f4363864f26120eec9058c22877734bc920923d002a31ec1dd831318391c46003948117fe006c2af841f0892308c0c585bda50202aa050c01b0006001ca408bff097a4c02001c361000e52045ff87c1075e0ef4050801b029e0c9c001841f097a16f438883050b561f4c62f84d318cd1f4e1de814f064e0c1487d85ab0fa6062c61084d318511f4e2f485e31c764ba2388d481000e2ffc3e08361075e162c001841f097a16f438883b100fa0ef400d814f1a0a4dec05b80870fa600e4327872f192630cc3a293588fa7317c6278c2f08ba1b0c3a587db09251c461de801b029e001c5ff86c718c200e42d545bd800e2ffc00d82b326f64c2a001c00729022ffc00d80d52902001c5ff87c101420ebc00185bd0e2212f462f471197fe12f4630845b18cd16f6a40800717fe1f041b083af077a006c0a7803900ca1f6c2d584950d8d16460c581bc89fb06049c84305807200ec01b830518150ef6206831325b5000e00d814f000e2ffc02283bd0b221b1c24687ef0fb61d4488a84fd0b7a000c25e8c5f007248fc0328c9300924b6c8fc8c3e80071f249b88003077216d44b8853b12551b1e0038bff0d8e34ba327c17f112916460038bff0036035606a82b32616023c9cc43bd829e13ec3fb87d30b22039c07282b31a5e33ac1de91071661164627d87fd0b6e4d0469743af800e52045ff801b0b12162c2d283ed2012115c1d884cd097a107c224853b0e7a4c2c0a784fb0b6e1fcc6118c61006e062c44680648143006c0a7800729022ffc2c4858b1a824c1c07380a10b4a0fb480484570762133420f85b68143006c0a7800729022ffc98380a118561c446a080e70f8234dc02780372245028669b804f0036001ca408bff1a82039c983814f0f8212f4634803901410d86003948117fe1f0400d858b075e193c1b085911a923504615930701ce12f42248c69076200e41f68d37009e02862d5872b01421d3c67d923f1935164600394810c9e0d8400d83af17fe1f042c584bd0b22340467f8c1918b2157c073844900720ec41f68cfd009e16ac39584d70e9e31cc91f8cfb19191646003948117fe12f443f864f06c219bc33586d300360ebc3e087ed009221bc436855f1846164462047eda902001c25e8bff0036221469d8c63184a039c68287ed0e56420c9844885a902001c25e8bff003606b435988850abe4c0461184491a0a4dec97d930905662256082931c910b520400384bd17fe006c3f6865901ce0acc29d937b184521fe2f485e3015e3434328486f800e520432783610cde19ac3698bff0bd2178c024886d0d6638ec32c486d984a164462147eda902006c003872b00ca1d3c3f993ed18c6309491f8d05192d193e3f682210446) (ReplayFast.packedGroup 6 0xc25883f7097217a42f185890ca61b149f285cf00da083c115805f0b4a103405087510e5e02bc1ed85bf19fe4d7c66340af808e001c00184b1003634cc6628cfd031a4d7a050c0870036011c0a38007000612c425c8d17083e1de43f780a1092a0f6c699818d03790286043801b008e051c0038003096212e42df81bc810f001400d80e701ca33aa02fc01b008e051c0028007000612c425c8d17083e115c02f87790fde122c2df8ceb01ca06f202fc5ef0bd211dc3a885e3000e000c25884b91a2e17bc228801b008e051c1fb80450bd2162480480b3099a11f404790910202046497b801b008e051c8f84047800a001c00184b10972345c20f83f7003616246328c5701ca011c2d280b308ae319c62685510282126463081bb226a122a023c01b000e000c25c85e30962345c2f78c5f008e1144043805f19f631340a0841f000a315c0728c6107b631942ae84950fb61df40dd4087800e000c25884b91a2e107c00d800518ae039462f804718c20f6c632855d092a1f6c3be81b6808f006c0028007000612e462b80e50962345c20f858d04f64b0c605804718d2419c62c814d03d206f43bb910b0162095c12c82ed18a5011e0038003097209ec605801b09624b0c0028c5701ca345c20f83f7008a021c62c81630de6011c62a80f10e0230ba043c3df000a001c00184b918ae088413d8c0b006e006c25892c3009e0394632814d0272448a023c005000e000c25c8c5704f6302c00d84b125860fdc02285f10bc616240b1904518aa16640238c2f00a2241c95f822f18a609644da4047800e000c25c83f702c601148228c550b32302c00d84b12586001462b8d17083e17a42f88589017a4ed414482a70e7623543c6808503f208bc0e48c52800b001c00184b10972345c1fb80450bde178c057845101fa19240028c69010e317c0238223042e31649c08c54810f02bc00380030972001460585e30962345c2f784510142107c2c485a50186115c08940478036001400380030972011c62c814d015e302c06f80370bc612c468b85ef08a2192463481ed0142013c1ef9122808f006c0578007000612e40028c0b01be00dc1fb85e30962345c2f784510c9231a407e80a1083e0114a8890f1185e014c0238057276a313462f873b028248b2002c1ed000e000c2f184b10972345c2f780af08a2192400d86730b1219ac00280df01b230ac60480c3220e54446108c151a1a0c3c60c859918260bcc2528b28800b0284002801b028e07b497540058bc6001c00184b10972345c2f780af08a2162418e8315000a0aa46104005863a0c54159801b028e09ac003800307ee178c25884b91a2e17bc05784510c92028420f804505024ed40558087000a003498e8361274207ec02980b32122043c64941fb8b1207ec0618c3086c3001c6238589018634d218ec26b000e000c2f184b10972345c2f780af08a21924050841f003601146158281276a326c624805123f2354c9d08c82862b013c00d81470072178c0038003096212e468b85ef015e114407e80a1083e0fdc02283df05663354395931d0e9e003408e80ab05e230348fa8053182643c49af8c188567178c0038003096212e468b85ef015e114407e83f7008a088c10e8217056630649c08c148567001c00185e3096212e468b85ef015e114432480a1083e006c9da863b04ae23dc65d9107186d09ae00380030bc612c425c8d170bde02bc22886490142107c00d8c65184e353c18a814701be34cc02783df04d64ed4055863b188a003412b9107263a23dc65d426b800e000c25884b9015e006c61380df18ca051c0f680a125d507b60578007000612c425c8d17083e006c0f481ed184e037c18a8d33056609ac64c4315800e000c25880af184e178c25c8d170bde1144050841f0b121694061845724123112159c01b000e000c25880af03da309c06f85e30972345c2f784510c92353c0f481470072028420f83df056631149da873b22161d449b88d57243a088c66e8c7f0626340a159c007000612c42f184b91a2e17bc05784510c9207b46a78c2703d2006c0228051220e47e466e921518fd0a0606f826ba47e473427e41ed803615442f18007000612c425c8d170bde02bc228864b1aa907a60038003096212e400d8c65027315446334113a41230ba057c0af000e000c258801b062a006c003827b015e000c2588d3d01ab154469f40af81aa1bb407a858d213a001c13d800309720fdc00d80450ce602bc07382b318c2331c64a8051011e441ca88923f2122336467f875502260bcc0ab8085046a1e146a040af81aa1bb4003827b0142000c25884b91a2e107c00d813918c2313c0578c2f03d21d2c88887db0eea06d4030848d0e82117462f41e9800e000c25c85890d8647a46018c5e815f163484e8007000612e409c8c5304f6318406a86ed015e02841fb801b008a19cc028808f220e54448488c5518b2044c0268211029a02cc62f83db249504e600380a10036011409c8051011e424408093368273035437680f50b1a4274003827b0142000c1fb801b008a04e4878831d03d207b4636858d213a001c00184b901ea01141fb90f101aa1bb4644827b192a19cc335830f0bd217bc2c481570166021423d8235044e322c6498c9b08ba4c920f6c105266d07a600d8147000e000c1fb8c391866310461b8c310436))) (q (q (ReplayFast.packedGroup 6 0x43c293905b10b21c9c42b87930fc217e48a2868f11ea077c4498ff9014e177224ac1df1b35122e4c6848b12e509ae3498041008a19e48ce826b10a9122e24a82ed00ea01dc496848b0b9e127418e8990893b077433c919d10aa213c4048fe5206611ec4ad90b3128512562d9848b92e62634176892d09161bf44c8448ba33a213c7f2807300e201d403b810f03ba435c915898888f7151416142ed807e0114a3a82ec88ef48ac4ce442f8a8a0ef630a928e875f48ac4a242ed80e200fc02280770a6e104499f844c83bb0bb4310802703ba0ebc49b43bb8082011426541dd85da07744ca43af8a6e2ba481c41dd85da0c744d4859d008201140ee853309961a3c47f81df113e00fc021852d014e366218ec041008a1a2c18e41dd85da26142ce83af134a0a148ce885710b21f843c987710776077424291b712a107764d28985233a21643b888570f261f8429381dd12a2434c44f43bb930a149c20f807100ee120c25681dd90e200d47f4816702f6227c48f80a7047e10bc0cb81951ff209741d381470362077481143af85da010400f8045268a1a1c36b84cb130a149429c85371352227c49b85fd0b3a029c4ca867f0dd2215c3f0900f12a2105c7428ee086c3160c88c431583be505a176c2ed06290c7629c84ca862b40b4039807728e2145c0208045277a1c1a182ce2d1b16061474042ed8e1e1c1215ac51709910ace02080450d1e132a154c041008a19a426542a79ac6389c0c08e1c84f715047dc41fb85be3f720f1c08901ae0ad405f41358e3a15f2087c1e3010a04d4087827b01a204ec0d481ad2026059c31480272002447c40881fb0a4a24dc4d488ff113e2fdc2ce410f83c60214087827b02690a0625b90be84f7034400f91b7122a0f44915820b0c920a8a087c13503c602145b690010a4a20ec27a91b7090641c41d980d1021e04ec0d481ad21660104022911f268a14e416382a303ea0a9c13d892911d6222c8d2898084f7159c40790df0b422674497919d133504d60f18085003e09ec09d883b213204d40209071079e162491591cb050207ec2d982d5290a0aa4291851b02ce1494a6884f5223e3f6c1ba82b30a8a1854494890f115e222c2018601047e029c60d92f88567252c47188ab129e1a4c33e914f234d09ee09a81e3010a007c314941904f60acc49d854312810ace2a2854712ad09ee020804505da24ec4a28533223e183c26591551246220c347868b1296238c13d82b3129d0bb602080450a8e18544af8533223e132c8aa8925110e1a3c345896311ce256c4b382b38b6a41bc8d2413583c60214020803f003e010c022862912a20acca0c83cd12d6267c2a083b5130a42dc84a85330dae17942f9817b09961a3c34594970b9e26541ba81351ef90ace0f180850c522544013803f003e04ec84c86af2a2a261427983cf03f6447c44f8937095a0aa4a4284851fb622ec1ba8978855317cc1639434854f215c42c90df0e4e16842b38974850348ac10586cb063509ee4cc8547128509ae4049187099107ee35781f98d1e485a0f6c041008a13fc26241e985be0cdc7ee41e580aa01442f985eb0559078e02a805100a60a8c18d8389035102b6070825903c61e1c3c087d10e76517400880ac836f0fb4907413981e20fbc2389347079d047688781b2822712ec33a410fa00204ec41d80d120d902be08e89e9015e27ac80084b31075035620b83cb1fd102be06a89ed015e13dc08740af821e18744fb869b01aa27b42a18677015e07fc09c90d6815f27bc05781b7022502be06a89ed0c3a27dc34d85430cee19b442a884f10123f9437a8617015d06de08e89e92a62416a09cc86310121ad42da89ee823b043c06a89ed0c3a27dc2a286150cee1a4c37a88610d161c944fa90e7223e279a089c68b13e9035606a89f70e1e19a438140d581aa043e34389f281ab1c7c0e280d513d21274a7084b30b010356a8a89eb13de1a2c4fa85f7016718542a393c6816314cc2be40afa85226fa050c003074a19ac265408780060e940f2405f89aa047a023d3290005006e3d6832c800b016402e80050255001e1ce83b6800b1d7c3ec83b68007001c00d8005000615d413d80868007006c0238147000e000c25884b90142017c96181b280bf001c13d805f0036000c25880af000e09ec02f801b0aba0352050c05f0036011c0038003096212e43bb80a12586063413d80af860a34f2050c0070006011c00d874f247e017c25884b91a2e107c050921d015e09ec0588cfb18f6157463f40b180be001c00184b1003632542ae8c98815f017c00380030962006c61385511851017e00d8047028e00e40028007000612c425c8d17083e017c13d8575258602bc05880b30eee1de40508c1723de3082059c01b000e000c25c84b100be09ec96180050aea011c0a381bc8163017c0038003096212e429f8d16815f006c0038003097212c402f827b258600142ba8047028e02c4057937d0036001c00184b909624b0c0028575008e051c68b841f0e9e028408e8c1905e20bcc9698c12815f006c0038003097212c402f827b258600142ba8047028e345c20f80ae8163006c0038003097212c402f827b258600142ba8047028e345c20f9067015f30ac9be80a1a2161d3c2de405f8bd2178c00286510006001c02f86cb0e69017e043801b008e051c01c8005000e) (ReplayFast.packedGroup 6 0x7764d0869303ba0b9e16b91fa85230074148928d007e010c41788b88523007414888b90c0e0b9c4d0871b00cd0b9e00e803f00860b9c415891a85cf1a4c137801d23f60b5c1b788fa85230dcc346860304de185c451871506da229c1bb824105ae20dc8fd87bb0d261a643cb88b7052222d2137c01f003a0c7446c404186ee09ba01ac69b0a71007602081e908ee426400e85fd006a214445389130b06185c2fe86db047a459c371885711ba44f43c9881b03be3fd4211825e806b00742fe801f006a21ac45e88a111a6230c2c08ffd03be08fc16b885710aa44f43c987a510123fd48e1825b298a0bd417c83a70446052455c9064808307a400e85fd079615d423b91e508ee15d430b83cb003a17f48c286930d361a64020890b12c6257c173858923b50106020803f008601144159345123115d61e585750039160600f8041008a1a4c34d88d7268a232a2bac01f117a1a0430385fd007e010c41582cd118609f416b823b10e614b486d43cb8c0e00742fe801f007e010c1e58377117a0b5c92e82cd109e09f480f823b0be654ca1e5c01f007e010c1e5882b11850f2e2ba867f0b06181c2fe86db008200fc02180450c2e1604166827d22d208ec2f98857109e20b486f8905216e3fa4487853b12164d1483883cb12320ecc41881fe8a771a6c2a1928e803b007c01f8043003a07a429d88c711be22a42cc83770b21166649685f7003e231c01f8043282a164641589008b0300fc021882a8aeb007c01f804311a60ddc41589128a7714dc8ee42ed8c364172137c24104dd00760f4801c85670114229401d803a14ec2ba86db003e0bb415988c7125a185c11e85a3080242da176cffd109e3f9400f82ed1262231c49486e308f6240484089228aeb447c46f453b8cf21a0447a401d803a11de33f84768a73150c37a401d8dbe007c00e80750e36019c30288c70d0e1b8c9418901041a20a227cc377106d1276163848b8e364532135c13b063507ee34783490d9d077684c891a803f007c18e868703f60774135848b22b622e2245c865227a007c89d88fb23860ad62d98bf884d707ec4c841dd80ea01cc0388077021e007c0ee90d71d0a26720fdc26b056a07ea23bc68111d90ad6135916900ea01cc0388077021e07744278fe521ae11dc8ad88b484d7007c343804500824d1489d86a500ea01cc0388077021e077401f85ff08ee0ad486b895f11e61a6c8448ffd0dea251442b88590bb251d489e87930e4e26244978ff52386077c2d9825f04d6109c8a28974856b007c89d82b488ef3a1400f42b590c21c947fe916911d90aa633f90e684d71a1c28787190d9907ee8ad88b0803f00fc021826b063a0aa412b82b50d1e007c27c899103be11dc0f683751b2507b6053889a803f07ec29982a904d6180415a867708ee459c4278fe503f607b441981dd0db6007c30a84032112242c4ad823f0b45007e0ee807300e2007c03a8077021e506486b894488ef0ad43369068856b0ad40fd43bb8c2a17f494742a9863a07741dd869303f6010400f804500ee18848ad88b9116219e441985331156131415481ed09ea22b41e69089102615d48c688b4877707ec299898d07760c744d043bb84d617e40fd81dd0cfe07b44b1869b1066252c1d7c6150a8e4a3a135c26b223e24c2135c1fb04d60acc49642b58a660eea159c53b20e909ae0fd911f0cf609ac27f82b5109e456c93988a9126617ec3748ffd0a4a0acc46f42b5924a07747f290891066248a135c041008a14cc26241fb83ba0104022807500ee0bb4245849d0d2607ec494826b0b66173c8ad88a9063a24cc2ba847b12460ad42628525225a077c8f688de856b01cc03b853884d70bb40fd848b093a19ec0ee869300e601c4020804500ea01dc087922b125e16d486b88630aea202449986b50d1654d20fdc31d0916127413585b50b66160433d81dd0d26010402283af08ee1a3c15a899d233a132442a84f510121ae419381fa856b1a3c0398041008a01dc8e282b488ef09ac2d9848b093a16d41d7858100e601c401f8043008a01d403b847722b6164445188f3238a21e428b88e7014e13dc6e2858f1b2d164624e8581233a213c7f288570f26122c13585b50b660774349807300e201d403b810f24561bd445a85d903be3fe444844778916127413585b50b6611da1d7c48b093a09ac2c085b50b6611dc2da85b303ba46744278fe508f60eba285c47b20f64672135c58103ba1274349848b22b6142c2c8847b11560c744a7852704d644b434781df11c516462c081dd093a1a4c245807300e201d403b810f22b6142c86b831d20021494252899d116a09ac896868f03be23ca252c20b0949142e2ba831d0a1622e22c0c48b093a19ec0ee86930082011418e89810b02400429290d510ae215489e88090b221ad427a84c90d1e23ac8e1915b115d1646245849d0b6616d491589748b0325042c8897528ae077418e89810d2601cc038807500ee16022c8c1dd063a2604349807300e201d403b85b50b0315d408782c28aeb19ec020804510c6218440487250d6a416c27a8525098914fe7f89003058514e685985168a172194431913d101219ec020804523861ad427a84c909f31a3c34588fa894b0344a52449d85da24c432c849d090a252c24191b6893b0bb42458659063a456c45b89a1126201cc038807500ee)) (q (ReplayFast.packedGroup 6 0xee23fdc0f707ea4e4a14dc14f0ff509860e5829b00aa0fe482882610e0a49aa46bcec7085636220b2c1bf02c9235602988d380aa0c6a465d29b035606940768084918f01541158084839f073c0f848c383360e5a159d345036e0aca45fd23b1f9522f66dc8e4303163ae245dc04b0206449245cc58f06a922de35190ee916b3bec12c8db29167034425b48b18aae15547e248a9807a00ec01b8d9485834ab40f982c105491bf60d685628ad315a4a8146df82ae09fa2e1c58f07ca170a344c61f25650d56454835521a22a4a2cdc1bf0386172a1aac61d152a166c52d88a911622a3c34490a910c21edc392835506ae293c0b391df1fd2545c0fa8a710dfa29ea344c61d152a166c52d86df11520ddc520868906ea0b7c66991da8d1322a434488a9067e1a9445988b70cda20e418f9051116922de5fc88a89167293c454861d152a166c52d833f06ee29044588a8f116616cc9379427116a0c6c0fa883d10421c948cf85250fa522d652788a9067e4aec38d9156916322a4457c687250522b677c8f5105e638e2454c8af14e222a44198a84915326cc2cd8a5b08ce2a4c54886790c3a2a54349852b0dca22b442a884f14f620247f285432066224486b85b311522902457c9b308ce2a4c54886790c3a2a544578a850a56476423d48af9366119c5498a910cf2545488f8a7b14ce14b430e8a950dca213c4198fe5211229c2456c6790c3a2a5434988b316da293c16b91fb0dca290442780f91fca11ec5384689a3be414434445f986ee17e2455c24106ee0d62315c41b0c5522a69158a8e8e8319d426183a50005166e459874089a31a5c83c88090dde166c26886b4900f0e941b1c3c707450bbe177817306c5164e33d88071012164c35b81d7064e0c2a453ce4305e63bf2452c1d7061d0d8616b8360855b082c15648a3a9be131a180c50309fe19620f5c30103d5228635786ad2011227e08294f08a7314e49ad426781ee099c0499226913700dc07090c88b3306ec88786e28a7f151429f448f81ce1ae435a8599091d22562f285eb0876024c9cb41ed864e07b2449c2df061502fe06b944f017d0ab631191e7078e0344156824f04961eec0198137239522461bb91d091170e4c116830a910f0fbc23893de910b0894a2846038c061c5432948838e12406406787ba90ff549c3dd487989424b52439c12d200e4e1a2e4c2050b92451a438c7090e0d21be09d8fe1041618948e583c90f760334a55401f8bfa14b400f8ff890db070c0df8084881f103c1d1486b9e323e4a3d4c6810f51205e34088168b2b00ec01e85f70b290a46343850f052240a2428c84b21264222415c6cb073520a638e850f2351205e01d8039296d165633f85949027050c37193432081007600e890686430074190417d803a05f22e5c01d0b9518ae00e862a8fdb007459547d3803a41da3e8c01d204d195e00e86568f830074a834415803a10520e0c01d03811eee00e92028f2b00748124785803a50823c0c01d29391df600e911a8eab0074a1d4741803a41f239ec01d22011cd600e93e2813f007404f4711803a4ad2162c01d05890b2600e82c88e1f00748844707803a43b2382c01d21351c0e00e90448e03007481b4033803a00ca042c01d01090d3600e834c8dfb1fac84985ae81f3007407c46f3803a0fec87146e3828604a236bc4610a9e12347f69386808b0f9c02242b181be0ac2366c4291879168e36c85a28d8f19ec40945b98bf616e2345c58d17d5045e09f8116800f0f64003468384224ec205fc0d7017d0c2e347830a8cef0b0410082a28c8f1a3c8b6463b8d1e3f62304c6db29cd17e6340940c8bbb179498c45bf807a4d9a2ded2570aae513a08bc103022d16ae09f810309b60f2c97f40458aa601121aac7250f6e0b5c92e85d506a916766c68ed1084e3b222ccc14f029a1ae22c8c66909e116061c6831a8aeb15647694539850e084c91b430f8d1e0c3a27ec5c9102d11de00e8a5c88a736b46eb86b31b9d0f2e3a387d9018200441db43a784320a1c9d8436d87c200f4073814d0e550c7601b80d70e450be69d1931109890bd60a2854d0b550ace351913e85234254a8784c684ff0c6c8dc831e84f3037c27e426f8b6a184ca75425f8666096e9a1812c83d307a45fd8529147107a6293852d1451073611f82d703be1a0c2fd885710aa213c89e87930f4a407c7fa825b298a097c17a82f906b60f9410f81850292225207ece47031636f2063c0f1244501de0a2812a80eb182413c827f039a07ba039c01d010a43c411a86ce80e3007407e809f21e21b3a022c14b09aa13ec8948834801f0a3c92c800f018d010e0c29352807f181430d84a30b8e193200ec1e90039007e3c988570dcd0076022803f06d609bc18e801d00e601c403a80770c3a007c4d488bb113e08f44cc81df056624dc8d287951ff100fe00e803f0c3a265201fc61d003e09bc022831d003a247c1ba824105ae0c7400e89a90bee1a0c01f80430c0e0b3444f827d0be60a44374884f203e54ca148c31d003a26a4292852d15d224da00fc01d003e187446d404584de187400e803f008620bc45d8045113e26540ef941708a624da137c01d0c3a23fa0f6c683235507760c28e8680cf0bcc6d4401d88ce007413781e911f60774233801d03d223ec148803f0086264438d81df00ce366c30281ed1265) (ReplayFast.packedGroup 6 0x114431985f49847000c21584251845322631f85f49843090c70d8621184131e65fd8b2f18f22a32641c5ff18e5199e30786150cce3f845d94c8196d22964a4c8b4e98ff18549e3494396d2250c5b14c7b87fe0fec3284c798cf231d62ff82d718e708fc2104c718c3e1202637c0e501be3692636cc6d1d4603846c64c6d81ca037c6d14c6987fe0fec32a4c0387ee300a633c13b18cb080418d4c6386760e62630c5ef0e22148a37dd0e10df5317e028805708f1316e104803298b33ea476285571f3d21fe43f831e98af14ac8cf4c558c4203248d94c5389420212628c60528c914f6145853c989f3fec44847298e522baa626c167084101ce028807296572cac2ab8e57031637523f4c7e9189a3b542a88fca989b153c2ae8ee298930bcc7784c479e420a1c1458dea988b3cac73389051c6d07760ee8e3698871d542794c418276069261ec163073130ee2918fe9187310740694ba9975238da61bc5230f0310743c04c35a6ae4f2c0d54c339b8e062c7264c31812a148a617c7750eee1d648859369025530ae08392de82e305c482f472997f62da4596872917e530a63dd831e984f03640da45bd81ce16f23e8c7d11fd12636336898c928717dc4a148798c3e21e2612c14102590c76024831c91af026446b4455827e115234ac61f2a0107ae11781ea85eb012c17a407187f601c20e0c71f0381191e34a864684d3060c0c08c268127024c1344c21918e0a924b5c0e5043e25aa60fc2891b39307634386ce9837157487a4c199dc6063c6ea4c1783364252134c269205d2636339898c97ff0c6c463914091af0a7c823459d91ae16722f0c5e10bce0a9246bcbff11ad2ba63dd946a94a72ba47138a531c812ba65748eb702fe3a2260ac69b0dea42ac27049239f06248c759499fa7e6265a4cec99d133e38aa609c69b05cd26764ce818b031a3722606d057063d302e17792b9024923de1a4839a910323dc44091909813391c0c68ebc952703740748dee8347482c0d1480b90163952480c0e101c63d0207ec0fd1d79217642e89011526388a512c21b042a3ba24c8c9911c3e289473f4991932228940c08d66932326447154c0387f611325ffc429084a361a5fec0d901be35725f5d30d1c6d2ea60c58da696633b54595cdcb03163942574ca53030e39f2134c60b04d217d20b8c17104f12ae664784b908992a560c28dbc9527062c6be4a91918e0c6a547c03d00763c02542c9a11d6d12ee25d898c94f701bc035851685930b241ba4a7184e236fa533d51b1e9d2976866816c80e703bc0394a5b9c6e05fc7434a53831a060c70e429985320c6a527ce9d1c66062c6cf49a1934236dc0c08e889247063c6d9470592461c140c7818d1ac126a64d48eba9483066484f4a2582fe062c6bc47059b46062c71a444b8bc617bc22543ad8e0a0eb447647a7a5520bbc3d349b5848a1f4a2c6c2e3061d08662c682191dd6087479449b3a9e602da4d4cdbb031639124d2c083247126860c781831aed263608982ff1319267e6c481911da126766b3818f1c9d248e75189231c49266ea0f911f29c926662f2919a88c717842314997932e510c0c6818f1ac5265e6c1943f1c4d26561f883d2932306146c4498d82ba3b924c5c2df061d248e0c88d808e9b248c3a649898b0616145fe498591aa4b1404249819dda3c9c1798e3292fb1794a2a49799df63e1c2c78f7492eb1b144a54973a0c248fa4b8cf531c7a0bcc77d496b829a4e0a4a8c95112d5163610c858c802310ac008495181ca25424b5c95101d203846c44919807200ec01b8d5e800b136c083800483670504a5081b280234fd44b580108433088410c821f12323bd2008c03d0e5e1cec215936d002245fa4b5c73b2491163648c896a839f073c0f8858d0ce92466831891892d7086c1118eee92cf01541138084917f155c2af8f44916322c445f49638446204a4afccf50ce9256e02a808492af041c9dc495192a2037c0738da092a336040718e9e83f71a940fd494f80a203ac042494b87fe145a4a2c55d1e81250e8b4867f23d50cd610f8334928318942d843358292493419a493b80ae0fb40424937828e06ca29cc1410a7124ce14581e289974604265481387d64c521b6c74f06d91f3e08388128027004c67044b7a2860b1c25b464f84821082005c147247e193c3a9800b0f9e0ea2498c517099a24be41a892da3aa4872495c3f109ca24a60ab8516924b135c4b049238eb24c8a136c38906164274136802b2729222e1a2888a923f11743619253000d246e07187230e5e444439d9387090a02aa48cc919123608841098f129237246478582171e51246610a8223043e3c3a489cf1504263caa487c22328b5242e10d93f70f561eb43ac877f264204a2483cafb164a0ddc5514905827e4d3499147a7a34200ca153c7a7054d24060c0817f1ad516ae23285aa91ff134c22d8ba491fb0f6c22d85aa91f723ec47e8dd3084a371a47ec42708523ed247dcfb11b9610ac7e448f7a322118422d8e0e91eb086c10f8ef083bb07746d343ad875a00ca479c5450c2a17f411f8e490dce197c304885691e354a401948ed874600ca475c2fd207d239e34785890d5a485a23bc15f01f611da471d47d09dd237e42b913d039a470a46ec5ff12f9236e28084c8803b014400e411f87ce047a46cc66d09850ee622e86c324a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xddc627883698bf45247534203840649424bac1e9192a50bc6db45af92ea16ba60ccdbd19e23e521aec8911ff60d72453c8a71ea9302621984b511792ffe64d8c19096a3f52435c52d10d5175e33785d696ff49d44bacffb115521fe32a85071c22327c13e8ce50ad121166048f948dbf3fa42ba46bd82e64884422887f0d7a0ffc3658235058e171436f870691db2d5c68f8b6a90ff0cfc352871b18390a6604b80ef033e0a640694845867e05cc38d83988f17488443f417382c21e2c4a58173071a4dac1c486548f83447c90589b28baf19cc38885d68f170cfc0b9478186ce25d468146c18d4a148c3c08e5282e705cc9b5871b07f61a1c07d816117fe05cc9b5871b07f61a1c07d816125360d0404240b98172401232bc28b051e3c320dcc5e9108a12020b9c161038618740b981b906ca252c1ff85cd0f810d9630f8c5f1a4a428432b41b98c3e05841c789750e36340c850922e82e705840dc8365033205cc671894a82e7070c0dc836502e605dc3c581610caa34941c182d125521fb4476922f14f61b02476c1b916fe0d923c5c161071e0e1c4ba871b1a064aa49178a7b07e21b061fb88ec86cb058494d83650d82166c4a546c182c219546928657070643643d3436582c20e3c1c3897506c906e60b086c1245e252c6918199037231a41c182cd1a4a146c25a831b20a2345a0dccd230332066c0b086c1129648bc32c81c3035a0e3c1c3871511b243a43c58d0314f613d40bc851b21b2149425a81b918511e2e0b38575278a05e488f8679016e14b447f86e50fc621643b88195192a34843c54d2382c21b044a58d230a4634962f285eb0c99348e0b086c112960e3c663cd030a451b060e181610e36348c0cd81990d821c6c0b08655096e0b443f682ed198d348e38d81c302c24a6c2e585130cad2ffe0cc8bfe96ff0664671452da78a15d40f4852d170e151c5bf4d218a8e2d3c0208ace9a3f151c5a74d1982f205d43e984b111e10d9646c8364837319643388691209e1ab439491cf109e3f940dc8bd517722fd43638bee9a2f3e6c7238f571ce2455c68ac2231209344646c90e88d831b041ff8bfe9a1f17942f584112879334646a8c28999b33342a68cd09a0f085410f8f1097fb2ff406b8de294930b34a6148b191623cb2117c22f063522c66d78f511ede38e45248ef880cf358c0338d928d9b341c45886cc9a0f22c476d4d058cd619bc3694d038bca17ac32843a1a3020e8499e4cd199a23d22674c499259d0fe61fc88c6997f038406d8d5a99770c6c3529291118e19b43694cad83a20a5412a48ff88c64fe246cc5e70bda1942366cee30aa63b52043c105277e513203cc0871fc632fc03c457591b228a203cc0790a390c2619b949485830cfc9e9407980f20c2416044339f223ae40c78db886131f4c800851b0bd61794171868f223e520c2618309283e32b432c86cd074a460493692cf197619342ba838b0616075c47f81e922961f8c5c7867908651b3696786cc91b328542a38a088d9b3e4475c8db90d9a3e12160c51b0bd617cc88f807906121f4ca0f82c1208602041d884c311b219a438442c1a90633a4160942691ff3e0c47f8f7a9a03040c9794cff8d0231ca03cc51b223e01e267ed11323d11f8e2fb87e299f726641c84caf9b06062473e4cad995a106c2f585e5195e1c6c936864c80f30b3403c4cf596d22e4c57594e317d9079e19b81e7112533c60c78ebc99df2a2c5968b93062a2fb2676c337295e224a675c3910c820e52674c9971945339e34b8bd499cb01ec0f741e983d22e52671c6a527a133863408cdd85ae108266dc14502a2396a66cc03d00763a5266bc14d028239a266ac49b0942414a668cf450ab63a92666cf491e8615547514cc39ba237342aa8d8c98a7126c629435d86ee0d7265bccc3196d332e33493cc999303dc9054cc78d4a09fa662c20b0635330e66185550a9a3b02661cfa10aa23afa4b1c15112c533060a18e5c997f42e47f74cb1aa1a4aaa0e9d51d04aa074c18543a387ea0fbc1d14ad18dea435c30a861715a1266619e833b01090c2688f84a70a3a507c28d841719624b3c9ec40798c0e17ac20d922913322d9c133807927f249b426184c50cd21a3c1848124997b0cdc81f4cbba4da4b3c32845759f1636d475a86cd1f01129e253857486c31b741b04cb79d863e8c2ad8fa6994f14a45c54ca5994a329a65aca151412288434d86150bee4a3a656c687098526d620b89b5193d2e3e510852d171d32a62fe93c68aeb15d465485550aae3efa2baced71dba154c76844a7995a15d2251c4a709460212658c08129ed32be20d8687259e130a2e1c21d0b8532a67e3855f1f99329e76f8fcf0aaa3f522bacca90aea3b62645c245191532966528ca6995b15342a8854f1d9d32a62ad855d1f81329e771855b1fa132962a685511db5328e51389fd13da28a44e38ca18bfa0102644c6331911327e30390ac8be3155c2ae8fa686cf17942f5865282fb29b463a8b4a817317c4339817d06cd02569ab80b9280e025423e4c9b9cae37540c58ee2992f0e646348163068a02120c2ce911baa061472b4c21859a31546104c95972a029c5464c93992638bc6c781851d05307e60f82870516356260fcc1f1ab5324e6498e21030235a2649c18b02fe35ea646c61b19192926179825914913236634918a9917) (ReplayFast.packedGroup 6 0x3fa480084992012059c2928b910992029c08a81968d6f0344875947b20a246dc48a849b09421cc44c2464f8cf2082ca1494d710821c9432741cd899e073226cc3b51205133e88f87e2839b0d5c2e9865906f61a6432c867922ce213c7f288551012215c86f837b039a0b5c58e8b2909b22c9a0e6c65906f619e48b3884f1fca2154404885721be1b7416384cf039a2c7459484d98816435a267c84f1fca215c86f885517d22f3437790d7211213645d885a103ea51ea0e6c67922ce215c86f913d039a2f3ca47949314f207d4a6b41cd8cf2459c4278fe52112073486b93c7176617641b0cc4d1fd107364278fe5211221541b0880910ae437c33c840b099e25dc5d986b529b6073454346998cf205cc3568fe104162504a6b82ad2302193c42a88090c75193e8b491670bfe0d5231dd22b0b66512435b84c9064e4aec66245d386ae05cc296c71b067e127446a84638b361b521abc4630d32124c32c867906ae2b64573860f0ba6459c947885710aa437c4048ae5081716d4205883086af1a64020861706ee090493a86f710c2213c3db91cf06ae14940b38fff0fc5124e0b989f088c705cc2c482c10cb20dec33c849306ee2b64473846305ae14b42e9c5f715c914b68b3884f1fca42245678fe902ce108411d823f217a28fa249c6590cf2502416b88e708c72a9402082e70bee2c9a205c4d30d690eb633f88190e4a498218ac7951fd10c26340867f164d0ade1e0946083d344dca308209078e1e520b9c61d08ce07a435e81730dbe19645138a291fd2423450489fd0c2a32a20b9c2b70d7a19640f48a270cf228a41bd817309ea05ec4f68315061226c42ff88dd22ce271c42a82c721ed0c264f68a29236a0c244e382e713b50c5635e865903d205ec4f68a27145205cc18a89b106ea17fc46e88e7138e288c30793c7154e15d218ac6bd0cb207a40bd8a7b0e22289c33c8a2902e60b34327840b136a15d465a41e983d21af41558173075a0c54166908d01760a9c25a83bb950a268465743ad83d21af4846831514e20aac7f4950302e60e1442e815d096a252c6928520862b1af40f48173211a0aac7f4950306290e8633c914f239d0dee3498ce6862b069429181570f0107a6233817b03d10b8e4c482ca83d30b8c35e82ab03d24f2c18a817315720b8c35e82ab03d24f2c18a81731016323c25c815d11f6145c5ca8b411726299463488dd058e2b12171c6bd055607a49e5831502e60dec4cb84b902ba252c647844d12ea26943f6810b254a29ec32c8179200223c41d082e3075a0b1c31a838b0616174c82884330a5a4f144358d130cf22e4457382cb17650dee1c286bd062a0dec647815d075b1e0428d437b83d20c541bd8374874323b4640437b8d1e228c4cd41e98d7a05cc166864f059a0c5435e817303d20adc303899708c6057463d851683d30c5435e8a7b06de4a940f482b70142511c60183a10c0e05d40bc841119160eb215bc6bd05561f020f4d2a5059a095c18a81670d7a0aac32c817324161c1446783bb17f62dac0f48b95165e19e463685fd05ae1084120837b056e1e743e243bb859a1af432c8693062a4a940508a7b136a124c5b48b4111da2d3c33c83ba89274a9418a81730d7a0aac90580a114f626d4a81899d12a2233c382825702ce196427a8377056e1e843ed8493278a38a2249c6790926473c8b48b8e89271a4c0508855109e20247f286b50b660fa49fc84930c42327c16143158d7a0aac36393cb062a12d40b980fd0a6e1b1c1ba86bd05564f2c18a84b50a4a05cc28c82ab14f619645ff863b17f62dac5ca8a8d239e08fc42b879304ba0abc64b463b85e219641558a7b09ea1a4c31d8b69168229644768679239e029c30f90a110aa35ac28b880902ae1ad435c8d151ae518ee6e18c9706ee0b1c1be863a8d8f1af418a8173059a193e6348c3d0a2d0c5635e84b50556269432c817309ea193c36393cb0a6e14940b3831516d6470463c4315a38207cc4528b4114b22bf418a8b62914b07cc67786930cf2473c3f188550082202435a86b9064e522c5528a3f11a2073457246c78c9e1af41558a7b02e614dc16686072416118c63d8cfa8c9f14dc20583750d7a0aac9e58385070212d40b3865902e614643278bef17f62dac5ca8a8d0cf617dc11f8421003e0b54452464f8a4a196427a86930c9e2da45b18679239e215440486b50b6a199e47381fe8c9f12d432c84f50c9e402c31d8aa70cce2f4c5f68bb711ce1b1c5f946678fc64f1c47389950ccd18ee31d8aea8c9f196434984b50a4a0aac27a864f154e4f1433c91cf151645f442a4aa7922a24aca514a8b8c4215a446c82a520a2262a327c4b5134a196431d8b9315d62fb49e28a8b11ce029c1bb861f2142173c5f985b51b8118ee3f1804115ca0b7c473863b0b6a2b9a205c5370d7a0dbc1c0816714f6196438885192836102c5fd8b6b165e2bb433c87e305ae193a205c6bd14f61c4428c941b02ce19646728aa716d22ad43f1840a954f402c5758aa7154a1f8c16b93c70bb21082672c6bd14f61c4428c941b02ce269432c8c9f11da187c85090bd0a2e09140ab8d190f2a4d4418d4c9f993e2cb455287e30081327e349867d05ae0b9c5758ad90fc61084690823b21792ae655c880a99370c4c1514c958c420afca154c4f9c8e3af40bf8e8c8d331a6c34c8bce906f)) (q (ReplayFast.packedGroup 6 0xb9c5708ac30bfa10820f4c67d0d263fa40bc817502ce105c36a9531167e2acc5af919d0c2e215440481e90d6a16cc34e81ff0b6a2d620f4d19d10b21dc442b85fd278e105c36a86db09ea15540f4819503fe161440d8b59084616d463e458796ba2f8c5c48ca115bd0d7620b86d50e2242f4122858702ce4204a6d82cd0c3e1a6c2a187310e0a1df43ce8aad06ba224432e87808f3b13dc2a1869b0c3e19e43c091892016435c2b08aa90906508a3bec5430d362c0c54f86790c2e1e0437a47318a861a6c20b86d50e2242f412285870476059c84094db059a181c30f87310cfa1df43c086f5223a07a41e38d188f0313dc431886710121c9c81994e90ac11df633e84f70a861a6c8cf918910aa1584404848328ce40ca398c3ad233e213c7f2901f0dea185c8cb8aba8e17245c116911f201a536c3858be7164a2e345b08ae30d6e17f416b824106c11c2e257900d004e105c85e8fe92a621b54124816702ea1c2c59d8b391622467433c869709ee215440486b50b661a747db470b849208ec2d7869709ee19f438582d706b61ee4870880910b61ad437285b30d3a5112385cb4b16f63f9c42a88090aea16cc34e8b6f0b6a07fa2d7cba1180e16bc5bc85fd19b91c16580836315550eb61d68b76845b08b425746df867e1b7a116c22d0e36105c36a88790c3e181c1668a490f7e166c1a683988dff17fc16b8cfe845b434484c8375223e1c6c30f84171fd208b424d90a10d12066c8b8422d9fd205d420b86d510f21c6c1a690010d8e0664953886d072608d41168d168dbf1a9436f46ef98923caa36fc8d504fe21b409882c88dab014402b8c708d8f3e6475e85550aae3e3c7c484b5199203f204ac61f26ae413404a46bd80620f4235bc6790d022c8234ec6ad28c244dc1e38c5a8d334dec831897c8c77295431d8b388c9f1c2c8d28a6c8c8f1f9c39291a48c7719e48d345e1a34a1c2c53145d385b2473c8e48a688b5f2ce43408c068b2f12940ff459384820ddc8fe45878f2a148a067c3c11332033a15bc5c7056d15d633c86b4819f032c06786ad078e0f044418ae9040a0212296c1f523bd134612182bf29ae50d40fa87eb1809133e6108374895f05cc249c533038a1c7c205d22108150b0e161907b239d118e2d981fa881715f42bf850d0a2212ac383899924fd0ef61bb85ae875b2cdc41b8af286f72c6ca448ad685930e541648398839b2f2c8fd8ad482e705cc35481cc864351d48048694839b1bfc0b941978b0e12bc88b417388ce05cc84b832082e7065c4f681cd1362289c514817311ba271a0b9c197144e07344d885ff111e28a40b9852d0cee19642ba8c7f141107360cb8321144e28540b9837b111e28a41b782cd039a19647f482df11ce28245108a230c8e42220e6c3490e3607321bdc19713da181c447871102ea059c1908a29142a1a6c1b782cd232a1774a0d89c706c70ddc5bf4321864242340cb8a29142a289c4ed83210d021a6c4fe8fe90bfa15d41de8a08864305ec0b38197144e276c34089ed05ae0c8464189b08643065c4ed89ed0642223c1b189c70e22176a1b1ca2918262852190c17b032e289c4fe85fd02ce276c340888f13da0b5c0ba8711064231cc4d84321832e328ca0d94d7040e0792126c321049a4072192d4390649079620e841b03ca00ca1abc77d2009065e84c8196855b3e3c73884d51f31065e233819683d3105c43c90011fd2172435681e90b8e2664042813102ca220c25e836284df0b1c3f5884b03ea16cc2f09142832f09bc0cb8b6902e60d5c16f8b6b16ae1a6c4f886590cf2193c156435784de065c5b48afd0d022dac5ab869b02e627c432c8699055b07fc307835684df065c0b98b6913e209bc33c865884df2dac55a861716ae2da44f8865904de0ab40ff435796ae1964156cb630d3645a42fb885710aa4a3c86f8809081509be5b58b570d362da448885c90d5a09bc94788ed1fd2105c0f488790b66171c0428943100e220a137c5f716c5073623188f6832f065c5e981cd04de124c32c82c117e62fec1568bd285831ab410594ac84df05cc0cb8bd3039a2fec4f8865904de2fcc156c2ad0b6a2fb2156c98310a219dc5db426f965a19f45fd8bd30d36260c0b982ad1fc24f145db91810586478431d41cd97f62bac1bb869b24ea21843db88651156059c7f4908d176e2e4c2018cf4832f065c0e68bf517aa124c32c826f17de45a442b90df2a460dec5dc426f832e07345fa8aed04820b0459784930cb20cdc5f7861317aa1a748b485b50b46215c20090df2a3e09bca9183b303ea2ee418d8fe9033e31c2160c4930cb2065c5ea81cd17ea1b7416b835715da0b045f7437b930e19da160c9870582184433b8bb886af19645ea86dd0c262fbc160c67922d216d42688854839b239c0b981970582196433c837b0b2e261c0e68aed27aa0ab4327922b230219b45f785b30c7617dc1d68840839b065c59782d717de09042c185f70842059c7f4908d17720b2c5ca419786ae174c0e684cf0cb20dec16f864f0d1e19e40b991670b26065a33bc2c701a252cc33b901918a5164e4278fe510ae215432c837b066e183c2c2880921be0b7c32c911f0d6e1af45e68b87174a16d4a5d859306de29e235ed0d72112102c5d846b7858e034480c86b6832f21643b8884f1fca2f3c8448bb301a243ac54391b7122a) (ReplayFast.packedGroup 6 0x5a42928529299e2e8a0b4c4af1796150427b900d02f62a74032908d1745019624287df21a5007e04a8075095e1b64295868103b21a6c2a1918918ae215442787a510123f9480f908921ae1bd437c85d90c2e007c10584f720661ae42b185610b660ca419581b107d2093416b881706b6065c0b4816b02fe1ea411680650e561ffc00b81db0b8109360ff922b286d082e4a68bc115a60b1c2e4922b041652142e382a306ea21b40648cfa803f1a0462b88551012215c89e852b069e007c27b90330d72158c2b085b306520cac1bc81b107d21f0c3eb85c10b2a1cbc116c9471191007e569900d049a29cc5c0801f03be2eea0ecc075095e315c42a88590e4e213c80f88090fea1e9442b8797012a426411685410d0214ac36c82af0d2e13dc81986b92146158c2b085b3064e0ca419581ad0362120c1f482b505ae065c0ec911f15960b1c31082670721076616b948703b2059c846893883b3205c391875905ae1a0430c8241290e05a40b5817f0e421b8c3d481d909c2072415d83b507720a4a15acb4b06821814208853729fa1142157cc5710b21c9c427901f10ae1ed43f0802716f20b5c157948706b62bd411d85d9058e40748748ba1017a11a2157c167211a2e842fe94cc845b1a042958b55179213dc8e78855101208b48194267a7f20dd2116c52b239e16cc42c8727109e407c42b879305ae447c5c2822d15ae48ac5e285b5177d08b61428241290e059c291841d045a340c15782cd04ba29da116c483205640442b341ed91b20e14326409580ea12bc2a58357012a07b4116914b12d22d7c38d82b517be20dc57086a5067e099a15ac71b16be171430d8a4915020dd45ec940f06ee4582137c3770df653b2116c1ed012a0d5c03a84af0a56315c42788591fca407c393822d0a8a435c13784f90e360ad456e91a9093a13d437e42b58e3645942e282ed0c3629248c08375255a3de477f8f9b0b1e082c56d426f80ea12bc62b884f1fca08b42a290d7121a07fc19f871b27a60bb494185c907e219b44368343059108b62578c57109e407c5a6893f09f208b45664267893a166c60e41ed80ea12bc1ab809504ce0c841ae88af223e1c6c25785430d3620dc16b82670d0e0ad45cd8ac904de0b1c165882106ea29ac3d18b9703da0e4a15ac71b056a0b1c1658790856b0ad4577435d895e22bc0ff8687056a447c5a4432180ea12bc1ab809504ce150c34d8b53106e2b5488f82c7177a1c6c5c182cb06ea29d41c98397014e077c94b91d71b250b2e66982e284cf315c34d8543109e3f9486b9089115e2b444a4822d8d0e12742cd8bf8812b01d4257809517ce2ebc1ab8b61045a2f842c28611223e1a040138b8d234a0b2c42b8ae329760b8c541422d8a5625b438d861b0b8a29245ed822d150502561ab8075095e02545e58267180a1a1c88f8ba3056b0ad435342678e36186c8b285c520c62924600837510462a720f9d11f174502561ab84af04ce1a1c4578341223e14ac04a864f10ae1f843da90df03e62e7415a884a812b1c6c2958027059a0b8c04a91a520b62e62171c2cd21d6535c34c941a812b0b5c2a0868105c602541908aca85c72e741718af0868312bc0ff8095223e2d2a190c611076a215c42787b521be407c42587eb29da16cc147846b0ca9099e3408075095e14ac1ab8b5512a6099c1908a7706ba469a190c0270642176c1a0432196aa2e148d2884f203e0c821a0c6870e361a9419f834122c61b7a1aec8df177d0c864aa80270d82059c1bd90eb03361272133c71b12a614ac30d85c514922efc53b822d91be416a05cc6a10b6202e20f9c84321a62a5a0f4c8570fc2434a0bec52b0585033e404922b0b6640ca04ac647108501d63138811045a01d40be81e9095e105c84c86d5012a07cc5268b2315f6237433b8aa2812b025420b88790daa1a5482680cf064107ce133841710f242641ba854b2a623fa40b3835d0cfa0d841b981f3014e2e2c63a8b3e83e702540f94373835a3fa420b88790daa40042aa855f0d8e3e1424d864b19f50d861b082d7047e0d6c3de90e10ee2216c0ca85e1014e2e2a1b0cb3f17ee2d7a1aec4170daa426433b858684cf105c36a909914fe295c34982e70cee28f20f4cb2517ce1a0454185ff21322d8416b823f06c105f6408817d00ea08b4257854321320dd40f4835d09ee105c257854b1f1a187c36a809504cd0d7684c8b3711f22c0452888dd0cee2aaa0f4d09906ea105c25785430a96187c36a809503d213dc7c68267934a42844368c0883d30dd42a180951b721a6c88f8fe902ce07a40538b9f0dfe2d1a0f4ca6914be2a642fe82d70d0210842ec928e82fb01d4116911f1022426420b84af06ea3fa4a988167285e187c36a887902fa2c1459d863b16722954588823f10ae216427b80a70f261dc46da825d032a42844cc91b082fb12bc84c8375082e21e42a58fe9285e059c0f484f70cfa07cc133817d1745099e053826683e71b5430f8db5134a4284952808502c607cc03342678c3e426420b8027153a29842fe82d7084208ec12085f5148e0b1c45941e996f22a6c11f85ae80eb181c30f81e91ee20b3438a83730c06292441291f704ce08c403a41e98e1608b488f94db095e105c8408fe92a621b540b38711217a08ec1ae81e916462bec48386b7214d07a67f481670b0e1a4c33e81e905ae))) (q (q (ReplayFast.packedGroup 6 0x73e302865104ce186c0e742538c0a1264a3983f918a1092e7f48523187206aa114cb4511fe091411086d518e20f1418a4221a3e6073c0f884c8839f12c4544410d803e04ec08640cd812a0e1c0e1801f019a066c90593cb01224fac30290eb039e0154110822b050620ea110c8d927f22134825861b28a1073e04a80cd03321602066c095038603344d941a18a46318468740cd803e04ec06640ff9e2e3cb41448df6819b112400f80ff198e02540e181bf019a06840e780550456231c38082830b22236a0e7c2a329ae4d5a0d0c01f012a06fc0e1838d01fe331c086822b118e171c087c6af04fd04362c0809481ff30c498840e981b603a46fc40cd803e02541c6810d254d025604a8c41003d02b62ab85530609025600f8095096a20ea04ac51902f205d400f871b012a02b411684b30a0204ec35790710d162fc40f993c10eaa506c17b9365063502b604a871502f205d400f90990e360dd411684b30a020e4411b90710d160aba04ac71f223e007c04a822d019a41c204ac0950c0e0a4c00f88d911fe09f41c0906304d5025638f911f0a32007c04a822d015a48846308c8904963464066c887225502b604a8179003e04ec83880c7035102561498715003e42641ba8a4f1352088445e84cd12a2236405682850c4203fc15282b907221e6c1149115012a1414280810e812b03340d083eb012a13ea056c2930e2a007c84c8375149e26a445e911f02f205d4292822d09ea12c42598db1056a04ec357868b039e0e440ed9439015a155c12940ad9d6202b215ac71506ea1c6c38f861d003e196409d868b0722076c19387290612174c42a88090d721a4ca534293a23e0a4a157c7550b9d0a4e00f937b28dd02b674b8e93015a360a133c6051a06113a129c8b512f20d52128ce65130238cc4828f26849b03cc3e0422d9076007a105c3f309e107ce5b9803283e319a427741ed88b6118470541e982761abc3c541d98aa63a820e6c1d9039a3f0c1f28fac8173013c02480b91c123794702898f1c1907661f381d883bf053c66d41db8d56310a0ecc3e107d23eca0e6c3e307d63eba066c0cd1d6906860d08e2702963ad20d0c14f028e38fa0cbc13b034105a62af811e819b38fc0c58db48173013c0248df2812b15542a98eb280eb1d3422a403f8a56329a013d0c90ebe1b8a00fc4670c3a01d4257801f004e2c4c5918b2511d214ac2a280b9019a0b0c590871b007e2c7c86b88610f6e1c9404a40cda11602e603a84af003e009c5898b250a8a2c8c2958b090bfa02e48068afb00820b0c55182cb164102e6591852b0172293201fc6050d42171440e803f228219b44384027a23e01d400f8027167612bc58c8b0f090a14a484490b510ce2ccc3938ff109ee22bc59b4095a0b61b94373865d0baa4234a258afe804f447c03a84af0a56007c01380950a8205a484488610e4a03341618b0c82d315045888b390cf2542a04ac52b163623844728b07162e1a6c2a1919d0cf213dc42a91890ac2158c4048489090e06bc81986b904461cb2013c4af0a560254013908910c21c9482d8b0b019b14ac8e44027962217f404a8403004e12bc29586d90e36033480682e3059a181c5828aaf103a1b9c120947f166903362958a55017307a416c4095895e2c6c58385430bfa025457c92630082213c5508fe521ae3a1458a4095895e150c34d852b201a292c724860d0c1e02e458a401f80ea12bc04a801f019a2eb488f8be717c611ec43287b50fc21a4c30a85451716434c2348a81017a40345af883721d62b82066c075012a007c84c80cd223e12bc62b884f1fca14ac0b4854508f6435c5ae8b890b0e2f74479948514fd05a65a684af18ae213c80f84f9159a0b1c49e84af18ae05a453788df174d05a6875824329ae181c9bd906304f903362578c57109e407c0138b6105ae0334846816706b6521c11d901d15c503362578c57175e2d8416b896f004e215c3f0852b171a121420185fd21a610c454180a30c0e05a457190eb2836535c8ac80cd0836075c0e5879500661ea408a8137276d05a630c82410b462f6a032c2c707320e4c0df84ce803f01d42578065003e02540b481cd223e4224431880910ca437c3da87e10c2a150c34d81d90cfa13dc81981970d7216cc5a48327106e2b249158b9b076a1fac4bd8c1483b318542a1869b075a2e7c8698469153202f487541cd8d3612bc5a98bc705ae07340ed8b830c0a104486e8621058e13dc2a181d90b6648ac3288bc30906405c86b41db8a5207642d9922b178616d45de41d989ee19f416b85430d3640cc420883f10921edc7f2872721ae1bd42b18bc30bb252141ad8bbd14ea05fc2dc416980ea12bc032801f012a05a4845908910ce1c9c431880910ca1f842a181d90cfa13dc81985b302f641ac7f585e70bda431c2928561090607b20eccb9f201a434c54c41978a5214fa0b4c4af178e13dc84584af170614a4806825302f6094453a80a7177a07c424a8a75014e2ef40f881df282e36646cb8d75070e12d46bf817f1abd019604a801f00ea12bc032852903e50196603816917962dec25781970b6607cc2a084f7090a01942b08a9d101e1ed486f8843180a186c26886ad15ee16b430c9286832f0b5c2a084f70cfa009c81988471082212486f87b70e4e212c2b08c05090a186c5d19039211a08eca254169895e) (ReplayFast.packedGroup 6 0x1afa201c00325390f5600184e88543000c15043cf800646ba1a3c0030be905960018674826704cc091834702c90f0e296883c87732db400f43b18c1e16d494443ad8bfe17f44d54065a55201921d4c7330d050e96349938c86bf000c1af42af91aa0aba1bdc6170b2509be30b826e86f313d4666437399d219521b6c14112150d860a0859881c710a4071427f87f609fa1aec18124110d5e0518bfc86830afc62a433981ca14e20f3c36f03cd0cd6024891a866301244bf432f82a2204a17ac4d505e909b61c1826c852300ec2e140e381c61b5a134c3d7075107060e281c083f7267c52941b98a4e23ca050c533052101ce10d889e8007000ca40404785e2258a001c0030cde3184037804700e615b45f8922e80e701cc0238c61071a4412023cc610a66011a039cc611956000c1a0805700aa014c2c48d4b190a24744928d38808f000c1a0805700aa014c337858917e229ec375896512b225744b085b5265e268a001c04700061b248828c60800731840019104808f1c6c1ab400380060dfc68d40038e360cfc88280470a2a000c337866b067e1b3c02383ff0e0d000e38d80030cde19ac8814003800620ac0234003a902011c25a866f0cd60cfc001848b0c920e143674003867e19bc33580030d9e0e142cf8003808e0cfc1ff86c50142000c0dc86ed008e19bc335851500e60cba0dcc047067e1b140fd80a18bd2178c198400381420cfc02386c504d216242c5850316a206e40018cb91a86333c6358c9d1a12086c1b69352865f000c65c8d431aaa312c61683e1084e4fc2134c33f008e1b140fdc0a10d6219bc339866b12be31ac6849401066906e60dc9107081906e60278049187d028638d80a1003e0d24337866b0d9e44142cd40a1865e09a4050832f0a0607ec2f7866b0bae014403481b90a6e15a2134c5ef243d07ee197866b03f61b2488285d683f7007c0fd832f0d8a0d7400183a50bde178c19c837302e60d8425a844f04d21a143888d51184614ac49a4373865e1b14365913886c3007c197833900060e942f784b50242112c477852086730cbc36286cb0bd219cc2f1801f061e0cc66868652865f011c337866b065e0dcc369432f808e19ac337832f0da2007c3398387071e0c2c118833110710cbe1b08047808e0d741ea8c7706723414197866f2606282c9e084eb02e50ce602383d5067240fa1b9c38d22d50d861c6866f2346007a1aec50f0e3a0d5a0f5c27703d50d5e337866b221909a61348c1119660624643435198d2145a1a7d05911260c6c356903a86870cdc449434180de01b41a8426984d232640c78c0e86130b7c82c830906350946208825086573a3c73c8f670f9e3d1a194c03d00762a3c66c855f1e050c96318863c86430b44251431f87621322184c6ad28a20c3a182c223042a086c77342f7870a217214ad51d0b1a0952106c21f05721ce419641d18636089c14a81d111ce0832176c25b20810b8e6838912859f19c44c64249864a0c7a015c02b004200a41248414859742346df42c99f2a3e3c2ac8f888467111495e41df8c0a51b20bbc1df19ae3304755406780f601fc96c401f80ce070c00f40658f4e05dc019401f80ca057c00f813b0d5e0cec116c4f30fda13ba0d1c69324e21ae2077d37b0345019e0778067231d03be164801f00ca08b41658163046604ec0d480ef0fda41c2165c01f027606a4116806500ce007c0d288c321320dd40b1833b003a01442808999191a0b3a164c33f00c90aee6198eca856b154c7b142af8d5e30a2152c0e7275d0a4e7468e47030e3e52141d3eb01f909fe1f783f509d619a446d427d85e6398a0cbce371d4e06347a5410d8f1a1e6a032c01f0276119c0cb801f045a4a9413e805707e20194086870680cb08b413e83f1003e015c0cb806707320e4c436911f29724264630837500ca181c27e94fb0c0e12cc18d868b043221fa13ed0b1003d08866238f351e220a3c6f7419784420b1c1698c3b04420b4c16382d1003e065c0df827d0276259c1e1810e84fb09ac00f4197832e007a133cf3b1bde3ce448f8e8684bf187c38b8652844308840e280670386094e84685231fd209461b394bf0a0d08a662286ef1c6d08861cc806780ce007c1c7838b05a20b1c09d86af04fe0354a824067803e019c357883b20e2400428d941f17e20fc41e7841d0fa61eec10490ae8433169c17b41db8e82130ca6984ec839f087c29e410d8a0a0592074c6b304bd033695d88b6814b1acc9c54095884e16da033c01f012a06fc0e1810d00ce18b431c822b118e0fe43808c7b09d613b4334943080cf007c0e7810d00aa0254129950f033606640ba817900ce43a446c81d10fa2076c1104067839e007c04a810d04a614640bc81750332066ca87805518c24264066838700ce32240e8825503b608a2033c095003e04340e782530332066ca8780cd070e0e3426688ff0d124ab413388b1043209f412880e900ce39b471e8f5312e22412033c91900ce37f46ee8df11bb20fa40a188ba80cf11841458c91154228ec56080a500cd099e25881b709d9094e2918fe91a0647cc41d41cf803e04ec04a81bf03860434302801f039e18b411588c70e0231ec27641cf812a04341c681bf03860334129908d22a601541c3801f039e18cc251822518ce099a13ecf971dfa3ddc95188b884cf20bc84c81792995)) (q (ReplayFast.packedGroup 6 0x369c07982f51e760fc43f6820307d61334257420381e63d0422b84611bde023c9bd935719be090c10185a520424f0a1f5c1072766200c402875d0fe21d1c095806100b247a4246830d9bde107c9bd42f5820e0f6c22d84db2766200c402875d0fe20f2c0958def00b24e949bd41db9e9604fc0938e87020e061c08c87571002030c7a0854b1e9a486429784db083e109479d8191836e3ce2093c0c31e82049c79c819b1bde2a4c0c8883303b638dc7a6857911fa3cec27f918083b706440938f39018612e42bc4191824e3ce40618f410a9615b425e8f4d1e8e38dc26a83e71a01049e0cd80c31e82064409383e10a9637bc54993748323066c6f784611e99049e20f84270215030e2a585770ae23d347a38f4b028a13540618f3907c6017c74392f3002a4adc20f842b021752e46d340c39e9a15dc7a384d50ae23d2c0618e3724323a1c1b68da7032212ea061c30d073e049c08580c3274e1aac861410b9e9a15dc7a384d5028a15c4093854b1bde042c743810700ee53bc3b1801f0f8e3cc4347854905fe115c0ed84ae82170c3407d81591276083c1cf80570ae23d2c2bb8f471e9a042ca87836d1b4e00dc06b82f507d63d3c21f901b07f24dcc04e80330e6a42e40ea436d888252e2186cf4d0aee3d1c26a81450a963cec1ee8c171bde4bcc27d8465002a269c3fb41e18e063c420cbcea7009a065a01dc03b1e9d065e74381071d4e063c7a58f4d032e369c158808b14b9065e94c854b1d4e063c743934b1d4e03649bd8dee828f24040c4808b085247fc05541179d0e01367a582f32952013471b9363035a0e5a026c1ad031e52a40cb836d09fa15fc7a6804d03c208cc733404d828e04541b694a9032e063c7a5868f0a2208cc733830d022e136c3a78f3b0eee01346f784710995144634784cd0a2113f64ed81730d1e133427e8e370a230c3473384e705be059227ec1630216207c47591c70972198c5338a2086db065ca54818f1e9606b47a3855b06da399c7a6857d09aa276c0b984bb0d1e38dc475900103b50db67a58f470ab6065ca54818f035a0db4347831086db15f44ed4197a952063c11981971ccd08de07380d91e8200746f74197a9520bc40cb42338626067c79a8f111bde0a8c14782b683c352a40cbd03f1c6e4c8c71b892d031f3d2c79881831d0e063c6d381ad032e4d8c79581e11bde03640a6801f05e20c1c47a8f4d0aa2342a0f0ccf926ae007c0cf8ef104ae0bc41b68e66837b04143fc408781ee11042254003a622264c11986070005017629b94b8809b1544613403b883e08d401d8f390856013201dc235083e017425c803b1e8d01369bd8da68077156c11a82371e5605341188ef1007608ac788804d041e4dec6d3818f01be144202ec41f046a08dc795814d04623bc41158f11039206b429281971c6e01749af91bb0e9e095c3bb91d31b4e037c17981bc80bb08ac11a8f11009a08dc79582311de2083c3c187530f0e1fcc0a6803b036e3cec9af8e370972021c7a3805d0ab613ec2698f4c810f12e47a3855b09f9019e20f818302ce08d411b8f2b029a08c4778803b04563c44026820f00f602f406c808700ce02ec2904067830608d411b8f2b029a08c4778822b1e22072412b852d041e4bb40da8da70eee019c3bf82f103c114b611a82f38aa23d32043cdef1d0e023471b82f3010d14866d3842b1e7212e47a3855b0a2313f40db8f3a89fb0f7489144f98abe3d92278c5570aaa3d7a10bc215042e3db2274cdd51b2215546e7443188524eaa19ac0890092037c01b833522450ebe288850d0e0d0dc687f91630e0d0b66029915c85ab1a8c0b2403f86e200fa161c5330af500fe01f84e90c3a2e3201fc9fb075e2e2c00f8b87007e0b540b38fe916fa18745c682c305be10c45c442d593f6007c27889fb003e425c59f84f914c608fc1d78b8b170e00fc16c884f05aa407c5be835b0c2a198472444f993f60ebc00f9097167e2e1c01f836f1f223a2c28c84230c3a2b0c8058b8c89e31bc45c644e993f62e1c2a28b7d003e425c16a8b3e875f27ec346801e86e3152c25742d593f6007c16f8627171a249c2188fe91712059c34983630cee2b0a15bc61d13a20ebc4e3887509d23f941b889cd08f6270c20b8879056e150c4e286af20e220ec09d8fe907e20f140bc899919a10ade274861d13a20ebc4e389bf06e227347f2847b1386105c43c8693203e21d437a90d70bb2272c35685c9056e021438482d5289630da1b8c61d13a20ebc4e3837121a2273c4f889c90bee140c4e2853b0c1e22bc4e544e9909e499423389ce89c30bfc95d43af875e54544e243af875e2d6c4e843af838a49ec1b8871f0a6a270494285fd0d360eba009c143269e0a3c3d587590e66004c37144d1866e0d3a267cc471e6913262ff916688bb0e9450f8697146d0f2e06e845d079512ee0a2921a896719e494544ab87fe349485044a98c3e11f2251d4d9217e12ac254899885070a0c627449d812e40aa015c3b9095d000e001802a8933000c317432580060c9224ac003203912260018cb0890f000c6444473800642f20fcc00303f111ae00184ba8127000c04942618006098222ac00311290c4600183108227000c08944518006214a225c00316cd10c600191da813b000c04e44238006506a210c00322f110560018472852f000c14b440d8006) (ReplayFast.packedGroup 6 0x9e01d8def062e0014023820f00f6020c06080591cce050c08380271b4e02dc016804f1e822a4c03383cd099a04ac3af93af0321019e7a08a93008e016473381431bde115c9eb404fa57a11bc2254027808e0c7406b8037008e01647338143000a083c013804387c2064201dc167000a011c10780c126f6221c6d38f41006e240401d8ea700b2399c0258143020e1b8c3ad875f0ece4ebc86482331e720f9c7a584b11e8d00ee00280c1110e3d0402381dd26f6053406088871b4e3d049d584270321003e71b810524850016002800f1d0e00ec75380590086369c9bd82668087011c79d803b1d4e003c74380591cce050c7a6804f00863d2a027c08b03123472021c00f1d0e00dc0238f3b00763a9c02c8e67020e010c3af8143009e0044480404f809e083c1b690c8808701643718e668077083c0238f3b001e3a1c08b8da7229200ec06f8037009e3d340338f4f04623bc41b680df006e053489190c90aaa1d4c7a380430291019e023814d009e083c1ef90ca8077045c6d380df006e003c023814d1d0e001479d820f00f6020c0608f4b007637bc0d08f41095a115c1ae91e90e8a4dc40338f4e8077045c6d380df006e003c8a48047029a3a1c79d804f041e3d342a890cb27560f7c01d41a18392444c3614117801e01ec03681a0801f001479d8047001e399c0a181e1022e399ca5c819b1b4e37bc7a6846509b621ca0f0c00f000a3cec03d920b1b4e0784753830d06db0f741ec8f4709623ce20f0cda71cce037c0f084d71e8e12d471b8ba9261907860238e670286083c61281b30ec2007c3d9939c800f011c19394a91d4d00160238327000e00120c3c4411e71003e0238327000f01641cc4005800a001c08b81a4800f011c73381431e76083c0f08def06e63a1c79a8f4d09b6119409687610ebe1e3c3a387d9270e003c0038da71e223ce4115836d030e0f2c7a043739e7607846f78e67020e011c371875f0e8e1b0c18ec0111e81099e0b381aa83c3011c7338143000a3d2c20f8f3b03363d3474384db020e04b43ad87630ece1e243e381e11e8208cc6d38087275a3ce2119ce870312022c13341e184664eca002cf3b009e011c10780051b4e00dc0f08ea700b2399c0a1831d1e8224041ed90c9061a1d7c74381070dc50c7602381e11d4e016473380051b4e107c79d843d1e720f641ce830d1d0e041c371912f0eb50c3602380591cce050c107819b1bde3d3406b831d08ca40c20f0c0051b4e107c79d8047041e053406f81e11e8210f42df8f3883c3037c01b8f3b009e0f6c1198d6503bb155c7a64005883e3cec023844508923d0479c800503c23a9a002cf3b073a011c02c8e67028608cc0ee8a9303363d340028e8684673cec22d8f4c83c3053407381dd841e16fa0e4cf4b031e306a043c0c10ff6187c04341879e9e03041f483e507be3d0479c8f3b0ff60e7c1b941019d4e2ea462f93631e61011e19d8f2a805313547a6401181f600443e08da68023004402c8e670286083c03f808301f600a47a78231118e3c440238e87020e022c051c1290ec21d6c3d98767065a0bc400f816c808f0c9c02c8e67033637bc79a822900260bc4a874029806e0c9c10780591cce00a4743819b1bde035c0238e37188a10fc986404780b2399c02584b92a1e011c7a3402981460164733810702ce02943718f470eb612e43a78e3703ba4872008c327041e020c02c8e671e7200a47a783e50022007c17881011d0e061c0c489571e9612d48bb4101806e016473381430096066c6f780d70e5900461f2803700b2399c0a1820f009600440f08e87033637bc0e480d7261a1cb40808e3705e24a9a0f0c0591cce041c0e4ce67014a4c347a38149896a38da008c0591cce050c7a5801101ae37bc0cd851c805301fc04180fb118e3c4402c8e670052041c0818e871c6e066ca878def1e6a0bc4009402980b2399c03f808301f6231c78882311de2072401b8143041e012c09487610eb61e3c3d986830f3e0cb41428e3705e2543c0928e870052022c79a8017051e0e746f780c71e7501660aa830d04663d0407d8199033a37bc7a68e371d0e04141db8187011a3cd413387690ed61d443a3811900b205249ae81e11e55061e7438e370182061c0ee80031e950ede71b83d707f60fd41f78f471e723cec0a5839d08ca134c1db87d50e9e046408d843f85e2007a1d4c2311e9d099e0b68e8684670c3471b8f3106fe3cac0a481991d0e00e40aa8053038606747a683171bde2a4c23091e90e8a1ebc4878f4f04660214867870107fe099c79d84d31e8d0c363d8830d09c20e4a186c7b11e5604241868f4b096a4a9c25f8f4702ca05440ce8def05e23cd47958393060e3bc447a8319065a3c443d5828f07510c360cc85250a39045e0268ea6818314cc21f8ea70182045a061c0d919fa309a060c4710186399c1868f47087e03040ab8c63003911c60b3843f034d0306299843f0afd02d605a80c0887f14cc0618e6707d7066428e430d838a14cc27a857c85eb0ff4463410b883e10a4085423384621e7c778420384660e620edc1db0e89065e3f68f3a824f12f479c40f391fa0c349b740c3818614cc0cb40c38a96030c7a081271d0e041c079856d1e9a3d1c26a83e725e503ce06180f30af1076e88a84fa81e7076c71b81591e96049c743810701863d042a58f4d028e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c75380151cce05040138da72756109c25c8f38804f005473380111bde001c753800501d6253c3f683f71e763ce426d937908fe30aa00ac0111bde001c75380051e9a009c71b8153008608dc00e8f410aae12d47a5801501d6253c3f683d707ee3cec79c845b073a109424687ef0f9a09a200ac0111bde3d340cf8e87000e009c71b80431d4e054c002801d1e82155c25a8f4b046e3cd46d38c5f086210a40a3806104f2005439d87370e7e12e43e687650fb6200479c816f091a14c41d5835308be11642d140439e8e3d340038ea70aaa03040214027802237bc0038ea7022a009c07380df1e82369c04782f9000e3a9c0028157046d009e01380111bde067c74380071d4e05fc49b4027800e3a9c0088def033e25cc7434011804e00447438007008e080c733404780223a1c0038ea7009a011c25a8e37004e4c32023cf4d000e3a9c7a3814f004e03042aa8c270ef2445402483e7008d01260038ea7004e3d1c0a78555184e1de488a877722161dd488880111d0e013429280d9018233dc6798f4127d6369c04480ab015202fc9c38601047a186421683e3008f13ec022c4cd02e5009e0088e87000e3a9c06c80490182063c00f8f4d004e3d1c0a7855502e613340228f4127d62ea40808f2b1e6212f40dd83071e721dec47a9334808b15540a783e709f64454958402780223a1c0138e671e9a001c753818f018212d45d493eb1e82155c021c13b02e5009e00f868f000e3a9c0c780111d0e036406080271e5604049f58f4100863d1c25a8e371e620bec7a688fd0aae059479d84e302e5010e0088e87000e3a9c0c780271e5604049f58f410077030401d4027800e3a9c0a0801f05e2063c06c8049004e12d47a38f31060e23d45b29335024d00ee0a0855f07ce05cc2668039a5e204b2013c01f05e201d471b4011800e059c05e81a6800f001c7a6400f803e0ada005c3f30432169c35e400780b2399c00280071e8e05840058e87020e003c6f7805101da00743f680851e823cec1fb84db1e724de43e58763025d003e0058059017a06aa005c0071e8e058400280c1033637bc0058f4108c2003c71b84b51e9612e4085854f1e7205cc1f084cd0a02038c14e8da71e76015c9aa400f833637bc0058f4108c22a4c0038f4700b2399c002813f020623f479d805707e24e6c6d38491270d002e79a819b1bde001c7a3816100b2399c00280fb07f61fb44ad80851e763c4415184db051e41c44664007800e0dfc79840079e56016473384d5000e06fc743810700ee1d8c3f98145000a03040e1800f1196154c0528f4107fa3d3a003c0591cce135427a819b1bde001c02d8063001602040ac815f1c6e3cac17188350b56088c47a875f1e763d3c0e587470432169c142883b07a6115c062400b8016543c0088f2b11ea0c1c1c940118016543c060881f1de208741088f4f1e22015423b8f410aa60042003c0591cce13540038f2b02be002ca87881f26c60d0a007c4f502e613ec16c83d70109002e79a819b1bde016473384d509ea001471b8103008a3d0407d83b7010a256c16c8f1105460a3c466400780b2399c0a2812d0ec21ecc19682f1003e543c5f54005841e011c19380051e8e0544005800700b2399c7a684d5045203a41d4400b800a3d1c0058e8700fe003c7539043004e15547a64027818200465b68172801f011c0028f4702a2002c743820f00b2543c7338f4d05e2135412d832c800b001402383270182001c1c98f4d001e38dc25a846b1e9600442718f410a9e05ca007c07f0182001c02c8e67008e083c0418103120a00e417886b1003e24c2005c00f008e0304013800b1d4e01647338143020e00ec0b984cd02561d8c3f980431e8e047c27d8f4107c6061a021c00b1d4e0164060803b02e6009c0b3804f000900ee0058ea700b2009c0078167000a00ec7a680431e8e013e2718047064e083c0d5839319f211ac114403b80163a9c02c8e67020e01fc03d8047064e083c041803b00722a448bb40438a9a154c7a584451e8100ee0058ea700b2399c08380c1008e083c041922f0d6200e673381432711002e013800f001611147a582f3004e003c00584411e7200f4222818f007237bc06c8317008e0534002820f018205cc89184cd07c6449c7a384e51ccd002e01c8def01b20c5c023814d004e003c0b3820f01823d0401d8f41083e083c4a2855f1e963d1c2248f3907c212d40058e36807705cc266803b031e296c224802d096a1ff47a38f3709f500ee04685bd1e9900e6023814d035a009c0078005064e083c03d93570c1600e47a080430076337c23a80930735010e07380c1087610e47a5818f1e72157401e83e1111a448a01dc0d1000a011c1938083079e0a84312826b07a500e604784370846031a016c44508923d041528f38804f003c20f8167008e369c0138ea718be05340b840279b4e022c023820f00b2399c0a181070145003e0b38005008e01ec04180c100760c5c6f780271d4e053401684ad009e115c6d38c5f270e3d3406187430aa215547a58f47096a003a016cea701b205340b3820f00f6020c7a0804300ce00b422b91e90e8a44443978775007200f40e481271c6d019e7538da718be0cd2016cf411d4e053404680bb016e00b41e684cd00ce399c2728f4d1e8e1b340ed925680cf036408392df0ebe0c8c79882771de1) (ReplayFast.packedGroup 6 0x6746ff8109027e3e5425f83111eae4a9c0fc83191e3a08540a882f120ae3dcc0b985531f12222c1c9832d0e7a01a43d583ef1f361ccc0fe8f7e827f15340e28172816b02d42b683ea816b04ec0cc819d016a391c25a851c816b093474681051bfe02347f58f991b7a2a5406b811d010a150405a412f9eae086c0978efe827b04f40a1805706763d5a09ad1d304ca09d420a82bf19bd04be7ab8215043e088c78e8f311f3621f413082e50242413a096c34529fe0c2a033c23500cd0186113806082270c64089412b82ce147208ec11d0c3a28a208ec11d02e604ac88f89fd0bfa196433c812d144242644f68b6d13b6010492e82b710ae215406190df10120ec4511412d8d5e05ca095c1730d620c0441d4127a456277a08fc9f90fd627fa08ec467144d042e27386a518b9009e27b8697004e15d44208725233a447c50240278d6228b471886ad0bee04742d9922b056e07e44f2810b02ce05ec01389f682174234085411d89ee1a5c2ba88410e4a45a2085cfe9140a03cc5094085810a187450f408588ce447c50e89eb007e285c2c1867f023e0adc08589af0992215c86f82c7010a1c6c19f8e85072628641ba846307850216163823f0992215c3048a0710aa202450d83a5023a183c50c9435049e0212085c03f023e0adc15f86070c42535c875942d0402081c9bd836f03de042a08fc5fd008227aa08ec6790992215ca5d80ab140d01961778064822f008495d803682170afc121840882070aac253410185be0b5207cc48510861f942b040f38cf213dc2a090a2801f0adc07c800f01e61a3455e40f982162ad407c8ab30a82150c08140f3822e042c55a852b01e619e400782f101f22acc27b8697118a23042b18561035e06c4080885510121ae4819822316e104060858ab50a56040208bc10b156a14ac40687250201042e2a580f9095d040e55f8627156103e61dc82b681e72aec0798bd1156503ce55d80f3056e007c55d869f157e03e455a85430a5604044278fe521ae199a080d05b156d03e62a584af157607142998509026903ce8688abc81e30894117404f809e3aac75485531d5903b62a1903323c2435a075c6a9295903866378ea501c2363a042cfe128520f1c04240e98ade15cc2b582c2804f090467040118022009a063c01106e1031600883ae8187004443740c18022128a032c01100c902fe0088320817b00440f940bb802221b205bc011062902ae00886768153004466a4079802201e2051c0111331027e0088cfa812f00443794071802201c2049c0110b95023e008862a811700443e94089802203e2043c0110381021600887ba80ff00442ee406f80221e52036c0110f0901ae008873480d3004404f40678022433a031c01105890186008870e80b7004438340598022414a019c0110065015e008808480ab00441a64053917e3cf2028c8bf1e7d013e27884f91ec101367ce85f11d810126378801e80533a940148e9e808f0a0c42240458c3e105c240401180220cdc46a4011803e0042021cfd1176a3ef2008d221008a015c02a805120e223541c68389067e010c008800505460a2415b4045838a4882021c889112e01ac02a806f111e145c27b8f22807717fc02082b6806f48cc26281b709d500b61bc8f431e8a154475040298aae0762013c68f0e6a0592012c5fd0c2a1b64293854521ce215c42787e10f6a3f948078469202a1bd40f1828d0cbe20b2011c01f13c1008627681f129aa130a00ec6af02c9006625e830e802b060c89340119bfe00640088df506fe00546f14019802237d46ff837f004e378a00ac0551bd6009400a80111bea07ac6f3821100a6377c01183031bb604fc035806f00da01a400c8271000a008405b841f00ae383c072818d1c2e4e642df8e06802b00546f18d5d00d6008c00e81251bb6062c6ff8027802237d402a8deb00a6377c1be8e030672001200ec011066e37d200ac0111bea0dfc6ff401180a60c9c4694007a4aa47a2002c0c1000e3a9c0088def002a399c0258141000a3d1c00e8da7006e037c0148f41004e3a1c04b804d1e9a155426a802d110e031c2218435087a188479c834707c60a7c14d84fb02021ff417190c8805b00147a380151e9a001c7538555018213b40b94027802237bc0148f41000e3a9c00e8da701be009c88580051e8e005473381410182041c0c08279083e221c79d811d244900a60028f47000e3a9c00a803b1ccd007600e80051e8e00540148e66803b00446f7937b003a1d8c3f980051e8e001c75380151cce05040168e8702d23d0404384451e723d2c1f1855b09f500b600e87630fe61d7c0028f47000e3a9c00a8e670282012c0268f4d005a155403184fa804f1d6c00ec0051e8e001c75380151cce0504014812c800b009c0038ea7000a07747a04005800e3a9c00a8e67002237bc002801d02ba058c71b8f2b26461d843ac87b30eea1e7c4908ef11e6233e46d34027802a399c0088def000a009c7a0801d02ba058c71b93231c6e3cac0088def01e2001c753875b0e9e3cc4021805b01be369c022923f1d0d011600a917b0451010e00a8e670206001c1b08ea6804f001c75380151cce05040088def000a039c0138e3702063d341b08f2b02c6010c41a875f0eb21fc43ba81b5175203ac07981968087030402240279e9a001c75380271d0e12d4026402782ba)) (q (ReplayFast.packedGroup 6 0x3c8c232828f066101ce34682c7007201cc0538b6d158e2e045d0803f077a2d1a039c2cd007229a454c85fd058e290c1b48a5f0c3a010454d40119152004403980b50eda3f9480f8359001e49d45bc40b5a962064c0d791211eb23bcc1488f5a81430a54048883b02e502463668ca50a32100a046c13b24f2007a011c091200202d408e8023014219e430e89e50d26024422b887710f6149406089d909ee150c8c485610ac6031c86b86f50ba212cc30b85b30119031e33c886310c22024392919d091d03060488fe9082e05e443c86af20e204ec1e283bf0146334205bd071078a02da05ac8330121008e03b8022814b033415940918122028623389e28123447c4eb861d13ca27540488023105204744ee867f004a06e484c89d28123275404889d90c3a27944eb850b012b545408e409193ae18744f28091023a42244308725012a275415489dc812b025433f89dc812b02542fb89dc812b104430e89e513ae4224430872521ba1ba2048d03d13ae18744f285470c2a27542fe8091278e008a048c7190141023609382b680030dd400040778e3600e403b808d13e231a405d408d8072122a03bc71b067e1a942e68c1c80eb3c7c79982891c0101ce84383051eb501c651282171e2901a638f80c080c31904244405f8a0a04ca02ec39300420e52023c055197500f6289851500ad00e619f871b0d4a031a01bd2a9048e0b849bb830a80430e3c1c18000802b079429140139d22395c7b580731e0d00467ae8fa50d663eaa006c3ff118d001e82b92768007043415c40018002391c0038e71000600047238007261a39c2001c01f05e201d2000c00d1f120044746800107f6004a000c003000e0ab49468021010a1874001801500020044746800d1f1205cc7cc8f8f0a9a3e540108115035a064c3b9885b0eda407c9f58dbd000e0ab40cd8537007e029c8e48a8116be2f9c9e488ab15c1008600080111d1a425ca874015838a0002008c0071ce2041c000800d1f1203ec008801507f604f40944015800e39c47c782ad00ed00463b087b300223e3c000800d1f1203ec0ac83fb00ae083c0038e71027a000c9b586b100aa0ccc7ab40118ec21ecc0038e71020e059c000800d1f1203ec001815909ea05141568c0b010a007c178801100ae083c1a2832d1ead0046003800d1f1239c41fe8f9b014a0cdc7ab400d801a12d47ca8f990a9e000c257400d8022000c00a800d1f1d005629981728023120c16480030af205ca006c5531f31000e0008003001a0044a87868f098601746de80071ce23e3c0a28f79099a066c7cc84ed09de37fc33880151f120fbc44580ba802b035c2a984610129000e0068f7900223e3c1f180071ce23a347cc805f099a00447c780071ce23a340838f9900ee1d7c276800d1ef20f8c0a2800102b2012c2a5854d0aa63e547c483ef0176000c1078dbd1136016c7984011800200547468011033637fa008c4b51f2a00347bc8501002a3a340098f89084a0f84000950f1f32133423080e3053a36f47bf80910021004e000950f05e205640038e7101f6015c1a2819b1eae3dcc1c98dff0026018478e4015896a04aa006c4b9097a001c800802080033af47cc8037000212d4006801f1832146c3e0911f29ea022c2f280f523290046271941f0021003608e800109fe000400684b50afe12e47bc8007283e4e9c9bf8dff08ae464c24f80ef1f2a36f460c93e8801b000425a857f1f2a12e47bc850d1d7a00f40ae8f99000e39c47bf84db002a3a3495280391992103c048806b001900e67ca80071ce23af40a08dbd18320ac42158c2e801b15fc07b812d00ad00060588007055a3e3c7388ebd1f3205040b984ed03e2000425e8f7907c600e2000cebd1f1e04740038e710282012c7ca8c1903063a3404884c327460fb47c480e707ce13ec3fb87fd22221d6403b8001001a432492b820f025e37fc0ad894e800f01c409d80071d7a3e642a585570aa215547c48f951f1e0fec0ab89290d0e12d4023810b062201a47ab403d81ce00f47c44071827612ba034c6b102ae001c75e807112d6001201ec0e501be036401e8f311b7a37fc24b8134807b039406f80d91e6236f46ff937b19be10dc2238296806f15442aa8f95096a3e3a003cf99000e3e2401b8461033a37fa01bc03703323a3408480b51f1e001c7c483e71f32154c04684cd033a37fc06e91e90e8a1d2c3e491150f8e4ecc7ca84bf254e12f47bc84fb271e05447bf8f5705fa0f5201bc0b51f1e001c7c48f991c8e052c01b819d1bfe03742308199003e3a34178810523d21d143a8811a806f02d404684cd1f1e001c7c483e71f32154c7238199037a3a32003c1990a3a00dc08481991d1a071407d808d016a3e3c0aa84bf254e12f41788f79033a00f418b8dff000e0fbc1ea805700060bf41078dbd1eae0e4c06b8069065e3e6a003cf8f07c613347cc8f7f20aa0e74232800701ae036c6de826d1e6100de04681991d1a071405a8f8f1c8e09fc0a58105006e04fc08c875103323a340ce81491bfd04fe0018a94806f391c7468f8f1f323e54149854d022a4ff43ab80371002107c297408d83323a3405a8f8f033a37fc046813f1c8e051c0a68a9508aa148a0a6ce47020a3e3c0a5808d277e04620a4c08d0ed205b20a3ce8d1c8e04147ca8293277e4ff209fc199212a3e640aa80b51f1e) (ReplayFast.packedGroup 6 0x146a013c0dd004e28da033c06702b20444086805c82230d242068124821b0564001838d02190156001806702b24dac1fd805500ba043635d8c0c80cf000c1c382cf00420564033886926d5019e03383508217000c67641099596029c52340ad932202b4649400188ce0002083c46722950416233889881ff119c5d640fd88ce28d207dc467173d03de2338be281eb119c4dc40ef88ce27d2075c4671461039e2338a1081c7119c50140df88ce227206ec4671471036e2338c0681b3119c57b40d788ce3012066c4671795031e2338ba28183119c1ba40bf88ce2e0a05dc467159102e62338b48816b119c5cd40a988ce2912050c467145502667308e5f0abe3962043c46722962f9a029c49b095101462a28086805300a4028855500a5025e5b68b4c810f1504541408387a24fba03ac0990832217c1f7847c80db0ba4088806c80d743941e8405980d601d2028c0511d49001e00384ae808f03ec24c8417297d003600386a3001a0e3400181bf03861a1c28186d30d46082c0234007801a0e3400181bf0386001c90990b118ca1fb2003c1bf038a001c006838d16da007c15b80030042070c02c824b033605e4a87851900c2007c1359213055e43648318981115a0a2c6ee89311bb10166006838d0006070c125941f02f20aba006c00700ba06fc00680830006070c357822c801b070c051400786fe000c1c388b7038a01642668021037e070c0028b6d107609ac00390b100c200341f887ed01e2319c10282b7010e0a2c04b892f04fa39aa04bcddb02721952043ce731262392a02cc37f011900560a182ec80270a8c00a84b6800704ec0ce802100260a8c001805900d60adc00f808703320d0c1c380051e4a38647488f0701b64ccc3a483a680b329040e2819900b2007c0ce802100260a8c0b98097010e02a41a14087838a066404380a11482016602c81728143021c09b81c502e6067401080130546000c0cc801f257203aca5691df0d5a028404b40a9870e0882050c01f03ae526c2918fe9080210742088033283a028401f80a906ee15145a640a9950626245b08baf0c0252f43ee90d28143150c2a08989177e2f145aa8bc9170a29dc2fd86130b6a1b7412085df27cd025e7f4809315c6150456b40938a8615145664087833a008400982a30006066403582b7003e4ae40078087060e37ec745816b1e363cbc1098798810f004c0ce80210546000c03582b7003e06640e191c1070e0614618903480ff3bdc78286b31e11005617a82808027024495d801f002a0e1c1bf8003033a0664010800500fe386400992ad04ee095c4998dd480ff007c0e2813b02e648d40cc8059a13201fc0424015833204dc18c8313010e016400a40878332071409d909f06263fac09b8087040a082405d88e702e6007c03092bb010a024c2a185412936284c019862307821062049d063114d021e189813b110a224c03092bb114e007c042817300ff150c2a08fe91425000e03f801f066e066403f801f010e067401081c301260b7c827812101fe1f0404b8f171e5a32fc0e38213000607da04bd49b0a461074019409380fe007c048c31903f101fe043819901220e340498137063207e403092bb012e22b40e5807f0a45025e03092bb255a22b2049c199038a067401082a3056e01d484f9099023a3fa409d80850a865462048c021033a021c04882b7099e0c4c02e409180ba06740108c9a810f0e1c0e2802103861b8420b8250810352bc4c540258372009203cc62d0c720d1a038c3550b6a29f2035c6571bd20a1c6f6406781261952030c01f0045017e6b78d6d0aa635c202cc2e9293d0136a7c8b8480733d9c15a8f6a806f18142274011807200dc00882d1009a057402d809700b10136026803700220084405405987fe349428d404d85a60b346df902f082600449f9851e8073007c00880370a360b4c34784c3098e048c02d806707ea349201bc01105a600841c2871f0e1a192c01b80790f82077c8008b6d022d00de01b8073095d00de01082cd00220e140fd864b0c8218d41c582c705a20b4c253806102ba12e449183bb0fda410c28d9085011e10849349051086611342a781ed0aae013474c8de10b3a02a2008c0590022008402f80210072426400f805900220b1c16682d105a614640bc8175006e01c41be829508060c9404380910962447c03980a1010243641f88365006601ac069830f1b862cc459582bb1102072c6c88de31d36109c054c28f158102862a589290611021e28c8179058e008484c8011003e0b34038837d052a100c01b84af010e0284039c5050a02016a038c01f0042426401b8059002203f201bc385071600da02fc2f7054d016616693f3059500460088021058e069c29185e50bd6105c2104011804212d41638011033e541400f85192132016401b838500be0744048405f803e14cc0b9805f09da0efc02d4059804214cc16882d30716016405486cd2a260efc0b940118a6600441dc8172806f0b1c166802100ba33ac31a807080230b1c1668011070a0e2c31a8641003e00dc038c09d03a614641a34011997a008401c84b50d9a190c31b809d059a0b1c32493f302ce0454292861d253e12f400f81a90d1e46f418382ff02a6024465688a902ca016c05f823b0d220f5c24d83ef01720044274835700e201cc7eb8eaf0aaa06bc7098fbb1fa6))) (q (q (ReplayFast.packedGroup 6 0x26f442587eb04f615742d9801b1d99018601f85430a822e1202ec09315ad016e1b4805a808301045b6805ba1320002021c05b008639d426a8fba808f18fc38b403d855602b2018c09b08da40aa017c36f06d60002012c3370079005e30f85f300ea09540188017033e148a00bc5f300a6020a006c021223e18843038047070e50b2000c01f00c2005c0528001018200bc30e813b0d5e549c02e800d004a02f41228472801b0b5c09d81a502ce0adca4390e110b620ec27f811d001a1abca3b849d00f613cc03183810fd231642928377233e0372031c13b03d20f24087405d8d5e04ec04480c311c6108a000c01f002e004404a861d003e029400b8061000200bc06e800d072e0e4438d883b064e03f427a867d0d2652d435c82b7107e03447f2847b01cd000600f80a5002e018402e80650002018a032c089056e54c42fc405d803e00bc00b813b034a059c052806100ba0adc88f824119c217f4502405d803e005c0178391001a04ec357833d0676032411640018a8a3cbc00f8001002e00bc02e4063814a005c509802f17a2283c006813b20e220eca5a81a507e20adc064806680bb3ae407281b3027639ba02dc3b3176a48c402140478486325488f80471c350036006946e80ab150407c4041a132005a013c6930d360122008c0210022007406283850161004600880731075004601380111fd6005a01ec05d003a0e6201dc30901e2262a017c00d002d0096175802f0d5e0354124401d804200940d2801d004d009600e8025004f00440bd8016804b00941c28021034e009c0ab86cd058e18dc3218421070a009401086cd08da148a013c021034e00941c2802100b6009c99d908f003a004400b40278c3e126c25586cc804b05cc00ec13b06fa0074291949b083a0aba00ec13b06fa0c6c66592790d5e089c00e835f09e601b40608519057a09cc13185a9021d008e006801b8036005c011800319c5008e00d8017038a00840b0922f18ba252c011838718d1008e0328d0321b1006e00d8055003e000c0e28023004a269418440258006497c00f40238006007c92f8003003e01540e2801b134a46fc4c5831b040e517a00dc1c5001a006c917838d004231a200dc1c3069600f200bc0850003000400d80ce800301dc000861d002d006e000861d00ee1c7c00bc0270239000600d8001002e0dbc0f3833700ba03a404540178d36029400b82b705ce008a00dc69b014a005c15b8001023a150c30382cd00360dbc8ca833700c6134200dc8370045005e0008243057a181c3108341002e008c1b784512921005e00d8017023a000405294db290a1a042a182430d360094506860f092a4a3c2fe89f8804b1a04a6b81f52112009443290df223e047a00dc00129ae07d400b811d0a86536c073948509b203aa00bc0010c0e01a2000c03b0036029402088dd056e0b1c00b871f00020cdc93f4041808200ec03b801b223e26dc4d683ad0165010641980168077005c01d883301cd00ee00b801b223e02da00dc61d1376037400b871f000201dc51b86790992215c86f80b8802f047430e84cd014a01dc22e803b020a037c06e80f501fa13dc020911f01c6005c15b801b0b661ad441f8fe5211202ac073401b80ee03f491580a0802f180427b854306ee185c448883723f603dc1bd81a310c6199416e82db107e101420387f52066005c26f82230035010627b80f5047e150c32d865d0cfa09bc01182b7058203ac86b886310c21fd43db84dd06b60ed40b38fe901cd00ee266861d00ee117408e80a5008228dc4db8543007603b43408023058228bc3078e49223e02ba076c03b0bfe01dc21780ab141d0106266861d00ee117408e80a5004e13dc33c8543223e0eb4020928f22ce10bc15b860f10aa20242ba85b3245602ac50640a181d6028433d85b501d9033e29981c5081502de2a386150d36029436e80f501c608fc05b88652882160c05040b7814a224415b94d928260cdc06040af8a4e2802052c0a5023a02dc28780a5023a02dc38e80af0e2502de05b80a5021902de052811d019e27dc05b89e701de27a430a89f30d2617f433c871f038a4a3c2a3808509fe02c2067c0a5023102de08b80a5814a18744fb40a581de02944f980b713d2447c28589e6816f02944f980ef015e447c4f3919d109e3f940678543010a1a2c05b40cf814a27cc34986f521ae185c0ff82b72166021408880a513e603bc33c919d019e2152052d11f015e046c04281010149046e08d884f1fca150c01a90d70c2e07fc74282b6823703bc88f89e7055227ba08ccb5b0239045e81e811c8223447c04f410d90660472031c0030721012650d8049212e007a024cb5d095e012456f8111109e03dc5f2862700c62eaa07bc24106ee185c37b4063895e007c3788be50a8a03da024c4af00c6012407b4063895e18a45f281170a8a215c5d590df122a46dc25280d107660fbc5ee85a103ea51ec80c806281ef007c07b852b02322184392810c82332f9486b88e717b9045e50d811181ee14ac086d05b17ad02e64738e311066239c509884b1465027e30e8b4b017201dc5a386930cf2043404f928f0bee2d0a04fc61d1696027c01f8543095d043630e8b4b0c2a185c3078b3d0b2e003a04fcb6d013d028e2a2817c813f007c4f34067813e028c14c40558386071403380550042056425a894b1a06) (ReplayFast.packedGroup 5 0xc6c04692350caa0d9c12f800b07f200dc440804300362ebc5a6801901fd00261fa83ef0986010c29280490326114c03f876f04b2437c5418a7d00e220f2000d11f07020234257854b003e0b7c1c2838700ee00049bd80090636067c09b85231fd2526c2f9841d006642ec0ea803101a60c1c01e40098122016c01788d726f601dc2a582f1070a0e041c381a501020c1c0078009200251e424e81028013069428c84bd096a01e4243832902ee07344a8804f00521304820804b00121eb402f80990efe0964413400f834a05d49bd82f1050a032410381e50116121c25a8951024605dc032400180b600bc1c3801f070200740d39019035200040558091008e187c04e8417002d00060078387034e06a40b3805b0e1a006c017802b070202340b9801f003a01840fc86910d5a0c641518027005a0004083402d80c200b442b91c901ae021c06d80cd09ee0152016c0610fc21e4c0168b55009a29dc1208c1f04b900b68698050804f024c02e8af515c603cc06c40178c3e011c34480530942015a007c3870352069c02d870d003600bc015801f05be1a3c1c0808d02e60074013802d02ca1464473831900b20a8c007861f002e011c1a3402d996e330c0168f69039e3852013c92b070202340988c5d08f2252c00f82df005e0074688800f00b24144089830e801f1c3400f82f1070202340b9805b070e00bc00e80270212003c0538ac71582028c05d400f801e006c0178019015100ae9bd942f034d009e0708d8f1b4a36ac0d7820c800300bc0008b6d05e2174c00c885710aa213c42c809f03fe1e4c86f88091fca1dc45ba860f21ae00d42a2804914ae242404b8679014e02ac0ca800f035e06c42aa823d07421ae412e85bb0981006601f85d310b21dc44278fe5002200045b68027005603dc031804502ce0062022cb6d034a148c7f485f3011e239c18c90bb00d10066000802b007e174c42c877100c6009442780f71fca004419b8b6d004e0b7c0fc86ad00ce01f403d82ab008a106ca0f887907a64f8400c9528808b01f45b6806f07a201b4183942700d2032c022406d8d1e0c7a033c17900022db43568067033e0c6409882a300d2105c30f804708fa014c02bc3470c8a015ca8e823880d3024c568406780020bc40d4831b11ae020408a8307032652c40d7812300cb019ca3c84172002121c25a806480cf05d4632942700ae022c03781e5096a0e8c032c029041a013a031c011066e06b400181bf03860e1c12981670336064c0098115007500fe0088001066e042c1c8401b800200ac294852b018e2db447380b5007e150c86b886521be03ec27b85250a36100420b8fdf017e)) (q (ReplayFast.packedGroup 3 0x714001831b03960d3c0068cec800b000400f833700220e42000c001000a124c012801e800b124c00f82f10002008c8d4837f0042001c0028003037e070c18d80090656002c01c865504561c0402180151cf6154c73b400b838606fc01082f50a0e148a004c37f005e000400f8369004646a4001831b03ea4f3c3568691038630d40df808d00420014003868f035a48d40b3819b002600ec44281150016120c17a8009001e010c45083d300d651d429280630ee6216c40a85d30aca159c2a184f701b5003e024845300fe096452b8a8306c628f2005c02f00020dfc00f8369004646a40cd8021037e070c0098003186a) (ReplayFast.packedGroup 0 0x410002007c19b8343000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29381 : (runProg 6 (evenMask 217) (s29381,get4 s29381 0) p29381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h64 h78 h79 h91 h96 h106 h109 h111 h114 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s29381 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z948 91),(R Z4846 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1871,(R Z5862 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R (R Z7006 u95 95) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3996 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1127,Z5163,Z1127,Z1127⟩,⟨(R Z2029 u111 111),(R Z6222 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2953 57),Z7302,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,Z4374,Z387,Z387⟩,⟨Z1325,Z5337,Z1325,Z1325⟩,⟨(R u106 Z2270 106),Z6514,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3259 u95 95) u125 125),Z7540,(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨(R u96 Z1645 96),Z5660,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2505 u111 111),Z6781,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3491,(R Z7754 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3786,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R (R Z4883 u78 78) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1929,Z6002,Z1929,Z1929⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7065 u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z225,Z4122,Z225,Z225⟩,⟨Z1174,Z5197,Z1174,Z1174⟩,⟨(R u120 Z2066 120),Z6298,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z3027 121),Z7429,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4420,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1391 91),Z5387,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6602,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3317,(R (R Z7604 u64 64) u95 95),Z3317,Z3317⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4722,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u65 Z1698 65),Z5706,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6823,Z2639,Z2639⟩,⟨Z3551,(R Z7787 u95 95),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5067 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,Z6078,Z1963,Z1963⟩,⟨(R u120 Z2900 120),(R Z7133 u30 30),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z303 u15 15),Z4197,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1213 96),Z5247,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2182 106),(R Z6362 u30 30),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3092,(R Z7457 u95 95),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z551 4),Z4526,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1429 91),Z5525,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,Z6666,Z2406,Z2406⟩,⟨Z3382,(R Z7677 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z791 79),(R Z4772 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1797,Z5744,Z1797,Z1797⟩,⟨(R Z2689 u56 56),(R Z6854 u95 95),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3606,(R Z7834 u111 111),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3882,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,Z5114,Z1103,Z1103⟩,⟨Z1986,Z6146,Z1986,Z1986⟩,⟨(R u57 Z2922 57),Z7210,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4269,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z5283,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2214,(R Z6446 u64 64),Z2214,Z2214⟩,⟨(R Z3179 u64 64),(R Z7486 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4604,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5558,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2475 u64 64),Z6736,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3428,(R Z7720 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z885,(R Z4796 u78 78),Z885,Z885⟩,⟨(R u4 Z1831 4),Z5810,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z6942,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3757,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z958 91),(R Z4852 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1883 53),Z5954,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2788 117),Z7017,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4016 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,Z5175,Z1135,Z1135⟩,⟨Z2045,Z6238,Z2045,Z2045⟩,⟨(R u121 Z2976 121),(R Z7358 u30 30),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4385,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1334,Z5354,Z1334,Z1334⟩,⟨Z2274,(R Z6530 u64 64),Z2274,Z2274⟩,⟨(R u120 Z3292 120),(R Z7566 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z661,(R Z4674 u114 114),Z661,Z661⟩,⟨(R u96 Z1649 96),Z5677,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6787,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R (R Z7758 u30 30) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4888 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,(R Z6018 u111 111),Z1939,Z1939⟩,⟨(R u117 Z2847 117),(R Z7073 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z249,Z4142,Z249,Z249⟩,⟨(R Z1179 u95 95),Z5203,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u120 Z2073 120),(R Z6314 u95 95),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7438,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4486,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1409,Z5398,Z1409,Z1409⟩,⟨Z2363,(R Z6618 u111 111),Z2363,Z2363⟩,⟨Z3341,Z7641,Z3341,Z3341⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4730,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R Z1734 u42 42),Z5720,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,(R Z6829 u30 30),Z2658,Z2658⟩,⟨Z3570,(R (R (R Z7795 u64 64) u95 95) u111 111),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3863,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),Z5076,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z6094,Z1968,Z1968⟩,⟨(R u120 Z2904 120),(R Z7141 u95 95),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u79 Z315 79),Z4211,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1219 96),Z5256,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6382,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3097,Z7464,Z3097,Z3097⟩⟩,⟨⟨(R u4 Z560 4),Z4536,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1433 96),Z5530,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6682,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3388,(R Z7682 u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4778 u78 78) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5751,Z1805,Z1805⟩,⟨(R u120 Z2699 120),Z6870,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3620,(R Z7839 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,Z5135,Z1110,Z1110⟩,⟨Z2001,Z6162,Z2001,Z2001⟩,⟨(R u121 Z2930 121),Z7243,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4280,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5295,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2235,Z6466,Z2235,Z2235⟩,⟨(R Z3183 u30 30),(R Z7500 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z605,Z4616,Z605,Z605⟩,⟨(R u96 Z1527 96),Z5570,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2491,(R Z6745 u111 111),Z2491,Z2491⟩,⟨Z3445,(R Z7727 u111 111),Z3445,Z3445⟩⟩,⟨⟨Z901,(R Z4815 u78 78),Z901,Z901⟩,⟨(R u4 Z1837 4),(R Z5838 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),(R Z6968 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z4857 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5970,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2818 53),(R Z7026 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4030 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,(R Z5180 u114 114),Z1151,Z1151⟩,⟨(R Z2054 u56 56),Z6262,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2999,(R (R Z7396 u64 64) u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),Z4396,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1370 91),Z5362,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2281 106),(R Z6550 u30 30),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u120 Z3301 120),(R Z7577 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z670,(R Z4686 u114 114),Z670,Z670⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5688,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2581,(R Z6792 u64 64),Z2581,Z2581⟩,⟨Z3530,(R (R Z7763 u30 30) u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z4896 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1948,Z6034,Z1948,Z1948⟩,⟨(R u120 Z2892 120),(R Z7081 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z254,(R Z4166 u114 114),Z254,Z254⟩,⟨(R Z1203 u32 32),Z5224,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2173 106),Z6330,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3052,(R Z7445 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4502,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1418 u27 27),(R Z5407 u114 114),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2372 u45 45),Z6634,(R Z2372 u45 45),(R Z2372 u45 45)⟩,⟨Z3355,(R (R Z7651 u30 30) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z773,(R Z4761 u78 78),Z773,Z773⟩,⟨(R Z1761 u114 114),(R Z5732 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2665,(R Z6840 u30 30),Z2665,Z2665⟩,⟨Z3585,(R Z7807 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),Z5085,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z6110,Z1974,Z1974⟩,⟨(R u120 Z2908 120),(R Z7162 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u79 Z327 79),Z4227,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5263,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2191,Z6402,Z2191,Z2191⟩,⟨Z3101,Z7475,Z3101,Z3101⟩⟩,⟨⟨(R u4 Z566 4),Z4550,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1458,Z5537,Z1458,Z1458⟩,⟨Z2458,(R Z6698 u64 64),Z2458,Z2458⟩,⟨Z3415,(R (R Z7688 u30 30) u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),(R Z4783 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5799,Z1815,Z1815⟩,⟨(R u53 Z2721 53),(R Z6878 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3641,(R (R Z7847 u64 64) u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3971,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R Z5142 u114 114),Z1116,Z1116⟩,⟨Z2010,Z6178,Z2010,Z2010⟩,⟨(R u121 Z2938 121),(R (R Z7256 u30 30) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4292 u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,Z5306,Z1288,Z1288⟩,⟨(R Z2239 u105 105),Z6486,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3207 u125 125),(R Z7511 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R Z623 u15 15) u45 45),(R Z4649 u114 114),(R (R Z623 u15 15) u45 45),(R (R Z623 u15 15) u45 45)⟩,⟨(R u96 Z1539 96),Z5578,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2495,(R Z6761 u111 111),Z2495,Z2495⟩,⟨Z3456,(R (R Z7735 u30 30) u95 95),Z3456,Z3456⟩⟩,⟨⟨(R Z915 u114 114),(R Z4821 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1853 68),Z5844,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),(R Z6982 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4871 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),Z5986,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4041 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,Z5190,Z1161,Z1161⟩,⟨(R u120 Z2059 120),Z6278,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3010 57),Z7419,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4410,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1387 91),Z5371,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u109 Z2330 109),(R Z6562 u30 30),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u120 Z3307 120),(R Z7593 u30 30),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4692 u114 114),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 (R Z1657 u95 95) 96),(R Z5697 u114 114),(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2623,Z6802,Z2623,Z2623⟩,⟨Z3545,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3837,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1018,(R Z4903 u78 78),Z1018,Z1018⟩,⟨Z1957,Z6058,Z1957,Z1957⟩,⟨(R u120 Z2896 120),(R (R Z7128 u30 30) u95 95),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4182,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5230,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2177 106),(R Z6346 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3075 u64 64),(R (R Z7450 u30 30) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),Z4511,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1424 91),Z5416,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z6650 u64 64),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3373,(R Z7666 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4766 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1788,Z5737,Z1788,Z1788⟩,⟨Z2670,(R (R Z6845 u30 30) u111 111),Z2670,Z2670⟩,⟨Z3593,(R Z7824 u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3878,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,Z5108,Z1088,Z1088⟩,⟨Z1979,Z6126,Z1979,Z1979⟩,⟨(R u57 Z2914 57),Z7188,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4246,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),Z5278,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2200,Z6426,Z2200,Z2200⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7480 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4596,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1471 u30 30),(R Z5553 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2465,Z6718,Z2465,Z2465⟩,⟨Z3422,(R Z7697 u95 95),Z3422,Z3422⟩⟩,⟨⟨Z869,(R Z4790 u78 78),Z869,Z869⟩,⟨(R u4 Z1822 4),(R Z5805 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z6891 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3986 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1123,Z5158,Z1123,Z1123⟩,⟨(R Z2025 u111 111),Z6206,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2947 57),(R Z7286 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4304,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1313 u30 30),Z5329,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2259,(R Z6494 u30 30),Z2259,Z2259⟩,⟨(R Z3234 u64 64),(R (R Z7522 u30 30) u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z4661,(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5585,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R Z2501 u111 111),Z6773,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3471,(R (R Z7747 u30 30) u64 64),Z3471,Z3471⟩⟩,⟨⟨Z940,(R Z4838 u78 78),Z940,Z940⟩,⟨(R u68 Z1860 68),Z5851,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z6995 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,(R Z4847 u78 78),Z950,Z950⟩,⟨(R u53 Z1874 53),Z5867,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7008 u64 64) u95 95),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4006 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1128,Z5164,Z1128,Z1128⟩,⟨Z2030,Z6226,Z2030,Z2030⟩,⟨(R u57 Z2955 57),(R Z7304 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4376,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,Z5338,Z1326,Z1326⟩,⟨(R u106 Z2271 106),Z6518,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R (R Z3260 u95 95) u111 111) u125 125),Z7541,(R (R (R Z3260 u95 95) u111 111) u125 125),(R (R (R Z3260 u95 95) u111 111) u125 125)⟩⟩,⟨⟨Z656,Z4668,Z656,Z656⟩,⟨(R u96 Z1646 96),Z5661,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6783 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,(R Z7755 u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R Z4884 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,Z6006,Z1931,Z1931⟩,⟨(R u117 Z2844 117),(R Z7067 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z228,Z4126,Z228,Z228⟩,⟨(R Z1176 u95 95),Z5199,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u120 Z2068 120),Z6302,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3028 121),Z7430,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4470,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5388,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z6606,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨Z3319,(R Z7626 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4725,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R Z1706 u105 105),Z5707,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2645,Z6825,Z2645,Z2645⟩,⟨Z3564,(R (R Z7788 u95 95) u111 111),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),Z5070,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1964,Z6082,Z1964,Z1964⟩,⟨(R u120 Z2901 120),(R (R Z7134 u30 30) u111 111),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z304,Z4198,Z304,Z304⟩,⟨(R u120 Z1215 120),Z5249,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6370,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z3094,(R (R Z7458 u95 95) u111 111),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z554 4),(R Z4530 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1430 91),(R Z5526 u114 114),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,(R Z6670 u64 64),Z2407,Z2407⟩,⟨Z3384,Z7678,Z3384,Z3384⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4773 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1799,Z5745,Z1799,Z1799⟩,⟨(R Z2692 u56 56),(R (R Z6855 u64 64) u95 95),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3609,Z7835,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3883,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1104,Z5129,Z1104,Z1104⟩,⟨Z1988,Z6150,Z1988,Z1988⟩,⟨(R u57 Z2927 57),(R Z7214 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4270,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5284,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z6450,Z2223,Z2223⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7487 u64 64) u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4610,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5566 u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2477 u64 64),(R Z6738 u30 30),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3430,(R Z7722 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z887,(R Z4797 u78 78),Z887,Z887⟩,⟨(R u4 Z1833 4),Z5814,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R Z6945 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z961 91),(R (R Z4853 u78 78) u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1887 53),Z5958,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2789 117),Z7018,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4022 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,Z5176,Z1137,Z1137⟩,⟨(R Z2051 u56 56),Z6242,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7359 u30 30) u111 111),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4386,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,(R Z5357 u114 114),Z1336,Z1336⟩,⟨Z2275,(R Z6538 u30 30),Z2275,Z2275⟩,⟨(R u96 Z3297 96),Z7567,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z663,(R Z4676 u114 114),Z663,Z663⟩,⟨(R u96 Z1650 96),Z5678,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6788,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,(R Z7759 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R Z4892 u78 78) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z6022,Z1942,Z1942⟩,⟨(R u117 Z2848 117),Z7076,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z250,Z4146,Z250,Z250⟩,⟨(R Z1180 u95 95),Z5205,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u120 Z2076 120),Z6318,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3039 121),Z7439,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4489 u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1410,Z5400,Z1410,Z1410⟩,⟨Z2364,Z6622,Z2364,Z2364⟩,⟨Z3351,(R Z7642 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4756 u78 78),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1735,Z5722,Z1735,Z1735⟩,⟨Z2659,(R Z6836 u111 111),Z2659,Z2659⟩,⟨Z3581,(R (R Z7796 u64 64) u95 95),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z5077,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,(R Z6098 u64 64),Z1971,Z1971⟩,⟨(R u120 Z2905 120),(R (R Z7144 u64 64) u95 95),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u79 Z316 79),Z4218,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u96 Z1222 96),Z5257,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6386,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z3098,(R Z7467 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z561 4),Z4542,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1438 96),Z5531,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2454,(R Z6686 u64 64),Z2454,Z2454⟩,⟨Z3390,(R Z7684 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),(R Z4779 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z5752,Z1808,Z1808⟩,⟨(R u120 Z2709 120),(R Z6873 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3633,(R (R Z7841 u64 64) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3907,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,Z5136,Z1113,Z1113⟩,⟨Z2002,(R Z6166 u64 64),Z2002,Z2002⟩,⟨(R u121 Z2932 121),(R Z7247 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4286,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5296,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2236 u105 105) u111 111),Z6470,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3200,Z7501,Z3200,Z3200⟩⟩,⟨⟨Z607,Z4618,Z607,Z607⟩,⟨(R u96 Z1528 96),Z5571,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2492,(R Z6747 u64 64),Z2492,Z2492⟩,⟨Z3446,(R (R Z7731 u64 64) u111 111),Z3446,Z3446⟩⟩,⟨⟨Z911,(R Z4817 u78 78),Z911,Z911⟩,⟨(R u4 Z1838 4),(R Z5840 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R Z6970 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4858 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z5974,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R Z7030 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4038 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1152,(R Z5181 u114 114),Z1152,Z1152⟩,⟨(R Z2055 u56 56),Z6266,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3000 57),(R Z7401 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4398 u114 114),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u91 Z1375 91),Z5364,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2282 106),(R Z6553 u30 30),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u96 Z3303 96),Z7586,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4689 u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u96 (R Z1654 u95 95) 96),Z5691,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨Z2582,(R Z6796 u30 30),Z2582,Z2582⟩,⟨Z3531,(R Z7764 u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z4897 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1950,Z6038,Z1950,Z1950⟩,⟨(R u120 Z2893 120),(R Z7108 u30 30),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z257,(R Z4168 u114 114),Z257,Z257⟩,⟨(R (R Z1204 u32 32) u56 56),Z5226,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u106 Z2174 106),Z6334,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3072,(R Z7447 u30 30),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z526 79),Z4506,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5410,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6638,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3357,(R (R Z7657 u95 95) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4762 u78 78) u114 114),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨Z2666,(R Z6842 u30 30),Z2666,Z2666⟩,⟨Z3586,Z7810,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),Z5086,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R u120 Z2909 120),(R Z7167 u111 111),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z330,(R Z4230 u114 114),Z330,Z330⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5265,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2194,(R Z6410 u30 30),Z2194,Z2194⟩,⟨Z3102,(R Z7476 u111 111),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z574 68),Z4551,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1461,Z5540,Z1461,Z1461⟩,⟨Z2459,(R Z6702 u111 111),Z2459,Z2459⟩,⟨Z3417,(R Z7691 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z854 65),(R Z4785 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,Z5800,Z1816,Z1816⟩,⟨(R u53 Z2724 53),(R Z6880 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,(R Z7848 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3982 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,Z5145,Z1117,Z1117⟩,⟨Z2013,Z6190,Z2013,Z2013⟩,⟨(R u121 Z2943 121),(R (R Z7264 u64 64) u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4294,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,Z5310,Z1302,Z1302⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z6489 u64 64),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R Z3209 u125 125),(R Z7513 u95 95),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4650 u114 114),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1541 96),Z5579,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2496,(R Z6763 u64 64),Z2496,Z2496⟩,⟨Z3458,(R (R (R Z7740 u30 30) u64 64) u95 95),Z3458,Z3458⟩⟩,⟨⟨(R Z916 u114 114),(R Z4823 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1854 68),Z5845,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z6985,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z4873 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5989 u30 30),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7036 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4042 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1162,Z5191,Z1162,Z1162⟩,⟨(R u120 Z2062 120),Z6286,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3011 57),(R Z7422 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4414,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5372,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R Z6566 u30 30) u64 64),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨(R u120 (R u96 Z3308 96) 120),(R (R Z7594 u30 30) u111 111),(R u120 (R u96 Z3308 96) 120),(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨(R u79 Z733 79),Z4698,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 Z1658 96),Z5700,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2634,(R Z6805 u64 64),Z2634,Z2634⟩,⟨Z3547,(R (R Z7768 u30 30) u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3841,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z5062,Z1023,Z1023⟩,⟨Z1959,(R Z6062 u30 30),Z1959,Z1959⟩,⟨(R u120 Z2897 120),(R Z7129 u30 30),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4186,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5232,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2178 106),Z6350,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3084,(R Z7451 u30 30),Z3084,Z3084⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4518,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5417,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u106 Z2385 106),Z6654,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3375,(R Z7672 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4767 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1789,(R Z5740 u114 114),Z1789,Z1789⟩,⟨Z2674,(R Z6846 u30 30),Z2674,Z2674⟩,⟨Z3594,(R Z7826 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3879,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1098 u30 30),(R Z5109 u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1982,(R Z6130 u30 30),Z1982,Z1982⟩,⟨(R u57 Z2917 57),Z7191,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4250,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),(R Z5279 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z6430,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7482 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4598 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1472 u30 30),Z5554,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2467,(R Z6722 u95 95),Z2467,Z2467⟩,⟨Z3424,(R Z7703 u95 95),Z3424,Z3424⟩⟩,⟨⟨Z873,(R Z4792 u78 78),Z873,Z873⟩,⟨(R u4 Z1825 4),(R Z5806 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),(R Z6900 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3987 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1124,(R Z5159 u114 114),Z1124,Z1124⟩,⟨Z2026,Z6210,Z2026,Z2026⟩,⟨(R u57 Z2948 57),(R (R Z7291 u64 64) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4306,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1315,Z5331,Z1315,Z1315⟩,⟨(R Z2264 u42 42),Z6502,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3235 u64 64),(R Z7525 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z4662,(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5586,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R Z2502 u111 111),(R Z6776 u111 111),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3472,(R Z7750 u30 30),Z3472,Z3472⟩⟩,⟨⟨(R Z941 u27 27),(R Z4840 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1862 68),Z5852,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),(R (R Z6998 u30 30) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3754,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z952 91),(R Z4848 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1877 53),Z5868,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7009,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4008 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R Z5172 u114 114),Z1129,Z1129⟩,⟨Z2032,(R Z6230 u64 64),Z2032,Z2032⟩,⟨(R u121 Z2973 121),(R Z7306 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4378,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z5339,Z1328,Z1328⟩,⟨(R u106 Z2272 106),(R Z6522 u111 111),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u125 125),(R Z7560 u64 64),(R (R (R Z3261 u95 95) u111 111) u125 125),(R (R (R Z3261 u95 95) u111 111) u125 125)⟩⟩,⟨⟨Z657,Z4670,Z657,Z657⟩,⟨(R u96 Z1647 96),Z5662,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6784 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R (R Z7756 u30 30) u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4886 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,Z6010,Z1935,Z1935⟩,⟨(R u117 Z2845 117),Z7070,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z238,Z4128,Z238,Z238⟩,⟨(R Z1177 u95 95),Z5201,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u120 Z2070 120),Z6306,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7431 u111 111),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4478,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5389,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2348,Z6610,Z2348,Z2348⟩,⟨Z3331,(R (R Z7631 u64 64) u111 111),Z3331,Z3331⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4726,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1712,Z5718,Z1712,Z1712⟩,⟨Z2646,(R Z6826 u111 111),Z2646,Z2646⟩,⟨Z3566,(R (R Z7790 u64 64) u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),Z5071,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,Z6086,Z1965,Z1965⟩,⟨(R u120 Z2902 120),(R Z7135 u30 30),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z306 u15 15),Z4199,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 Z1216 96),Z5251,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6374,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z3095,(R (R Z7460 u64 64) u95 95),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z555 4),Z4534,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1431 96),Z5527,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2409,Z6674,Z2409,Z2409⟩,⟨Z3385,(R Z7679 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4775 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1802,Z5746,Z1802,Z1802⟩,⟨(R u120 Z2697 120),Z6858,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3610,(R Z7836 u64 64),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3884,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1105,Z5131,Z1105,Z1105⟩,⟨Z1995,Z6154,Z1995,Z1995⟩,⟨(R u57 Z2928 57),(R Z7228 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4271,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R Z5292 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,(R Z6454 u30 30),Z2224,Z2224⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7488 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z595,Z4612,Z595,Z595⟩,⟨(R (R Z1497 u95 95) u125 125),Z5567,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2478 u64 64),(R Z6739 u95 95),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3441,(R Z7724 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z888,(R Z4798 u78 78),Z888,Z888⟩,⟨(R u4 Z1834 4),Z5815,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6952,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,(R Z4854 u78 78),Z966,Z966⟩,⟨(R u117 Z1900 117),Z5962,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,Z7020,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R Z4023 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1143,Z5177,Z1143,Z1143⟩,⟨Z2052,Z6250,Z2052,Z2052⟩,⟨(R u121 Z2979 121),(R (R Z7361 u30 30) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4388,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z5360,Z1337,Z1337⟩,⟨(R u106 Z2279 106),(R Z6542 u30 30),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u120 (R u96 Z3299 96) 120),(R Z7575 u111 111),(R u120 (R u96 Z3299 96) 120),(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨Z665,(R Z4682 u114 114),Z665,Z665⟩,⟨(R u96 Z1651 96),Z5679,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6789,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,(R (R Z7760 u30 30) u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R (R Z4893 u78 78) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,(R Z6026 u64 64),Z1945,Z1945⟩,⟨(R u120 Z2890 120),Z7077,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z251,Z4154,Z251,Z251⟩,⟨(R Z1181 u95 95),Z5206,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2078,Z6322,Z2078,Z2078⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7441 u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4490 u114 114),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5401,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2368,(R Z6626 u64 64),Z2368,Z2368⟩,⟨Z3352,(R (R Z7643 u30 30) u95 95),Z3352,Z3352⟩⟩,⟨⟨Z758,(R Z4757 u78 78),Z758,Z758⟩,⟨(R u106 Z1743 106),Z5723,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2660,(R Z6838 u64 64),Z2660,Z2660⟩,⟨Z3582,Z7803,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),Z5079,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,Z6102,Z1972,Z1972⟩,⟨(R u120 Z2906 120),(R Z7151 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u79 Z321 79),Z4220,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5259,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨Z3099,(R Z7471 u111 111),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z563 4),Z4544,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1439 96),Z5533,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2455,(R Z6690 u111 111),Z2455,Z2455⟩,⟨Z3412,(R (R Z7686 u64 64) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z843 65),(R Z4781 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,(R Z5796 u114 114),Z1813,Z1813⟩,⟨(R u120 Z2710 120),Z6874,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3635,(R Z7843 u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3950 u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,Z5137,Z1114,Z1114⟩,⟨Z2007,Z6170,Z2007,Z2007⟩,⟨(R u121 Z2934 121),(R Z7251 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4290 u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5297,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2237 u105 105) u111 111),Z6474,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R Z3205 u125 125),(R Z7502 u30 30),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4619,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u96 Z1530 96),(R Z5572 u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2493,Z6758,Z2493,Z2493⟩,⟨Z3451,(R Z7732 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R Z913 u114 114),(R Z4819 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1848 68),(R Z5841 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R Z6979 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z4869 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),Z5978,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),(R Z7031 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4039 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1156,(R Z5182 u114 114),Z1156,Z1156⟩,⟨(R Z2056 u56 56),Z6270,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3001 57),Z7403,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,Z4402,Z440,Z440⟩,⟨(R u91 Z1377 91),Z5368,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2284 106),(R Z6554 u30 30),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u120 (R u96 Z3305 96) 120),(R Z7587 u64 64),(R u120 (R u96 Z3305 96) 120),(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4690 u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5692,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2585,Z6798,Z2585,Z2585⟩,⟨Z3534,(R (R Z7765 u30 30) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u68 Z1015 68),(R Z4901 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1952,Z6042,Z1952,Z1952⟩,⟨(R u120 Z2894 120),Z7114,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z275 u78 78),Z4170,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1205 u56 56),Z5228,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2175 106),(R Z6338 u111 111),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3073 u64 64),(R Z7448 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),Z4508,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1420 u32 32),Z5411,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u109 Z2376 109),(R Z6642 u111 111),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3359,(R (R Z7659 u64 64) u95 95),Z3359,Z3359⟩⟩,⟨⟨(R Z780 u15 15),(R Z4763 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1782,Z5735,Z1782,Z1782⟩,⟨Z2668,(R Z6843 u30 30),Z2668,Z2668⟩,⟨Z3589,(R Z7814 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,Z5087,Z1070,Z1070⟩,⟨Z1976,Z6118,Z1976,Z1976⟩,⟨(R u120 Z2910 120),(R Z7169 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z334,Z4236,Z334,Z334⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨Z2196,Z6418,Z2196,Z2196⟩,⟨Z3103,(R Z7478 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u68 Z577 68),Z4552,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1469 u30 30),Z5541,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2461,(R (R Z6706 u64 64) u111 111),Z2461,Z2461⟩,⟨Z3418,(R (R Z7694 u30 30) u111 111),Z3418,Z3418⟩⟩,⟨⟨Z859,(R Z4787 u78 78),Z859,Z859⟩,⟨Z1817,Z5801,Z1817,Z1817⟩,⟨(R u53 Z2725 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,(R (R Z7850 u64 64) u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3984 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,Z5146,Z1118,Z1118⟩,⟨Z2022,(R Z6194 u30 30),Z2022,Z2022⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7277 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u68 Z372 68),Z4302,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1310 u30 30),Z5311,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2242,(R Z6490 u64 64),Z2242,Z2242⟩,⟨(R Z3232 u64 64),Z7520,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z4654,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R Z1551 u78 78),Z5580,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2497,Z6765,Z2497,Z2497⟩,⟨Z3469,(R Z7742 u30 30),Z3469,Z3469⟩⟩,⟨⟨Z917,(R Z4824 u78 78),Z917,Z917⟩,⟨(R u68 Z1857 68),Z5846,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6991 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z4874 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5990 u30 30),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7058 u30 30),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4043 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,Z5192,Z1165,Z1165⟩,⟨(R u120 Z2064 120),(R Z6290 u64 64),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3013 57),(R Z7424 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4416,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5383,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R Z6570 u95 95),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨(R u96 Z3309 96),(R (R Z7596 u30 30) u64 64),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨(R u79 Z736 79),Z4702,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u1 Z1663 1),Z5701,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z6809 u95 95),Z2635,Z2635⟩,⟨Z3548,(R Z7783 u95 95),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),Z5064,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,Z6070,Z1961,Z1961⟩,⟨(R u120 Z2898 120),(R Z7131 u30 30),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z281,Z4190,Z281,Z281⟩,⟨(R u96 Z1210 96),Z5233,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2180 106),Z6354,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3086,(R (R Z7452 u30 30) u64 64),Z3086,Z3086⟩⟩,⟨⟨Z546,Z4519,Z546,Z546⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5521,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u106 Z2386 106),Z6658,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3376,Z7673,Z3376,Z3376⟩⟩,⟨⟨(R Z784 u32 32),(R Z4768 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1790,(R Z5741 u114 114),Z1790,Z1790⟩,⟨Z2675,(R (R Z6847 u30 30) u64 64),Z2675,Z2675⟩,⟨Z3595,(R (R Z7831 u64 64) u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1100 u30 30),Z5110,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1984,Z6138,Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z7197,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4258,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),Z5280,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2210,Z6434,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7483 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4600 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,Z5556,Z1473,Z1473⟩,⟨Z2469,(R Z6730 u64 64),Z2469,Z2469⟩,⟨Z3425,(R (R Z7704 u64 64) u95 95),Z3425,Z3425⟩⟩,⟨⟨Z877,(R (R Z4793 u78 78) u114 114),Z877,Z877⟩,⟨(R u4 Z1827 4),Z5808,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),(R Z6907 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3988 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,Z5160,Z1125,Z1125⟩,⟨(R Z2027 u111 111),Z6214,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2950 57),(R Z7297 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4308,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1317,Z5333,Z1317,Z1317⟩,⟨(R Z2268 u42 42),Z6506,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3237,(R (R Z7528 u30 30) u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u109 Z645 109),Z4663,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1643 96),Z5654,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2503 u111 111),(R Z6778 u64 64),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3475,(R Z7752 u30 30),Z3475,Z3475⟩⟩,⟨⟨(R Z942 u27 27),(R Z4842 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1863 68),(R Z5856 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),(R Z6999 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z954 91),(R Z4850 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1881 53),Z5872,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7015 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z175,(R Z4014 u78 78),Z175,Z175⟩,⟨Z1134,Z5173,Z1134,Z1134⟩,⟨Z2041,Z6234,Z2041,Z2041⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7342 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4380,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,Z5352,Z1331,Z1331⟩,⟨Z2273,Z6526,Z2273,Z2273⟩,⟨(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R Z7565 u64 64) u111 111),(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R (R Z3263 u95 95) u111 111) u125 125)⟩⟩,⟨⟨Z659,Z4672,Z659,Z659⟩,⟨(R u96 Z1648 96),Z5673,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6785,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3496,(R Z7757 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z4887 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z6014,Z1937,Z1937⟩,⟨(R u117 Z2846 117),(R Z7072 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z248,Z4134,Z248,Z248⟩,⟨Z1178,(R Z5202 u114 114),Z1178,Z1178⟩,⟨(R u120 Z2072 120),(R Z6310 u30 30),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3037 121),(R Z7433 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z493,Z4480,Z493,Z493⟩,⟨Z1394,(R Z5397 u114 114),Z1394,Z1394⟩,⟨Z2362,Z6614,Z2362,Z2362⟩,⟨Z3337,(R Z7633 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4727,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1724,(R Z5719 u114 114),Z1724,Z1724⟩,⟨Z2649,(R Z6828 u64 64),Z2649,Z2649⟩,⟨Z3568,(R (R Z7791 u95 95) u111 111),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R u117 Z1058 117),Z5072,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,(R Z6090 u111 111),Z1966,Z1966⟩,⟨(R u120 Z2903 120),(R (R Z7136 u30 30) u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z307 u15 15),Z4206,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5255,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6378,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z3096,Z7462,Z3096,Z3096⟩⟩,⟨⟨(R u4 Z557 4),Z4535,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1432 96),Z5529,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2418,(R Z6678 u111 111),Z2418,Z2418⟩,⟨Z3386,(R Z7681 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z811,(R Z4777 u78 78),Z811,Z811⟩,⟨Z1803,Z5750,Z1803,Z1803⟩,⟨(R u120 Z2698 120),(R Z6862 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3613,(R Z7837 u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3885,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1108,(R Z5132 u114 114),Z1108,Z1108⟩,⟨Z1998,(R Z6158 u111 111),Z1998,Z1998⟩,⟨(R u57 Z2929 57),(R Z7237 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4278,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5293,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2225,Z6462,Z2225,Z2225⟩,⟨(R (R Z3182 u30 30) u64 64),Z7499,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z599,Z4614,Z599,Z599⟩,⟨(R (R Z1499 u95 95) u125 125),Z5569,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2480 u64 64),Z6742,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3443,(R Z7726 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z895,(R Z4814 u78 78),Z895,Z895⟩,⟨(R u4 Z1836 4),Z5816,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),(R Z6958 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3761,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R Z4856 u78 78),Z970,Z970⟩,⟨(R u117 Z1903 117),Z5966,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z7021 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4024 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R Z5178 u114 114),Z1146,Z1146⟩,⟨(R Z2053 u56 56),(R Z6253 u30 30),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7391 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4394,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,Z5361,Z1338,Z1338⟩,⟨(R u106 Z2280 106),(R Z6546 u30 30),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u96 Z3300 96),Z7576,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z667,(R Z4683 u114 114),Z667,Z667⟩,⟨(R u96 Z1652 96),(R Z5687 u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2576,(R Z6790 u111 111),Z2576,Z2576⟩,⟨Z3505,(R (R Z7762 u30 30) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z4895 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1946,Z6030,Z1946,Z1946⟩,⟨(R u120 Z2891 120),(R Z7079 u111 111),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z253,Z4162,Z253,Z253⟩,⟨Z1182,Z5207,Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6326,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7443 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4494,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5402,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R (R Z2370 u42 42) u45 45),Z6630,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3353,(R (R Z7649 u30 30) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z771,(R Z4759 u78 78),Z771,Z771⟩,⟨(R u106 Z1749 106),Z5724,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2661,(R (R Z6839 u30 30) u95 95),Z2661,Z2661⟩,⟨Z3583,Z7806,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5082 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z6106,Z1973,Z1973⟩,⟨(R u120 Z2907 120),Z7159,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u79 Z322 79),Z4226,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u120 Z1224 120),Z5261,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2190,(R Z6398 u64 64),Z2190,Z2190⟩,⟨Z3100,Z7474,Z3100,Z3100⟩⟩,⟨⟨(R u4 Z564 4),Z4546,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,Z5535,Z1447,Z1447⟩,⟨Z2456,Z6694,Z2456,Z2456⟩,⟨Z3413,(R Z7687 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z845 65),(R Z4782 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5797,Z1814,Z1814⟩,⟨(R Z2716 u114 114),(R Z6877 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3637,(R Z7845 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3954,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,Z5139,Z1115,Z1115⟩,⟨Z2009,Z6174,Z2009,Z2009⟩,⟨(R u121 Z2936 121),(R (R Z7254 u30 30) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4291 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2238 u105 105) u111 111),Z6478,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨(R Z3206 u125 125),Z7510,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R (R Z622 u15 15) u45 45),Z4620,(R (R Z622 u15 15) u45 45),(R (R Z622 u15 15) u45 45)⟩,⟨(R u96 Z1537 96),(R Z5576 u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2494,Z6759,Z2494,Z2494⟩,⟨Z3455,(R (R Z7733 u30 30) u95 95),Z3455,Z3455⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4820 u78 78) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1851 68),(R Z5842 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),(R Z6981 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R (R Z4870 u78 78) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5982,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2821 53),(R Z7033 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4040 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,Z5186,Z1158,Z1158⟩,⟨Z2058,Z6274,Z2058,Z2058⟩,⟨(R u57 Z3002 57),(R Z7413 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z461,Z4404,Z461,Z461⟩,⟨(R u91 Z1381 91),Z5370,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2293,(R (R Z6558 u30 30) u111 111),Z2293,Z2293⟩,⟨(R u96 Z3306 96),(R (R Z7588 u30 30) u95 95),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4691 u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u96 (R Z1656 u95 95) 96),(R Z5696 u114 114),(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨Z2613,Z6801,Z2613,Z2613⟩,⟨Z3540,(R (R Z7766 u30 30) u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4902 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨(R u120 Z2895 120),(R Z7117 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z276 u78 78),Z4178,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5229 u114 114),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u106 Z2176 106),Z6342,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3074 u64 64),(R Z7449 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4510,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5415,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6646,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3372,Z7662,Z3372,Z3372⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4765 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1787,Z5736,Z1787,Z1787⟩,⟨Z2669,(R Z6844 u30 30),Z2669,Z2669⟩,⟨Z3591,(R Z7822 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,Z5106,Z1076,Z1076⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,⟨(R u120 Z2911 120),(R (R Z7171 u64 64) u111 111),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4242,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5267,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨Z3104,Z7479,Z3104,Z3104⟩⟩,⟨⟨(R u68 Z581 68),Z4594,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1470 u30 30),Z5552,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,(R Z6710 u64 64),Z2463,Z2463⟩,⟨Z3420,(R (R Z7696 u30 30) u64 64),Z3420,Z3420⟩⟩,⟨⟨Z864,(R Z4788 u78 78),Z864,Z864⟩,⟨Z1818,(R Z5804 u114 114),Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z6883 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3645,(R (R Z7852 u64 64) u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3985 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,Z5147,Z1119,Z1119⟩,⟨(R Z2024 u111 111),Z6202,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2946,(R Z7282 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z373 68),Z4303,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1311 u30 30),Z5312,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2248,(R Z6491 u64 64),Z2248,Z2248⟩,⟨(R Z3233 u64 64),(R Z7521 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4655,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1568,Z5584,Z1568,Z1568⟩,⟨Z2498,(R Z6769 u30 30),Z2498,Z2498⟩,⟨Z3470,(R (R Z7745 u30 30) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R Z938 u27 27),(R Z4825 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1859 68),Z5850,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R (R Z6992 u30 30) u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z4875 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7062,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4046 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1167,Z5194,Z1167,Z1167⟩,⟨Z2065,Z6294,Z2065,Z2065⟩,⟨(R u121 Z3026 121),Z7428,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4418,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5385,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6594 u95 95),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R u120 (R u96 Z3310 96) 120),(R (R Z7602 u95 95) u111 111),(R u120 (R u96 Z3310 96) 120),(R u120 (R u96 Z3310 96) 120)⟩⟩,⟨⟨(R u79 Z742 79),Z4706,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1689 65),Z5705,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2637,(R Z6819 u30 30),Z2637,Z2637⟩,⟨Z3550,(R (R Z7786 u64 64) u95 95),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),Z5066,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1962,Z6074,Z1962,Z1962⟩,⟨(R u120 Z2899 120),(R Z7132 u30 30),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z302 u15 15),Z4192,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u120 Z1212 120),Z5234,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2181 106),Z6358,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3088,(R Z7456 u95 95),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z548 4),Z4520,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5523,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2391 106),(R Z6662 u111 111),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3380,(R Z7675 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4770 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1796,(R Z5742 u114 114),Z1796,Z1796⟩,⟨Z2681,(R Z6852 u95 95),Z2681,Z2681⟩,⟨Z3596,Z7833,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3881,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1101 u30 30),Z5112,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1985,Z6142,Z1985,Z1985⟩,⟨(R u57 Z2920 57),Z7209,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4266,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5282,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2212,Z6442,Z2212,Z2212⟩,⟨Z3158,(R Z7485 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z589 68),Z4602,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,Z5557,Z1479,Z1479⟩,⟨Z2472,Z6734,Z2472,Z2472⟩,⟨Z3427,Z7718,Z3427,Z3427⟩⟩,⟨⟨Z882,(R Z4794 u78 78),Z882,Z882⟩,⟨(R u4 Z1828 4),Z5809,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),(R Z6916 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3994 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1126,Z5162,Z1126,Z1126⟩,⟨(R Z2028 u111 111),Z6218,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2951 57),Z7301,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z384,Z4310,Z384,Z384⟩,⟨Z1320,(R Z5334 u114 114),Z1320,Z1320⟩,⟨(R u106 Z2269 106),Z6510,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7530 u30 30) u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z653,Z4664,Z653,Z653⟩,⟨(R u96 Z1644 96),Z5656,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2504 u111 111),Z6779,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3489,(R (R Z7753 u30 30) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z945 91),(R Z4844 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1864 68),(R Z5861 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29381 ok29381)
