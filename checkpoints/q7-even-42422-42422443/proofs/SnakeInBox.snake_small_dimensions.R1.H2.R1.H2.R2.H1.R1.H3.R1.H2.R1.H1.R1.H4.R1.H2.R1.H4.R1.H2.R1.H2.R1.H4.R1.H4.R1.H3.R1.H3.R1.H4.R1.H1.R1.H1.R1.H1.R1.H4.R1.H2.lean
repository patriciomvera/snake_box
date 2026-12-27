import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36846 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211559) (lf 7969876249829001691198) (lf 90119)) (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 1022438071088152588) (lf 56630687899719) (lf 56630687899719)) (node (lf 122610245099727) (lf 6493992582353198022670) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 10403029131) (lf 3408215) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 9298086853637220974644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 1130507970409906202) (lf 121510062301381) (lf 121510062301381)) (node (lf 893027) (lf 8117360107336654782484) (lf 893027) (lf 893027))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 12685058213) (lf 136351925076026) (lf 12685058213) (lf 12685058213)) (node (lf 6107603027) (lf 1022439173821022268) (lf 6107603027) (lf 6107603027)) (node (lf 7583965233) (lf 8191327228716233981974) (lf 7583965233) (lf 7583965233))) (node (node (lf 12684845197) (lf 15436128358) (lf 12684845197) (lf 12684845197)) (node (lf 139100906021037) (lf 126458199326806) (lf 139100906021037) (lf 139100906021037)) (node (lf 12691760790363645214744) (lf 7231862344203410636812) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 7674593222366639472676) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3424565) (lf 8560289157077627813956) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 918836583665713198) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 936826794463068174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859747) (lf 8117360104038119899150) (lf 1859747) (lf 1859747))) (node (node (lf 112709673787531) (lf 3277149) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189316623) (lf 8486529193584326639668) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 1022431475360464928) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958115) (lf 6936669408524805292054) (lf 1958115) (lf 1958115))) (node (node (lf 117110136316053) (lf 119855827861550) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 117661435084876) (lf 105015642841255) (lf 105015642841255)) (node (lf 51133264076821) (lf 1022439174357893188) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 7010609509406131847194) (lf 1859763) (lf 1859763))) (node (node (lf 990895282853200012) (lf 126452763590758) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216705583) (lf 9372081016405773746266) (lf 69823216705583) (lf 69823216705583)) (node (lf 51133398278219) (lf 8191210129628363997196) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227907) (lf 8191291207615796346916) (lf 3227907) (lf 3227907)))) (node (node (node (lf 319495) (lf 3309885) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 117655261069358) (lf 11342766245) (lf 11342766245)) (node (lf 5302214667) (lf 846758100450377748) (lf 5302214667) (lf 5302214667)) (node (lf 65427989127207) (lf 7305793436785970806798) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1187857) (lf 3228009) (lf 1187857) (lf 1187857)) (node (lf 97318323159184) (lf 113261912113206) (lf 97318323159184) (lf 97318323159184)) (node (lf 131406606508239) (lf 1022413883576811558) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693645) (lf 8560009908611962896406) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 1135007170716205110) (lf 1253401) (lf 1253401)) (node (lf 1116992775226982552) (lf 9372081008709192351820) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 990910679573217428) (lf 1044959922616074328) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147447) (lf 7010510433512864399392) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228079631) (lf 7600869300864496861228) (lf 4228079631) (lf 4228079631)) (node (lf 1548465) (lf 9150621013826612281444) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 6124994650483552600078) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 8191201142220318539824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3440973) (lf 1187975) (lf 1187975)) (node (lf 3154468875) (lf 1144052852273938478) (lf 3154468875) (lf 3154468875)) (node (lf 51132458688525) (lf 1022420479572934678) (lf 51132458688525) (lf 51132458688525)) (node (lf 57731273498665) (lf 7674521155976508391444) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 9298077849736501100602) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 1022439173015715888) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 8117414151631694954518) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269787) (lf 13825515598) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 8412679184486756958292) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311441748167) (lf 7231790286609372577804) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 7969849211738563002400) (lf 2072827) (lf 2072827))) (node (node (lf 87650737709102135901454371) (lf 918828889500385324) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55531042086981) (lf 138001326563388) (lf 55531042086981) (lf 55531042086981)) (node (lf 139103053717709) (lf 7305604285601620901902) (lf 139103053717709) (lf 139103053717709)) (node (lf 3408159) (lf 8191210156016643063868) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 8117504245614475083838) (lf 286739)) (node (lf 125906229502117) (lf 9371981911925203976236) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1022398488803180558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144036915530088654) (lf 8191093037137563779086) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 11476787339) (lf 3178841) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 954862084565925940) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 1130525562596212762) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007727) (lf 7969840197942238478356) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9371972912422530613306) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 1022424880303865918) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 6936696432321592819738) (lf 958547) (lf 958547))) (node (node (lf 12684894357) (lf 16643981317) (lf 12684894357) (lf 12684894357)) (node (lf 1548461) (lf 139652339056726) (lf 1548461) (lf 1548461)) (node (lf 12691900403601361141784) (lf 6936768482219049484300) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 140204511707358) (lf 7674638258362913259556) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 8191345275000580702288) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 1144016568389681198) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7047028807) (lf 1022435872199081998) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280644) (lf 7305757407988951777294) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11611021453) (lf 3375461) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 1135006070466281524) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784527) (lf 1130525562998865952) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859787) (lf 7969687076654419230742) (lf 1859787) (lf 1859787))) (node (node (lf 5838675991) (lf 126452897726510) (lf 5838675991) (lf 5838675991)) (node (lf 1499317) (lf 125358016593996) (lf 1499317) (lf 1499317)) (node (lf 102762974726246480931749908) (lf 1022435875957178438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131109) (lf 8191210137324945391642) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214813711) (lf 138547391594608) (lf 2214813711) (lf 2214813711)) (node (lf 8523341879) (lf 138553766936676) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608357357961290) (lf 8191291194421656813580) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 8560081975002093977638) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 15301640238) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 1022431474555158548) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563297027211302) (lf 8560172033800502018062) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3391851) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 113813078204559) (lf 1022425978204897318) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 6936723451720333836310) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797333) (lf 102262098051079) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 119860592590926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761367) (lf 1044959923018727518) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 7305703374689027883040) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375530511) (lf 7527091331768779194412) (lf 6375530511) (lf 6375530511)) (node (lf 104466222547104) (lf 1144039658134306916) (lf 104466222547104) (lf 104466222547104)) (node (lf 9224371956382669815962) (lf 7231799294908138962958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 8560145030894435418160) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3440975) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 8412535051706494795828) (lf 12550758563) (lf 12550758563)) (node (lf 51132458639373) (lf 1022425977131155478) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807456308923179341512744) (lf 6493974571253223391252) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027202705) (lf 3449251) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 927843785336537146) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396576851988690042896) (lf 1022421581634715708) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735119) (lf 7674701301061115166742) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111123) (lf 14227767303) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 981901274516242516) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311441649815) (lf 7010438364923710062604) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566557) (lf 7305793446681575456800) (lf 8389566557) (lf 8389566557))) (node (node (lf 11476983971) (lf 8412643133699505373228) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943859833552900) (lf 1022401787203895308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135028616763703500) (lf 8191048001141289992206) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3211553) (lf 8191237177614407335996) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 8191327250706466537534) (lf 1204357)) (node (lf 8412526040113556504708) (lf 927840484519739438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 1022407284896333838) (lf 118211393151171) (lf 118211393151171)) (node (lf 139652943757518) (lf 7010510423617259749390) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 119858847760436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 1022413883174158368) (lf 130305886822541) (lf 130305886822541)) (node (lf 811051) (lf 8117423157731438084116) (lf 811051) (lf 811051))) (node (node (lf 10182981044251920580612) (lf 11543814188) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544503578646) (lf 9372062984415078187066) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134467) (lf 972881979761164350) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 7969714100451206758426) (lf 974899) (lf 974899))) (node (node (lf 14832607393) (lf 16912523388) (lf 14832607393) (lf 14832607393)) (node (lf 139100905971885) (lf 125358956118106) (lf 139100905971885) (lf 139100905971885)) (node (lf 136903762026649) (lf 8191147079233580695564) (lf 136903762026649) (lf 136903762026649)) (node (lf 8523849849) (lf 7674692301558441803812) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 565253) (lf 3359035) (lf 565253) (lf 565253)) (node (lf 1035927981061849222) (lf 1026933971449659438) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973352521) (lf 1044959917650018318) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132901) (lf 8191201123528620867598) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1171471) (lf 3506533) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 7527109351664846848054) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929465358) (lf 846766896543399972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1663147) (lf 6493974572352735019030) (lf 1663147) (lf 1663147))) (node (node (lf 84023517546404981246148614) (lf 927840488345157684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2039991) (lf 138552156323916) (lf 2039991) (lf 2039991)) (node (lf 121510330785989) (lf 1022435876628267088) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 8191345245313766752282) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228128791) (lf 1144050653854679160) (lf 4228128791) (lf 4228128791)) (node (lf 17114325175) (lf 138553901154406) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825607806998102042) (lf 5534689832924518449166) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 7674701309857208188966) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598021) (lf 3342661) (lf 598021) (lf 598021)) (node (lf 15637815465) (lf 16912449582) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 1044959918052671508) (lf 13893197963) (lf 13893197963)) (node (lf 1071984270166999238) (lf 8560226076996030562318) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 3288604689) (lf 3539307) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 136351656640566) (lf 12550840499) (lf 12550840499)) (node (lf 131405532684431) (lf 846773493613166640) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484301) (lf 8117360108436166410262) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780631) (lf 1135009369739460666) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 136353267253326) (lf 105016045559987) (lf 105016045559987)) (node (lf 65426915254343) (lf 6936615359831718608908) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121032793) (lf 7010609512704666730528) (lf 8121032793) (lf 8121032793))) (node (node (lf 10551960982613844475918) (lf 7527109346167288709164) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 13356277955) (lf 1117019159479058534) (lf 13356277955) (lf 13356277955)) (node (lf 68725718605901) (lf 8117243010447808053262) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178773) (lf 8117504237917893689392) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384601) (lf 3211601) (lf 1384601) (lf 1384601)) (node (lf 24741897609229) (lf 7822257255745224917044) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 1022438071759241238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608659625) (lf 7969714097152671875092) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 11363716799950764785684) (lf 963872582355566650) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912858316945) (lf 1022425979681292348) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 8560145016600784257046) (lf 16040911055) (lf 16040911055))) (node (node (lf 981886983751221386) (lf 14362386518) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107381) (lf 136353669906516) (lf 12685107381) (lf 12685107381)) (node (lf 999917878962176198) (lf 6936696424625011425292) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8389369917) (lf 8560172043696106668064) (lf 8389369917) (lf 8389369917))) (node (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1022413881831981068) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087639) (lf 7010483402019495477262) (lf 6376087639) (lf 6376087639)) (node (lf 3326241) (lf 8560181066288524214332) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 8191246189211708604484) (lf 1335431)) (node (lf 56628003266595) (lf 837769590141796398) (lf 56628003266595) (lf 56628003266595)) (node (lf 963883583311200390) (lf 846754801915494414) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 811043) (lf 7231916388498450808846) (lf 811043) (lf 811043))) (node (node (lf 9887797105876965343236) (lf 3440987) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 12080513076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1022421579755667488) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941731) (lf 8191345242015231868948) (lf 1941731) (lf 1941731))) (node (node (lf 14295408787) (lf 112159246352430) (lf 14295408787) (lf 14295408787)) (node (lf 12282388631) (lf 7896161338824648720460) (lf 12282388631) (lf 12282388631)) (node (lf 8043744303020015894674) (lf 1022425980218163268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 7010555466210603302938) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832607373) (lf 17046683655) (lf 14832607373) (lf 14832607373)) (node (lf 34638576148527) (lf 138553095848026) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354006220952) (lf 8191201122429109239820) (lf 136354006220952) (lf 136354006220952)) (node (lf 211114689265784) (lf 8117423166527531106340) (lf 211114689265784) (lf 211114689265784)))) (node (node (node (lf 1613957) (lf 3506491) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 1144027563506122798) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 1022405086275698708) (lf 5302231115) (lf 5302231115)) (node (lf 1062977070778040484) (lf 7969849201842958352398) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 79174434898054) (lf 3424615) (lf 79174434898054) (lf 79174434898054)) (node (lf 11216124826914795094032) (lf 112162400469046) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858300559) (lf 1022431475628900388) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 7674566193072293806102) (lf 8389533805) (lf 8389533805))) (node (node (lf 963853893275631750) (lf 12214255623) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1482905) (lf 9150611993433217990732) (lf 1482905) (lf 1482905)) (node (lf 121510599237781) (lf 1022438076188426328) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852433461) (lf 7010501426313609642016) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375858209) (lf 11543101484) (lf 6375858209) (lf 6375858209)) (node (lf 12819341489) (lf 17046683760) (lf 12819341489) (lf 12819341489)) (node (lf 121510733373595) (lf 7674512145478718750734) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 8117504232420335550502) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335897) (lf 3260743) (lf 335897) (lf 335897)) (node (lf 3020251171) (lf 1144040757645852718) (lf 3020251171) (lf 3020251171)) (node (lf 1679437) (lf 1022407285433204758) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 5903633724897170210836) (lf 1908841) (lf 1908841))) (node (node (lf 10805715087) (lf 3359091) (lf 10805715087) (lf 10805715087)) (node (lf 12282388643) (lf 1144014369366868022) (lf 12282388643) (lf 12282388643)) (node (lf 8781587041621250719886) (lf 1022425978875985968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 7231970436092025864214) (lf 1957999) (lf 1957999))) (node (node (lf 14563877013) (lf 1144026463994478597) (lf 14563877013) (lf 14563877013)) (node (lf 105015911211163) (lf 9298194954321929224270) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038939215151174) (lf 8559928838321111941132) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 8191201133424225517600) (lf 1024123) (lf 1024123))) (node (node (lf 1319065) (lf 9371783753541599313964) (lf 1319065) (lf 1319065)) (node (lf 14161600707) (lf 9372063008604333998182) (lf 14161600707) (lf 14161600707)) (node (lf 14832853205) (lf 6493947546356924235790) (lf 14832853205) (lf 14832853205)) (node (lf 3293461) (lf 8560289146082511536176) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1812045835) (lf 3375445) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 9371783757939645825076) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301387) (lf 1022407285701640218) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108541542568) (lf 7010510426915794632724) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (node (lf 12148170917) (lf 9371927876426256826426) (lf 12148170917) (lf 12148170917)) (node (lf 14027440272) (lf 1022435875286089788) (lf 14027440272) (lf 14027440272)) (node (lf 7584194609) (lf 8191237156723686408214) (lf 7584194609) (lf 7584194609))) (node (node (lf 14832378011) (lf 1117012563415990362) (lf 14832378011) (lf 14832378011)) (node (lf 103916399665325) (lf 1144030862041284692) (lf 103916399665325) (lf 103916399665325)) (node (lf 999917328870719638) (lf 8191075021639542636556) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105000063164) (lf 8117540257918819696672) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 88253503491431971867082756) (lf 119858310889516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276495052932) (lf 1022424876948422668) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69825364418639) (lf 7969714093854136991758) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 8191327249606954909756) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3227943) (lf 8117450202418946539582) (lf 155655)) (node (lf 125906229436579) (lf 138550008840236) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151012419) (lf 1022439170599796748) (lf 56630151012419) (lf 56630151012419)) (node (lf 140202699612375) (lf 6936714440123032567822) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 8043735278220454035508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 1022424877887946778) (lf 130306155323589) (lf 130306155323589)) (node (lf 893003) (lf 8560081965106489327636) (lf 893003) (lf 893003))) (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (node (lf 12148056213) (lf 138550948364346) (lf 12148056213) (lf 12148056213)) (node (lf 6107619411) (lf 1130525564877914172) (lf 6107619411) (lf 6107619411)) (node (lf 111225344864161882050265136) (lf 8191345243114743496726) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14832328845) (lf 15436144742) (lf 14832328845) (lf 14832328845)) (node (lf 16980091067) (lf 14362214486) (lf 16980091067) (lf 16980091067)) (node (lf 12691900403601495457816) (lf 7674584201973245181964) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 8523604031) (lf 6936768495413189017636) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1335443) (lf 3473717) (lf 8560226107782356140102) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 12482723886) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 1022431474152505358) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 8191147080333092323342) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3342685) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994319) (lf 9371972909123995729972) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028331806791) (lf 1022435873407041568) (lf 61028331806791) (lf 61028331806791)) (node (lf 2056431) (lf 7010456384819777716246) (lf 2056431) (lf 2056431))) (node (node (lf 14295670933) (lf 1089582) (lf 14295670933) (lf 14295670933)) (node (lf 105015642841239) (lf 963882477960216652) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972254741) (lf 1044959921273897028) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 8191201130125690634266) (lf 1728691) (lf 1728691))) (node (node (lf 990895282450497676) (lf 1117019160485757030) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8523341883) (lf 126459138850916) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 8560145011103226118156) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 8560226089090658467876) (lf 3260675) (lf 3260675)))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 1144031961552699438) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 1022421578950361108) (lf 6107521035) (lf 6107521035)) (node (lf 57731273252903) (lf 7674728318260832927758) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140973581) (lf 3309929) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 122609573945487) (lf 846767996055027750) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693613) (lf 6936714444521079078934) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 12483338298) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 116562057658446) (lf 1531963) (lf 1531963)) (node (lf 972894631594852500) (lf 1022439175968505948) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800679) (lf 6936768493214165762080) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375563279) (lf 98967589650476) (lf 6375563279) (lf 6375563279)) (node (lf 1548449) (lf 9298194966416557129828) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675162) (lf 6493929531958414721038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 8560136023695180660784) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253511) (lf 3457357) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 7527091336166825705524) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 1130506870629826582) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642343) (lf 7969669061156398088212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 3539315) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 9371864826031473524794) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 1130525564072607792) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 8191201127926667378710) (lf 8523735143) (lf 8523735143))) (node (node (lf 6107389979) (lf 13825064967) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 963886876006727764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441748119) (lf 7674512144379207122956) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 8117423164328507850784) (lf 2089211) (lf 2089211))) (node (node (lf 11208532131) (lf 9371864818334892130348) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 1022395190134030348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 7674539167076483022862) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 8560145037491505184828) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548899) (lf 3440941) (lf 8191291221909447508030) (lf 548899)) (node (lf 6641602578041397330052) (lf 1144008871808729132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 1022399588314824718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 122610177982670) (lf 8560027918612425900046) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 13624270987) (lf 3211609) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 9298113875234985246772) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1044959918455324698) (lf 130306155323533) (lf 130306155323533)) (node (lf 909387) (lf 8117414150532183326740) (lf 909387) (lf 909387))) (node (node (lf 46732801122323) (lf 3539327) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 1035930176393625658) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 1022425979815510078) (lf 14295916739) (lf 14295916739)) (node (lf 958515) (lf 7010483408616565243930) (lf 958515) (lf 958515))) (node (node (lf 14832378005) (lf 16644087928) (lf 14832378005) (lf 14832378005)) (node (lf 16980091053) (lf 8486529212276024311894) (lf 16980091053) (lf 16980091053)) (node (lf 136903762043093) (lf 7010555458514021908492) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204511707326) (lf 8191147092427720228900) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 106501) (lf 3473719) (lf 8560280156475442823248) (lf 106501)) (node (lf 1035920284480454790) (lf 13690830894) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 990869989991612430) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280612) (lf 7674692289463813898254) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758505101) (lf 3391845) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943850287122137102) (lf 1144013269855240244) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 43435743043599) (lf 1044959918857977888) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859755) (lf 8117261029244364079126) (lf 1859755) (lf 1859755))) (node (node (lf 3691175955) (lf 9060614190) (lf 3691175955) (lf 3691175955)) (node (lf 16711606453) (lf 126457528238156) (lf 16711606453) (lf 16711606453)) (node (lf 121510599237843) (lf 1022439174492110918) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121131093) (lf 8560145018799807512602) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228128795) (lf 138546787516423) (lf 4228128795) (lf 4228128795)) (node (lf 8523341871) (lf 139653278580836) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961242) (lf 8560226075896518934540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 7010609516003201613862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 1384613) (lf 15435874350) (lf 1384613) (lf 1384613)) (node (lf 13758980235) (lf 1022435872601735188) (lf 13758980235) (lf 13758980235)) (node (lf 131407277777095) (lf 8560181040999756775438) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731789) (lf 3441003) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 125356540198966) (lf 3691405347) (lf 3691405347)) (node (lf 122609439694991) (lf 1022431475763118118) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484325) (lf 6936768487716607623190) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893717) (lf 102263641997370) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 125358150811726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106587207) (lf 5903597691702104670220) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 7674638256163890004000) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858199) (lf 7822239236948668891180) (lf 6375858199) (lf 6375858199)) (node (lf 1597507) (lf 9298276031209849946212) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 7305586271203111387150) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 7674728336952530599984) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384581) (lf 3457359) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 819754095744565300) (lf 12550758539) (lf 12550758539)) (node (lf 59928551661581) (lf 1022431474689376278) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751456828358694338600) (lf 7010483405318030360596) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661720085) (lf 116560715481146) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901283135817486237712) (lf 882808887701962812) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735087) (lf 7969849206241004863510) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550627467) (lf 14228185172) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 125358553464916) (lf 68723570860077) (lf 68723570860077)) (node (lf 122609976631495) (lf 7674521151578461880332) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566525) (lf 7674728328156437577760) (lf 8389566525) (lf 8389566525))) (node (node (lf 12013854883) (lf 8486430109994477797420) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 1022405085738827788) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1826911) (lf 8559982882616152113166) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 8560172059089269456956) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 8191345265104976052286) (lf 1597573)) (node (lf 8412526040113757855876) (lf 954862082686615598) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 1022408384407977998) (lf 127007486173379) (lf 127007486173379)) (node (lf 827491) (lf 7674593210272011567118) (lf 827491) (lf 827491))) (node (node (lf 1155085) (lf 3342681) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 981883682330198068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 1130500274231050272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 614443) (lf 8191210134026410508308) (lf 614443) (lf 614443))) (node (node (lf 10182981059645083369476) (lf 1035922481355735084) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730988573316399126) (lf 9372080998813587701818) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 1022435875420307518) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 8117288053041151606810) (lf 811091) (lf 811091))) (node (node (lf 12684796045) (lf 16912539772) (lf 12684796045) (lf 12684796045)) (node (lf 16980091061) (lf 126458467762266) (lf 16980091061) (lf 16980091061)) (node (lf 136354006221012) (lf 8560081960708442816524) (lf 136354006221012) (lf 136354006221012)) (node (lf 8523849841) (lf 8117414159328276348964) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1155205) (lf 3391803) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 1035941170838618158) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 675621314609987604) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 8560136005003482988558) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3154255887) (lf 3539301) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688749) (lf 102266795671606) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929432590) (lf 1022420480512458788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023323630321834) (lf 6936696430122569564182) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118209782161559) (lf 954862086109429812) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711606441) (lf 139651667968076) (lf 16711606441) (lf 16711606441)) (node (lf 121510330785941) (lf 1022438075651555408) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566517) (lf 8560289133987883630618) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375612439) (lf 1144052852273938439) (lf 6375612439) (lf 6375612439)) (node (lf 140200551866551) (lf 139653412798566) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610379350227) (lf 5903624714399380570126) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211529) (lf 8117423167627042734118) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3162439) (lf 204817) (lf 204817)) (node (lf 1908905) (lf 17046683694) (lf 1908905) (lf 1908905)) (node (lf 14698504387) (lf 1130531059751780372) (lf 14698504387) (lf 14698504387)) (node (lf 1071984270166999206) (lf 8191345238716696985614) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5436088337) (lf 3285391) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 138550679928886) (lf 12148170915) (lf 12148170915)) (node (lf 131406606491791) (lf 1022420481317765168) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484269) (lf 8191147084731138834454) (lf 16980484269) (lf 16980484269))) (node (node (lf 1253527) (lf 13691297868) (lf 1253527) (lf 1253527)) (node (lf 103916399648923) (lf 138552290541646) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106488855) (lf 7010402336126691033100) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 7674692299359418548256) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613441822734) (lf 7822257251347178405932) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 13624713411) (lf 1135033558256975974) (lf 13624713411) (lf 13624713411)) (node (lf 68725718556749) (lf 8191029986742780477454) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195157) (lf 8191291214212866113584) (lf 3195157) (lf 3195157)))) (node (node (node (lf 756688309946728580) (lf 3244369) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 33538124898317) (lf 102266661453876) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939107644646129676) (lf 1044959918186889238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835915945) (lf 8117288049742616723476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 119859250413626) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14027440332) (lf 936852083230507068) (lf 14027440332) (lf 14027440332)) (node (lf 17114718415) (lf 7674728322658879438870) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805797013) (lf 14362402902) (lf 10805797013) (lf 10805797013)) (node (lf 12685107373) (lf 138552693194836) (lf 12685107373) (lf 12685107373)) (node (lf 999917878962176150) (lf 7010483400919983849484) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 114852565098911132447113276) (lf 8560181050895361425440) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528357437477) (lf 8486457131592242069548) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377247941) (lf 846753702403866636) (lf 125908377247941) (lf 125908377247941)) (node (lf 69825364451407) (lf 7231844330904412749838) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359011) (lf 8191291220809935880252) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 8191291225207982391364) (lf 1597575)) (node (lf 56628540203047) (lf 918834384642424878) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 1022420479036063758) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876195) (lf 7305703364793423233038) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 136351522422836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 1130507970812559392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056429) (lf 8560289130689348747284) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283283) (lf 113258757996590) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292327) (lf 116561923440716) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 1022431477776384068) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 7674638252865355120666) (lf 2056419) (lf 2056419))) (node (node (lf 846764701211852940) (lf 17046757502) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228341815) (lf 139652607492186) (lf 4228341815) (lf 4228341815)) (node (lf 136354006204568) (lf 7231979437793722482700) (lf 136354006204568) (lf 136354006204568)) (node (lf 211114689233008) (lf 8191210142822503530532) (lf 211114689233008) (lf 211114689233008)))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 14227767342) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 1022407285298987028) (lf 6107537483) (lf 6107537483)) (node (lf 1044961022799544484) (lf 8117423154432903200782) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 927820697673220230) (lf 3457383) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11216124826914660876304) (lf 8412634131997808754742) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609573945543) (lf 1022435873675477028) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194637) (lf 7969714098252183502870) (lf 7584194637) (lf 7584194637))) (node (node (lf 7896026202252887867526) (lf 12214919222) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2039989) (lf 1035940071998275660) (lf 2039989) (lf 2039989)) (node (lf 119311307415701) (lf 999917871176597592) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 7674584212968361459744) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127759) (lf 94565516558380) (lf 1812127759) (lf 1812127759)) (node (lf 12819341473) (lf 138555109113976) (lf 12819341473) (lf 12819341473)) (node (lf 122610245066955) (lf 8559955861018387841038) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 7010609521500759752752) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598041) (lf 3293511) (lf 598041) (lf 598041)) (node (lf 3959791659) (lf 136347495825454) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921869) (lf 1022408384944848918) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 6493929535256949604372) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456911) (lf 3391859) (lf 11879456911) (lf 11879456911)) (node (lf 12282388627) (lf 9372080996614564446262) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297806) (lf 1022431476434206768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211047) (lf 7305757412386998288406) (lf 7584211047) (lf 7584211047))) (node (node (lf 1319065) (lf 1144026463994478599) (lf 1319065) (lf 1319065)) (node (lf 9224227824150620029098) (lf 1135020364117442638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103367511432038939215151126) (lf 5903624713299868942348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 8560136014899087638560) (lf 1040507) (lf 1040507))) (node (node (lf 1319057) (lf 7822338316140471222316) (lf 1319057) (lf 1319057)) (node (lf 8338874188302428700867) (lf 9372081023002843512934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139103053766861) (lf 6936669404126758780942) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326229) (lf 7674701321951836094524) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885787659) (lf 3424597) (lf 2885787659) (lf 2885787659)) (node (lf 59927477755949) (lf 112162266251316) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912724082829) (lf 1022413882771505178) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425576) (lf 7305703368091958116372) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (node (lf 12148170901) (lf 125356808634426) (lf 12148170901) (lf 12148170901)) (node (lf 14027423888) (lf 990895278759051324) (lf 14027423888) (lf 14027423888)) (node (lf 7584161873) (lf 7674737329858134196246) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403094669) (lf 1135026961925505114) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 9372081013107238862932) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 8560009903114404757516) (lf 1777753) (lf 1777753)) (node (lf 139104999932092) (lf 8191345248612301635616) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 88255274378863047984037892) (lf 125355869110316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 1022425976460066828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376054863) (lf 8117288046444081840142) (lf 6376054863) (lf 6376054863)) (node (lf 3260709) (lf 8560262131081817030716) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155659) (lf 3309863) (lf 7969885257028256448574) (lf 155659)) (node (lf 99517413531813) (lf 139649520484396) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 1130525561656688652) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202699612367) (lf 7010501416418004992014) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 13624254603) (lf 3473751) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059301) (lf 116560312827956) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 1022425977399590938) (lf 114912724033677) (lf 114912724033677)) (node (lf 892971) (lf 7010609506107596963860) (lf 892971) (lf 892971))) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 139650460008506) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586579) (lf 1044938474623098940) (lf 6107586579) (lf 6107586579)) (node (lf 974965) (lf 8560289131788860375062) (lf 974965) (lf 974965))) (node (node (lf 14832607387) (lf 1089648) (lf 14832607387) (lf 14832607387)) (node (lf 1548469) (lf 136353804124246) (lf 1548469) (lf 1548469)) (node (lf 103972048106303450790821912) (lf 8191093036038052151308) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 115457101795695841518534718) (lf 7010555471708161441828) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3522869) (lf 8191345269503022563398) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1026922976333217838) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416071) (lf 936826796073680910) (lf 5436416071) (lf 5436416071)) (node (lf 59930430971941) (lf 8560081961807954444302) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13758472331) (lf 3318163) (lf 13758472331) (lf 13758472331)) (node (lf 34637770711055) (lf 1035926877858742324) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 1022438072430329888) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958091) (lf 7231817313704694988822) (lf 1958091) (lf 1958091))) (node (node (lf 7822230218758660702340) (lf 1105966) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 119860458373196) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995510293) (lf 1130531062973005892) (lf 51132995510293) (lf 51132995510293)) (node (lf 137454121795762) (lf 7674701303260138422298) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 990895282853150860) (lf 1135033558995271782) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228309039) (lf 15301738596) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905947) (lf 8191237151226128269324) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 6936768496512700645414) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1171591) (lf 3547567) (lf 1171591) (lf 1171591)) (node (lf 1384615) (lf 14630469678) (lf 1384615) (lf 1384615)) (node (lf 13893214411) (lf 1022424877485293588) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798918) (lf 7969876223440722624526) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731791) (lf 3342697) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 131405666967695) (lf 1022421580158320678) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 7010501420816051503126) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797335) (lf 12483354682) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399003) (lf 954876378217087054) (lf 34638710399003) (lf 34638710399003)) (node (lf 990909030104334484) (lf 1130525567025397852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523800663) (lf 7010555469509138186272) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375858203) (lf 810742498443296812) (lf 6375858203) (lf 6375858203)) (node (lf 12685025441) (lf 9371981942711529554020) (lf 12685025441) (lf 12685025441)) (node (lf 9224371956933029609626) (lf 6936651389728249266190) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 7674701315354766327856) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384583) (lf 3490125) (lf 1384583) (lf 1384583)) (node (lf 12550774955) (lf 7822239241346715402292) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 855766399216762902) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 8191029990041315360788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (node (lf 33538661834789) (lf 113262180548666) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843418185) (lf 1044959919931719728) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927759) (lf 8560136009401529499670) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738707987) (lf 13825531982) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548349) (lf 119860995244116) (lf 1548349) (lf 1548349)) (node (lf 122610110881991) (lf 6493929530858903093260) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056411) (lf 8191210140623480274976) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 7822347323339725979692) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 1022398488668962828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353237) (lf 7969687072256372719630) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 7969876248729490063420) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 8560226103384309628990) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 9372062976718496792620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848774) (lf 1022401787338113038) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 139652943790294) (lf 6494001589552452780046) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 11476885643) (lf 3227993) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 117659824472116) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629957) (lf 1022407286104293408) (lf 130306960629957) (lf 130306960629957)) (node (lf 909355) (lf 8191201126827155750932) (lf 909355) (lf 909355))) (node (node (lf 46732801155093) (lf 3309953) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170161703) (lf 1135009369001164858) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916691) (lf 936853182742134846) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 7231844337501482516506) (lf 974947) (lf 974947))) (node (node (lf 12684894349) (lf 16643981319) (lf 12684894349) (lf 12684894349)) (node (lf 2072765) (lf 1035945569556414550) (lf 2072765) (lf 2072765)) (node (lf 119311441764505) (lf 7674638245168773726220) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204511576254) (lf 7010609514903689986084) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 172037) (lf 3506487) (lf 8560289163674697580624) (lf 172037)) (node (lf 8486322021408760414342) (lf 112157702848558) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 1022438071222370318) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076771388835266596) (lf 7969840194643703595022) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13758734477) (lf 3424613) (lf 13758734477) (lf 13758734477)) (node (lf 91277957943849737030778894) (lf 9372062981116543303732) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232104501263) (lf 1022408385884373028) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056395) (lf 8191048005539336503318) (lf 2056395) (lf 2056395))) (node (node (lf 5838659603) (lf 136348502523950) (lf 5838659603) (lf 5838659603)) (node (lf 1499305) (lf 13691125836) (lf 1499305) (lf 1499305)) (node (lf 119311307530437) (lf 1044959921408114758) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121131061) (lf 8191291202118238208026) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375612443) (lf 138547525812336) (lf 6375612443) (lf 6375612443)) (node (lf 12819325111) (lf 15435956326) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 8191345237617185357836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 7674692302657953431590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204807) (lf 3227973) (lf 204807) (lf 204807)) (node (lf 15637749925) (lf 917550) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 1022438071625023508) (lf 13893198019) (lf 13893198019)) (node (lf 128108608413863) (lf 8117504219226196017166) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 3457387) (lf 3288473613) (lf 3288473613)) (node (lf 3691405331) (lf 126456051843126) (lf 3691405331) (lf 3691405331)) (node (lf 131406606491847) (lf 1022435873809694758) (lf 131406606491847) (lf 131406606491847)) (node (lf 15906676941) (lf 7010555464011580047382) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959257) (lf 1116994971229945914) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 126457662455886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 65427317923927) (lf 6051171644292049518604) (lf 65427317923927) (lf 65427317923927)) (node (lf 7986667575) (lf 8191147090228696973344) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858191) (lf 100067101294636) (lf 6375858191) (lf 6375858191)) (node (lf 4765294659) (lf 9372063007504822370404) (lf 4765294659) (lf 4765294659)) (node (lf 51133398294605) (lf 7674521152677973508110) (lf 51133398294605) (lf 51133398294605)) (node (lf 3244303) (lf 8560172052492199690288) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253521) (lf 3490127) (lf 1253521) (lf 1253521)) (node (lf 837764100167843978) (lf 9371765743541136310324) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114947140) (lf 972859989528608790) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487591464) (lf 7231844334202947633172) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 954865383100809274) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716465226540187664) (lf 1022424880169648188) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449731119) (lf 8117423158830949711894) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698111115) (lf 1026937272333533268) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 126458065109076) (lf 68723570810925) (lf 68723570810925)) (node (lf 122609976631447) (lf 8191029985643268849676) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389501021) (lf 7969876233336327274528) (lf 8389501021) (lf 8389501021))) (node (node (lf 12013887651) (lf 9298086849239174463532) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 1022407284762116108) (lf 117111747289283) (lf 117111747289283)) (node (lf 52232909938767) (lf 6493974567954688507918) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277089) (lf 7674737350748855124028) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 8560280146579838173246) (lf 1138823)) (node (lf 1368103) (lf 12080021550) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 1022413881966198798) (lf 127008023044291) (lf 127008023044291)) (node (lf 843875) (lf 6936768483318561112078) (lf 843875) (lf 843875))) (node (node (lf 42334217707533) (lf 3359067) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 125356405981236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 846764697520144416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 109412288176133264657432618) (lf 8191291198819703324692) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981059645284720644) (lf 1135001673023848492) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819292339) (lf 113263388508236) (lf 12819292339) (lf 12819292339)) (node (lf 14698569923) (lf 1130525565012131902) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 8191075029336124031002) (lf 811059) (lf 811059))) (node (node (lf 14832279693) (lf 17046683653) (lf 14832279693) (lf 14832279693)) (node (lf 16980091053) (lf 14630649946) (lf 16980091053) (lf 16980091053)) (node (lf 119311374647448) (lf 7010609501709550452748) (lf 119311374647448) (lf 119311374647448)) (node (lf 8523817073) (lf 8191201135623248773156) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1220741) (lf 3440955) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 113257214492718) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1022399588717477908) (lf 7047159881) (lf 7047159881)) (node (lf 130307497435301) (lf 7231979438893234110478) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5301985295) (lf 3359079) (lf 5301985295) (lf 5301985295)) (node (lf 62125695672361) (lf 8412553067204515938358) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644899552838074382) (lf 1022424878559035428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 7010483406417541988374) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145171) (lf 12080685108) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711606425) (lf 8486529206778466173004) (lf 16711606425) (lf 16711606425)) (node (lf 117112149942421) (lf 1022439175163199568) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564565) (lf 6493992592248802672672) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228128783) (lf 1144052852877934716) (lf 4228128783) (lf 4228128783)) (node (lf 139650796044470) (lf 16643981424) (lf 139650796044470) (lf 139650796044470)) (node (lf 122610379350219) (lf 6493920524759159963662) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 8191210143922015158310) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3211591) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 1144039658134208558) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1022401787874983958) (lf 14698504331) (lf 14698504331)) (node (lf 1044962122311188646) (lf 8560280120191559106574) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5436219409) (lf 3457393) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125297862) (lf 1022421580829409328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 8560081966206000955414) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877015) (lf 13691314252) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 139651802185806) (lf 105015911276715) (lf 105015911276715)) (node (lf 47834326425623) (lf 7674485122781442850828) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712016089) (lf 7969840204539308245024) (lf 16712016089) (lf 16712016089))) (node (node (lf 1318945) (lf 102266124582956) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1144040757645934694) (lf 14161584323) (lf 14161584323)) (node (lf 1567303803656110156) (lf 8559964868217642598414) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3227925) (lf 8191345257408394657840) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138699) (lf 3260753) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 8412553066105004310580) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114897932) (lf 1022405086678351898) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899561) (lf 8560009907512451268628) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 981886980865081402) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912791199888) (lf 1022431477239513148) (lf 114912791199888) (lf 114912791199888)) (node (lf 139654017630414) (lf 7969876227838769135638) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10805797005) (lf 14630821978) (lf 10805797005) (lf 10805797005)) (node (lf 1548475) (lf 139652204838996) (lf 1548475) (lf 1548475)) (node (lf 972895731106496662) (lf 7674566187574735667212) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104127525053) (lf 8191291205416773091360) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894308389) (lf 954857686519414828) (lf 55528894308389) (lf 55528894308389)) (node (lf 954875284410613892) (lf 1022420478901846028) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6376087631) (lf 7305631307199385174030) (lf 6376087631) (lf 6376087631)) (node (lf 3178789) (lf 8560226102284798001212) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 8560226106682844512324) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 12214255662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 1022424877082640398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892579) (lf 7674638246268285353998) (lf 1892579) (lf 1892579))) (node (node (lf 9887797121270329483268) (lf 3490139) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189349415) (lf 138550545711156) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 1022424878290599968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941707) (lf 5903651740395191353366) (lf 1941707) (lf 1941707))) (node (node (lf 12147957909) (lf 116557292929070) (lf 12147957909) (lf 12147957909)) (node (lf 12819292311) (lf 954875278705459276) (lf 12819292311) (lf 12819292311)) (node (lf 46734814781461) (lf 1022435875822960708) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 8191147086930162090010) (lf 2056403) (lf 2056403))) (node (node (lf 990879889287708812) (lf 1035953267547095140) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216705591) (lf 9371972930014716657754) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 7969849200743446724620) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8560145024297365651492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122887) (lf 3244349) (lf 122887) (lf 122887)) (node (lf 7046766629) (lf 116555749425198) (lf 7046766629) (lf 7046766629)) (node (lf 5302214723) (lf 1022408384810631188) (lf 5302214723) (lf 5302214723)) (node (lf 1062975421309026468) (lf 8191210130727875624974) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 113259362508934) (lf 3506535) (lf 113259362508934) (lf 113259362508934)) (node (lf 11879686313) (lf 8486421108292781178934) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967751) (lf 1022438072698765348) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 8117288050842128351254) (lf 7584194605) (lf 7584194605))) (node (node (lf 963870386017198214) (lf 1035927978913873974) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 2039977) (lf 9150621000632472748108) (lf 2039977) (lf 2039977)) (node (lf 121510330671253) (lf 1022439175700070488) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 8560027928508030550048) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228079639) (lf 1144008871808188460) (lf 4228079639) (lf 4228079639)) (node (lf 1564849) (lf 139654620758136) (lf 1564849) (lf 1564849)) (node (lf 122610245066907) (lf 5682272792713718054926) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 7305757426680649449520) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598057) (lf 3342663) (lf 598057) (lf 598057)) (node (lf 3154468899) (lf 138546787516462) (lf 3154468899) (lf 3154468899)) (node (lf 51132458688581) (lf 1022413882503069718) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500755045) (lf 6936651393026784149524) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940559) (lf 3424627) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125265038) (lf 1022435874480783408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523751535) (lf 7674692293861860409366) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563942553) (lf 954876379760590926) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 1144027563506401358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511432038389123694614) (lf 6493920523659648335884) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007707) (lf 7231979448788838760480) (lf 1007707) (lf 1007707))) (node (node (lf 1335331) (lf 112161729380396) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1135043453861691504) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 7010456380421731205134) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 7969849227131725791292) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1812062219) (lf 3473749) (lf 1812062219) (lf 1812062219)) (node (lf 33538124849165) (lf 113261777895476) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 846761398985261082) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355080093864) (lf 7674638249566820237332) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995749) (lf 126456320278586) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 1022438074309378108) (lf 1728595) (lf 1728595)) (node (lf 7584161841) (lf 8191291199919214952470) (lf 7584161841) (lf 7584161841))) (node (node (lf 12684845205) (lf 15301910628) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021045) (lf 119861129461846) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526426882133) (lf 6493992581253686394892) (lf 66526426882133) (lf 66526426882133)) (node (lf 1139548160517701820) (lf 8560289137286418513952) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88255274414891845003001860) (lf 126455380754476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964839556) (lf 1022431474018287628) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8523604055) (lf 8191075022739054264334) (lf 8523604055) (lf 8523604055)) (node (lf 3309861) (lf 8191345264005464424508) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286731) (lf 3326247) (lf 8191246185913173721150) (lf 286731)) (node (lf 125905692598437) (lf 9371972904725949218860) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 1044959917515800588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699579599) (lf 7674584203072756809742) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10403045515) (lf 3490135) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 8412670159695316156468) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 1022438072027676698) (lf 130306960662733) (lf 130306960662733)) (node (lf 909411) (lf 7231970434992514236436) (lf 909411) (lf 909411))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 1026922977138868282) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430150867) (lf 1044959920737026108) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 6493974574551758274586) (lf 958563) (lf 958563))) (node (node (lf 10805747853) (lf 1106032) (lf 10805747853) (lf 10805747853)) (node (lf 16980091061) (lf 138552827412566) (lf 16980091061) (lf 16980091061)) (node (lf 12691900403601495359512) (lf 7010510422517748121612) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140203773386943) (lf 7231916400593078714404) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597603) (lf 3408183) (lf 8560289158177139441734) (lf 1597603)) (node (lf 127005875298467) (lf 102262098051118) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286983) (lf 972855591482097678) (lf 5973286983) (lf 5973286983)) (node (lf 57731139018789) (lf 7010609502809062080526) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 9371981916323250487348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61029271347279) (lf 1022439171941974048) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958059) (lf 7674539171474529533974) (lf 1958059) (lf 1958059))) (node (node (lf 1237015) (lf 125353386082350) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 9371927886321861476428) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726248130400632900) (lf 1022431477910601798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389599349) (lf 7969849208440028119066) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214813719) (lf 138546787516421) (lf 2214813719) (lf 2214813719)) (node (lf 69823216672815) (lf 136354743648356) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909840411) (lf 8117504218126684389388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 7010555472807673069606) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3490115) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 119854284357678) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 1022425976996937748) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 8191237152325639897102) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473615) (lf 3359083) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 9298122883533751631926) (lf 3959857203) (lf 3959857203)) (node (lf 122609439695047) (lf 1022424878693253158) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389500973) (lf 7674584207470803320854) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893719) (lf 102262098051077) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 117661569302606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 990910679573102740) (lf 1044959922884509788) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8523800631) (lf 7231916398394055458848) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228046863) (lf 9371756731943835041836) (lf 4228046863) (lf 4228046863)) (node (lf 1450145) (lf 1135032458745348196) (lf 1450145) (lf 1450145)) (node (lf 9224362949183415074970) (lf 7010438366023221690382) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 8117423173124600873008) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187973) (lf 3408207) (lf 1187973) (lf 1187973)) (node (lf 11611234443) (lf 100067638165556) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 1022424877619511318) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454227529) (lf 8559964871516177481748) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14027071633) (lf 3408249) (lf 14027071633) (lf 14027071633)) (node (lf 33538661834773) (lf 8412643141396086767674) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843418129) (lf 855787289937690684) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 7305766419586253045782) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627475) (lf 1135020364855738446) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 8412697198885266473044) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610110881943) (lf 6936651388628737638412) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056379) (lf 8560145022098342395936) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 113261241024556) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 1022399588180606988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353229) (lf 8117261024846317568014) (lf 16980353229) (lf 16980353229)) (node (lf 3178785) (lf 8117450201319434911804) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 8117540274411494113342) (lf 1138821)) (node (lf 8412526037914533249156) (lf 9372080991117006307372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 1022405085873045518) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139652943790286) (lf 6936723447322287325198) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 13624369291) (lf 3277145) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884133) (lf 963869283820683316) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 1022408385615937568) (lf 121509793800333) (lf 121509793800333)) (node (lf 811083) (lf 8560136008302017871892) (lf 811083) (lf 811083))) (node (node (lf 10182836929063844724740) (lf 810742499986800684) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544503578662) (lf 1144016568390123578) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698602707) (lf 1022431477373730878) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 7674566195271317061658) (lf 974931) (lf 974931))) (node (node (lf 14832377997) (lf 16644104312) (lf 14832377997) (lf 14832377997)) (node (lf 12685058221) (lf 1144031961552912470) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043033) (lf 8117360102938608271372) (lf 136903762043033) (lf 136903762043033)) (node (lf 1148555359906676926) (lf 7231970443788607258660) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 303109) (lf 3522871) (lf 8191345279398627213400) (lf 303109)) (node (lf 1035927981128999046) (lf 13825065006) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7047028805) (lf 1022439170734014478) (lf 7047028805) (lf 7047028805)) (node (lf 130307766132933) (lf 8117414147233648443406) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7527046280383705464964) (lf 3457381) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 9372080995515052818484) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 1022413883442593828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056363) (lf 8559982887014198624278) (lf 2056363) (lf 2056363))) (node (node (lf 5838921751) (lf 138547525812270) (lf 5838921751) (lf 5838921751)) (node (lf 1499289) (lf 136353133035596) (lf 1499289) (lf 1499289)) (node (lf 119311307530389) (lf 1130531063107223622) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566565) (lf 8560226083593100328986) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214780943) (lf 1135043454599921784) (lf 2214780943) (lf 2214780943)) (node (lf 17114325179) (lf 136354877866086) (lf 17114325179) (lf 17114325179)) (node (lf 104576584816600607743361050) (lf 8560289126291302236172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 7305766428382346068006) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204805) (lf 3293509) (lf 204805) (lf 204805)) (node (lf 1450153) (lf 16643981358) (lf 1450153) (lf 1450153)) (node (lf 14698537163) (lf 1130525562193559572) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 8191291195521168441358) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 3506539) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 12214730806) (lf 12282405043) (lf 12282405043)) (node (lf 122609439662223) (lf 1044959919260631078) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676909) (lf 7674638250666331865110) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893333) (lf 1135009369605242938) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 13825343566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232775720983) (lf 6493893502061884063756) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 8560081971703559094304) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844508686) (lf 9371765739143089799212) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 97322144410151951708749891) (lf 9372081021903331885156) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 68725718605909) (lf 7969669057857863204878) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293455) (lf 8560181059691454447664) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1384593) (lf 3178833) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 7600896326860307644468) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 1022435872735952918) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835916005) (lf 7674566191972782178324) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950764785700) (lf 117660227125306) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12396716465226405969936) (lf 891816086956720188) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718439) (lf 8191210135125922136086) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373275) (lf 1117009264881107028) (lf 14698373275) (lf 14698373275)) (node (lf 1423205656064065580) (lf 14227996756) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 122609976533143) (lf 6493974566855176880140) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389500989) (lf 8117450185926272122912) (lf 8389500989) (lf 8389500989))) (node (node (lf 8338730055520019054755) (lf 7896161321232462676012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 1022408384273760268) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825364451415) (lf 6936696425724523053070) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293473) (lf 8191246184813662093372) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 7674737355146901635140) (lf 1204359)) (node (lf 30239724216359) (lf 98963563118638) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 1130500273023090702) (lf 127008023109831) (lf 127008023109831)) (node (lf 811075) (lf 7010555459613533536270) (lf 811075) (lf 811075))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 126455917625396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1022420480244023328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958125) (lf 8560226080294565445652) (lf 1958125) (lf 1958125))) (node (node (lf 12147925139) (lf 1135001673158066220) (lf 12147925139) (lf 12147925139)) (node (lf 12282388647) (lf 927853680941187148) (lf 12282388647) (lf 12282388647)) (node (lf 14698569875) (lf 1044959920871243838) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 8560009910810986151962) (lf 679987) (lf 679987))) (node (node (lf 14832607381) (lf 17046741118) (lf 14832607381) (lf 14832607381)) (node (lf 1564735) (lf 136354072559706) (lf 1564735) (lf 1564735)) (node (lf 1117012018962530456) (lf 7674692288364302270476) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 8389599345) (lf 7231979450987862016036) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1351813) (lf 3473723) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 1135020364117164078) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1022401787740766228) (lf 1663051) (lf 1663051)) (node (lf 1062977070778040516) (lf 7674701296663068655630) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81605370723237347941498886) (lf 3408231) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 9371783759039157452854) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858300615) (lf 1022425978070679588) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194661) (lf 7231844335302459260950) (lf 7584194661) (lf 7584194661))) (node (node (lf 819738705199775878) (lf 12214902838) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1482921) (lf 1026932872743518284) (lf 1482921) (lf 1482921)) (node (lf 121510599237829) (lf 1044959922079203408) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852564533) (lf 6936714450018637217824) (lf 7852564533) (lf 7852564533))) (node (node (lf 6375612431) (lf 954857684640055340) (lf 6375612431) (lf 6375612431)) (node (lf 1564861) (lf 16912449648) (lf 1564861) (lf 1564861)) (node (lf 122610379350171) (lf 7010429358823966933006) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 8560145025396877279270) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3227975) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 126451354222638) (lf 3154485291) (lf 3154485291)) (node (lf 8043708269824413548682) (lf 1022405086409916438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071983720075411622) (lf 8560289127390813863950) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9731956877) (lf 3482023) (lf 9731956877) (lf 9731956877)) (node (lf 12550856883) (lf 9371981917422762115126) (lf 12550856883) (lf 12550856883)) (node (lf 8191291231262545068174) (lf 1022424879364341808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413527748780) (lf 7010609507207108591638) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1253525) (lf 1117004866834595916) (lf 1253525) (lf 1253525)) (node (lf 105015911276699) (lf 9298185947122674466894) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232641372183) (lf 8190993956846249820172) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712007896) (lf 8117414157129253093408) (lf 16712007896) (lf 16712007896))) (node (node (lf 158331889188880) (lf 837764096207568940) (lf 158331889188880) (lf 158331889188880)) (node (lf 13624729795) (lf 9298276032309361573990) (lf 13624729795) (lf 13624729795)) (node (lf 121510733455565) (lf 5903651735997144842254) (lf 121510733455565) (lf 121510733455565)) (node (lf 3277077) (lf 8560280138883256778800) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006739467) (lf 3342673) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 837768494254080052) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1130491477735243802) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355080093924) (lf 8191093040436098662420) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (node (lf 12685058227) (lf 9298140900131284402234) (lf 12685058227) (lf 12685058227)) (node (lf 114912791199888) (lf 972880880249536572) (lf 114912791199888) (lf 114912791199888)) (node (lf 62129856913489) (lf 8117450180428713984022) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684894363) (lf 14630838362) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 1117009263874408532) (lf 16980091067) (lf 16980091067)) (node (lf 999917878962077846) (lf 7969714092754625363980) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139105000063196) (lf 8560226086891635212320) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 1022421578413490188) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523604059) (lf 7674566188674247294990) (lf 8523604059) (lf 8523604059)) (node (lf 3195173) (lf 8117540273311982485564) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3375413) (lf 8191345268403510935620) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1144014369366392878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442438) (lf 1022425976594284558) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859779) (lf 7969786151448175050766) (lf 1859779) (lf 1859779))) (node (node (lf 9731940491) (lf 3539291) (lf 9731940491) (lf 9731940491)) (node (lf 34637904994343) (lf 139650057355316) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 1022425977802244128) (lf 1695823) (lf 1695823)) (node (lf 1941675) (lf 6493947550754970746902) (lf 1941675) (lf 1941675))) (node (node (lf 14295441557) (lf 117656804573230) (lf 14295441557) (lf 14295441557)) (node (lf 12282290327) (lf 9371900864724097204300) (lf 12282290327) (lf 12282290327)) (node (lf 51133264076869) (lf 1022438074846249028) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 8560081968405024210970) (lf 1859795) (lf 1859795))) (node (node (lf 990895282853200020) (lf 1035953267681312868) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228341807) (lf 1135026961187209306) (lf 4228341807) (lf 4228341807)) (node (lf 52233044189211) (lf 8117423153333391573004) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195139) (lf 8560172045895129923620) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3277117) (lf 188423) (lf 188423)) (node (lf 7046832169) (lf 14362001454) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 1022413882368851988) (lf 6107553867) (lf 6107553867)) (node (lf 1892455) (lf 8560145012202737745934) (lf 1892455) (lf 1892455))) (node (node (lf 113259295359110) (lf 3539303) (lf 113259295359110) (lf 113259295359110)) (node (lf 11879686289) (lf 918834387058524214) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 1044959919126413348) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 8191075027137100775446) (lf 8389501029) (lf 8389501029))) (node (node (lf 963870385950048390) (lf 100064618741814) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2039961) (lf 1144026463994773580) (lf 2039961) (lf 2039961)) (node (lf 990910679573217476) (lf 1130525566756962392) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147479) (lf 6936723457217891975200) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375563287) (lf 7527082324569524437036) (lf 6375563287) (lf 6375563287)) (node (lf 1564833) (lf 139654889193596) (lf 1564833) (lf 1564833)) (node (lf 122610245001371) (lf 5903633721598635327502) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 7674692308155511570480) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3375437) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 139646433361966) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 846759199962005526) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 7010438369321756573716) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 918836586081779770) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092016033906830) (lf 1022438073504071728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 7969840199041750106134) (lf 7584211023) (lf 7584211023))) (node (node (lf 1777817) (lf 981897977524863054) (lf 1777817) (lf 1777817)) (node (lf 9224227824150619963546) (lf 117661971955796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610110882003) (lf 7010429357724455305228) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007675) (lf 7674701306558673305632) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 8486421102795223040044) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 1144052852273938544) (lf 55531042021443) (lf 55531042021443)) (node (lf 16980353243) (lf 7231817309306648477710) (lf 16980353243) (lf 16980353243)) (node (lf 3326231) (lf 8117423179721670639676) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9597722763) (lf 3490133) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 927840486801653812) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 1022420479841370138) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355080077480) (lf 7969786154746709934100) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 12483166266) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 999902478013808700) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 8560226081394077073430) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832328853) (lf 15301927012) (lf 14832328853) (lf 14832328853)) (node (lf 12685107373) (lf 125358687682646) (lf 12685107373) (lf 12685107373)) (node (lf 12691900403601495457864) (lf 7010501415318493364236) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1139548160517701820) (lf 7010510435711887654948) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 99517413499043) (lf 11543642156) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1022435872064864268) (lf 1630279) (lf 1630279)) (node (lf 8523604047) (lf 8560009904213916385294) (lf 8523604047) (lf 8523604047)) (node (lf 3162407) (lf 8560280145480326545468) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p36846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcce1998072a00f019400c820e9e1b38f480584a5200d3ade0238049064d37ce6f98eb703763c328c6cf131d7a06ec6fd48318c2a1b9c3a5821b0c8d1ebe3d78830a317431c1535189903e0bba8c3c72f0d7e184c3ac88a9103e23c431682f50a4a1dca8c2c835105323a44148310a3070bbc13f91819046203646b880ca2ff10fc81e504984be41228bec5030bde16aa435c8d710d545ee01a80330022003c0d2819b0b6e05c28bcc5610e4945de1708724a2eb1d7c12f8399068d45ce2848544a2e30bbc457c8af11ae208a405c8ad11d2202a8b7c815106d237647484fd11b9419e8338718a2db08d46675157a2ae017a8b5c05f22ae02728b4c58b0ae1459e46b88ae8f6b23943da805ea25b44b402f5165915a23a447b516382a601ca89fd13f0b0d44de0ad913691b723d446d8718921f0da41b5890ea2c303440eb51598062148c8ac811122bf222c3e9c8ef0fa545765cd85d11665223644688e522a9456e1b489d4938f271c1b489d8a2b310b42c45157a2761eca8aac7eb03ad454e5b285d3164945462e885cf1635453e8a78b550bda2e228a7c5ef0be62d1a8a6cb9b169217e45be514b97322cc42e68b72a293055409b50a9973217bc5c347bfa1521efa8a3c8e91051451639b914391d2237646e8718a283239444647c991da1f2289fc88d11ca1faa868c7430dc615d42b985eb07fe1e148688644a27b22ec41b50c18e921564860864490e321c489dc8ef0f7d44e60ae913781ca01ca89ac0e700e544ce4be897f00e544c682588268f6f017c3db888ea25b44b43da512f911a44b647288728ff323943fc512b81ba01ca894c15f00e5449e12d836b0695449628783d90831448e88285c70d66145c28a82672243098c014511f87b20f4429f511d85be0b74869511b8eba0b240b190570b56446641d8845113d445e3b186ef0f15440e3a69102a22b1d842f28776910723a444148098dbe138c34a8809095d21b6453886ca22703a40395111908a20ea887c82b1177235c45d50bb8d2a42ec41b50b98ebe0e7485c510d8ebe0b241cd8346a217418c47851098ece1de2861c6152185441e06d80baa20b1aa438f85c6a20704bc1895101880a191287fc2dd0a7e43f61f68028a1f71d9c16b83ad06c543e622485090bae171a81bc767206a0d8481b82dd05be435a87bc7670ef543d63db805ea06b1d9c358826904d640d2464c24d0cf9202646488f510cd1ebe3d78808919b233434a50d58ece1c8c16e82df21aa1722479c7670b861c8c1b147a78f4e23ca879c3f3092543c63918540a1db1b5487650ef84ca0dfc876c0ad052d22564808894a1d717943bd50e987061d9c36885e70ef9439e07e813ea1cb142c2868028a1c7114422680288c93185432450e18c3a1bc420b8656a1bf091c1208638a1bb1874310822a918f1ebc4638694a0ef1a5415388c911ea2042821c69511e22404463503f8c360b5c81f9077048e18e281cd04320d5227644e903920d51eae3d5889ca1b702b414c50d991ea225a86bc45521ab114c01450d38896111c0145061a0c2225a868c8b91209433e30f86210051218e46b8862a19b1b5484750cb8a0217342d450bf8c361b2c31c483383d60b5c11847a98c361b3c84744ab8c2a20cc41b87a70f52204445b88cd055a1924255869490330b5c1ba90be8f5b1eb440c50c985ae0ddc85f50c7902622e647488b8a18b095c15982a6a083410434a50c3880a1922860c8bb11ae221285fc6a70d460eb41ad50bd8d2a226c85dc8d7119942e61648346a16f097c164834e9fb31c0437d8fd8a16b225448088f0902b235c40a50b3817e02f400e806d027142c607a81248453012411447b791a61eda857c3d1083542b601c808508fe02ba855c049048608a2854c8ef0fd1429e28785c2a14b03ec07c8724a1470b441ad50a18e4615c284fc55f0e49427638084eca137041429685bd0a31426601a815700e5193e30e864f0d65425e0f1820ca12b012c1eb84450831424e30d861f07ed4246121824105253da67b48f7308463dc27b4c429085e3da2818d031083e107425d83d1092540c62639030a11f1d9c13286b2a11b057c843508b8de2422622286b2a10f01241228072a10b15ac3925083897613e2840c04b00e541fe37e87011eed41f630e907b8ec61c9283cc187031a0c1a3fbc8ef0fed41de120804903c608b2429c8ed10a541d61a781d3106623d43f050738eb21c242d68349112a1c2c3d788f10ee51c263ac883110721ebc3d588f1113a16ac2d687090d061dca0e7c39f016a073a838c2650532060c1b0506f8ec21b2c3bc506d867a0cfc039506b8eb61d1c1d487848d031a043b988f10f5e20c446c83470d221c62340c6810d0a41a638c834720cf23744748834a0cb01b42ca5063920220c2830c7a7120540ce81985c8a0bf1d9c132837306bd411e30987370d86411a82ec2d1060d18de30d8636a0b71d9422485c6a0b3048c0cf477f8ec21b443bf505782c60d3a82ac3ef0051414e3b2850f0c02113c2e050518eca143c300844f0b91413e30d83f30c794136481904b91ea20ca824c2c7068d411e0fb862ca08b0f847f350438d2a240c820c8f5119140fe16b82dd045940f63ae85010b9e16a281dc75d02c60d2a47fc90111fd40e63d58908a06f171c3918360a06b171c819c5150a2e00a2818c3d70841) (ReplayFast.packedGroup 6 0x480646d8902a3ff0b9431551fd8f56232a8fdc6cb0c6d45f61f0917ca3f3021c05c51f7a3e21d5a8fac0fd23e7054c09b5123a32e054c09b9123004a106a8f8c2530cf147be1328360a3db094c33e51eb86f60d828f4c81d0f65225e8ed85ac90770e8c41d8896a3cf19e43ab50b383ee42ca8f2c087017d478e28383f30bc614fa8f0c7b3103a0ae28efc65d22371b0488d517d8b9a45f446051dd9206436446051dba16a1dca8ecc6c70ee5475e28485d707e614fa879c6cd21e5441e0439106a3ab021c05d51d38bae474628485c0a39f0b1c1a751cd871a1dea8e5c6292393149c43f88b0a38f0e3483751c58d9a0fcc31b51c381ba02f28dac43f236a40f28e0c6d10bc21dda8dfc5e70efd46f62b28598a3771b442f38776a373140c2e891b7887616a28dac89b10d612c28d1c2510cf14666280918f887e16a28c4c2bf057a01ca8bec52710f622628b5c0fd026d44de3d99127903a0aea891c5770ae2144c09b511b87c218a2880c6bf0ee543fe12f834ea1b7094433e50d18de61e22865c0db0179431612b88c489af1a9426b50c187a21072096d143113216aa094c129025a42de3ce87a2918310ec46050b38e6e462284ec75b21a1426e16f90fe89571bb42555075805645aa838c7652245202621c8808a0af1d9c83850498ebe41d2340c7590d01022e022808aa07f186c8cc50338c2a4302818c39b223524363b2903292031d2488048f5809640c2477c431213923b63af905691d318548d148e58eca463a471c75f20912386127913691bf1d6c8be48d98ebe449a46bc049207d235637090c491a7011c85948d18daa436a466c399216d23063ae90ca916b157c84d434b8ebe0d2a314c6130c51043e016810e8c8b185432241fb805e07ea0fec02f03f907e601781f887d300c41f443e580620f921f1c03107c50f9e01883e6813700ac04d40978056025a04cc02b01310276015809c826300fc09840b7807a02da10fc041043d08860208220843b010410e42258082089208ac02d02290fae01883ea844701041114113805a044a088c02d0221102602184088817010c20544078086101a207c043081d1036021840c8c8f185432348ab91ea22aa3f9c9010fe5078648081e0914f240445a400d91a600323fdc8d30ff51f0e46987c290eb234c43a485991a621623d0c8e50f41215e47288c0909b2394426480391ca200a3eac8e50fa921164728856905f21144174825908a2092407c845101d1f9642287e4879f229c1e74887914e221a43fc8a710fd219645388648fc7229c3f148c591ae2332456c8d711a92086474882090f723a443d48a391d222b2421c8431145214642188509187210c46248939086224a43bc84310ed2176421885c914b22944614841914a210240ec8a51039201645288048ffb22943fe48cf914a24323cfc8ef0f3d212e477884a8f3b23b43ce47ff91da1ffa38cc8e30e31232e4708718908f237c38c47f391b21c6234ac8d10d291eee46786948f73232c34a43cf908e0f3a0f0c7f303c1017e3dd805e8f671ee402f47b18f66017a3d1c7b100bd00363d1800c8f4b1e9400647a18f4200323cfc79f001946ce1f086c10e6a11cc049829903e218b241dc83b108a242c3c248978bee0e8c0b183490e2e1d6c1a586930e221a343c2890311ea225c2d843478ebe0d1a1a7c75f069d0d263af8348869b1d7c1a647738eb21dca3c2c75b0f0916b63ae85ac8b631d742d845a98eba16a22d5c75d0b5516be3ae85ae8c57184c315462d8c2618b28d0c04b2341467e022919ea293011c8a45107808a441a877c6d521dd449602591249067012441951b1848208a2875c76121d5437e30d90dea16300d485850af809642ba873c04721cd429e3b290a6a1471d9c85150978482425a115c049045508b6024822c84630124118441d80961072210c04b0841106e025841a8833012c20c441f8096107a3c6c7630f191e2e3b1878a8f131d8c3c4478f8ec61e3a117c049045d083601b820c8b8b1d942e245c38eca170a1b1c76706c517263b285c88b831d942e045c78eca171a2edc5db0efd1dee3b0877a83df18840f743db8c3e0f6a05fc045017d195e30e86568273011c09c413b808e04ea09fc047027d04f6023813c817b011405e40b9808a02e205dc045017502be01980ae824b00d40924137808e04da31cc61b0c7118ee30d863a8cab187432a46538c3a194a328c61d0ca1082e01b820a842700dc109420f806e083a108c03704210fde01c83f687eb00e41fa43fb80720fea1fcc03907f10ff601c83fc86b71d9c1ad435d8ece0d721afc76706bd0d863b383608c7b186c31e477d8ec21df23bcc7610ef11dde3b0877695ef1d6457b4ba18eb22e8287cc76521f1401e01b9006a20b1d9488250dd80924372849c03921251e763ce800ca35f45bc156408b8172022404586b287b3107430f83d90e4946b63928107234d46ae355826b04d21c948d4c5110a2600a28d3c6ab234d45660a59158a34f1aa404890cea34b06940cf8081015d468e3718646a3430f5c20d519f811602ea57bc75d0ebe2bda8cec6c303ee09fa8cdc5f717312e863ae875b1741465e8cb804b0aed466631086ab041e0a528c8c6130c2a2f0a199c335066504ce0999190a32f15dc2b983d9083546562c78574a32714c439251918b1e15da8c7c5090e49)) (q (ReplayFast.packedGroup 6 0x85410d86571759449e2d585ad0a0210fc5a2512386a61c925e8c2c9073648425c6c2ab176d2c2e10d910294af20bc38c47ad816a10e415687ad0d290aae5ca82ab14ae4ab456785cb07522bfc164816324fa29fe1b4833b1531295e52b82ab025a178c956837506761d645678985130e2cb454c82c50e6629fc5c18503255e46e253fc7670a0e162c2b9833f026e03f416f8a5ba3560d8252bc2ab255a0aac567833b0eb2172c54c920116dd290630e872492931bc492349478d1e16a21b8c7330d8e4a9a155cbb9025a2b3c1b8894712920aaa513c6c516590aae15583970f190aae91f85cb0f12434436c82ab14b62a943ac85e3149a2eb45a78aff165a097c10d81630d8a12ac1a74949a47e43443ac85cb159e4a2c4a492bf1132227c441911114fe140c52049498b16448a4a3c12d075e1e32201c6a706c606141ad4371825a0cec1b842cb80fe00a2155ca5b0eb2295c1558501168a28f4576843f02c64a52155c759250e25244a38b0b15da289c574821b087e466405a889b113246d440a886b11764a9415682ab096a20c416582cd04c2095c06a8403047e449c3d24a5b8e961d045e8437186e248fc2e58acf25762e3495e92c10eb2172c961889f22222bfc0b188cd250e1c9c52d52c38b9616a42d5843b02c6178c56f52bfa57e4b062818b82a57f172c2d485e3251d4af63ac8a5725064a1c57f4371875e0dc43c786a721454aee91f87630b962b3c3c490d10d421e341d7928b2576141c2b987250ae203fc09b814f215e150a95dcacf0b964a2c295858d0e4a0b5409b85790836008405f81712576058c57f52bb9bd23ab40d783bf1e294ae637192a5120a41aa95bc7330e622a2295ad06b25621bac51a52b3858a1ccc95252b18dd241aa955c6c50ee54a46097857d0ab52a96164929094832bc45208163119929fe3ac8aa50e6629fa552cb8d250e2ba457892ab16152a3e36291da94ff2e3453f8a8f154a4aae09784050ab92e363a5874d171948d60a78136825b04b45db5211913e1eac888890911da1a34835489d82c640c42d5868d113948062808747058a1ce495792010b5104b60968b94a07b082431c412d825a18343078ba117724ab456783a90b9640f45b785e3165a0cec362843b153248443b392aaa423162c3ab86590a0e48d45d691f10c2a427430d856f242140f63a387310a020cec54c82c5255e40f4900c68b0d1e480483552af8e8e22643d5914312121a1c83549e18d8e2782956c79117694aae57f816306d241ca954c74b043620c4887d10f061d4a9e1b68772a54b18543a59142a5470b441ae52a1976a4a7e3c88bb8a18b1bb4862529d8246150a94cc26b06bd4a5e32c8652964716b42d5843b0a062c8a947c43f08762c5a946c25b06d64432944c0b50dda0aa2943c16305924a3290fcc6d243d2dde0d381ab1dd5295e393873116ed04b60968b94906701c42cd412da51e445c2e58acf025a178c4198a4d02c61d7412f88cd20622edc5968bad106e1c4c362843b0dce2312419ca4d15fe0e9488b837525362eb45a7878b043602d4353835f06b647944198e10825b4a3c88b85cb159e4a249438a5d250e058c164875d147a295c39885010c2a1d2c0965289a51e2edc526875d0b962b3c1d2929706ea4a2294bd1170b964a5c57f8b6f175a2ed4398873d25324a6e379878aa533445c5d686150a021d745a791990f162264353914305860d6a94bc75d222e172c567878b0d4e1bcc94b924506b62a641618b6f175a2d3c39c8501233218543a591fca52f1d745768b0b15d21cc428091990c2a1d2c44c9143058a0cec53b528f972a0ebc57b85cb159e4a3c2f18aff149a2cb40b1843b252b2334949d1190b594a461628a76a51f0ebc2e5928b159d4a3681885ab0d2247f2945caff149a4a1e9438b6ea5130d941c2838925120b240b1927ca5132bb453b89d70e62140416286c70ee623c444a903d23321a3c57487f30c0e1d34578528784be140481852858d620a5a941c5030a022d8a940c43f016a1bb4258527f85920d2293ec709069149ee0aa813ca4f311143055277848a08ba93ac6970f1549ce10d8faaa4e30234937c1ed005149b60918540a4d701b427d51ef86fe47ba147c28f0d6549a60a88136a41b13fc906526784121b3c31e526580da166a931c6cd07f14986224923ca4bf1b4c92ec3950ef9496e27f8526a4b305742cc525784ca0d6a92ac4490bba171a896c2d10e4913ae89684eaa4a702b424d5251811202fa927c26521454936134924b84d64392924c15b00e5491e20b84d4a48b0dc485152438cde4712920c3d507e948fe3778788a47b1b540568498a4771ce48a152398cb21d5a91bc01f05c148d630e84170a0e162c90852338cde489632886550d2e437e86f9224a463142429f522f8cde1d5c2b286510caa1a5c86f9212a45b05bc81b522b8cde1b2c837863907160e1c19e922983ce082a913c16f06ea40da2acc66f0eae15ec19e855907fe194432a8697244b08a40f18638a4470ffc32b522187a2106287ec12305a643f42a2521f910e232a90ec7290a0615f48be521b8dde195c32882470cfd4866283853ea42f04dc2ba5215848e08a2909c1eb04514846392857501fe47ca907c3e310a2017a906c57d0ab1482e3658776a413022c26c5207871a48162ef877aa4071d6c1d182c70f0a) (q (ReplayFast.packedGroup 6 0x107420c909525bd4e1608080ff0e494e0e06c80b8a70305542b48138a6ff1a5c3528496893b127434e8494a6fb0b741348360a6a3108c1e6811126a20f8a9bdc643043d4de63678638a6ef0c2c3218220a1130fe41fa86cd21114dd601580cf0f454dce317848307ed4dc632584d108354c5e98b87b0a6df094c0af875526754db634f86b109314dae0ad80d925f94da618181248fbf1b349a144dd90ba1f7a26bc4d709b94d9e33e936580e216629b1c52b0e494d8607484faa6bf01b42cc535d891213ea9adc0e309f14d6623d84faa6af4d4408851d38892474a9aac6970d4a12629a9c5e30a814d4642887daa69f01bc27c534d8cb60f929a5c7550cf94d2621487b4a68f1a743588292a68b1b4c3be447b88f6122c359534384a61d5433f5341829603bc2a98130a67f14b4392533d85b60b541a0533b85a60b641a052fb81ae4bea99cc63307f14cde0818724a66b0374999c4bf01754cc60778110a65f079c107532d8c6619fa992c05700ba4c92995c10f2643001404b400780b6015c003800926414ca63aa859aa64f15242ca532587f20fd4311845903f61fe43e0809ca6470c6439247fd8ffa1f12990c097263f4b2c088531d81e2044298dc05700ba0a8403b821f013644ec4005319897615bc20c53178fa6044298ac1fd0feb08843ff87f4a6274c3c2c953118ffa1f62987c3d1218219bc1fc47cba2761f2a986c0af0d9e1acc1438638a6170b54014530980ee02da983c07f01ae02ea982c249041d4c0e0919301860e4bfe125820ca5fb00e403952fb80fe02ba97ccb6d0b9e2e4a97bc5ef17214bd683388e2a5e71d0439f8ac6a5e3031c0628f4aa5df034c0648deca5db08dc11152eb886234da974cd29199a190c6a052b5863a04f2917d1a90ae546d612f82a883f3077c0fc51278516083213dcc5105d632fa096c27b0bbe2edc2ec8b6f0e621d640968bb90b6e0dd41558acf149a1d1c96e890512064ab44419127170613fc19d8a99058a236c95c8613175a15645d2512784f604b45dc85b706ea0aac5678747149a4b744829147120e21ac43191670bbe2edc2e585dd165a17645b783a9255a1bac300833b169e449c54c8439016a09948f782c5096a0ffc187821b236a2eb434b922f23662e925c6c7671719449e5db8a9913fe0dc447888ff256a449c56752e782a204f2972c0d901794b8e37892e1844e195a96fc6f10d654b761d592db8dd61e12096c12d0bbe09ea96cc1bb1be10bc641082f0a5af0df416887790d3e0d82952c2c5254909ee13d8b94a56b4ad45dc52ab86ee0aaa201c73125550aae16b83ad06b904b613d8403025a0aac2db92d5875e0dd4969412d8c0604b2155cb9f0c160aac379903aa52313fc94851d98e624762969c35f25a31a9c3c552cf8d824a1a966c09725971f0c3eb52c9887611ca963ca99174a07dc4ff52c581fa04e2961c2c506214afe12b9288a54704bc188503b87661e2a5e8c25f20752e3616b8724913b15ec91c427b84f62e342f2889c93eb1b4c1c58778913b27d42e5889d0bce2dbc28088c1254616aa44ec9f50b96227c8888bb9113a2a6457f82c72502293244ec89d15da2f441948ace913b14041948acf113a2bfa864c2d7075a0d6a4fac59d0c1a183c95f85e521922b3c1bb906f0b964b0c3a385e7258a41ac481877906ee1d7434f86b50da64b1c3898501163a27d421d904104ae28f2963c75d0b5616a40b0868f08760d8458e8b3705861cd446d52c58d161bac2d4850114794b0e5bc88c10bce2cfa960c6f1082e194295fc59d0c1e183486492bf159d43261bb82d7075a4324591835d06b63adc358826904d605e40b383c9065a0b0403380db01d200a420884d8a57f1eac4848bb920d64af63758a4ca57707dc39b862aa51f0b148a152838d260d3a5c6c27b17191c463888784a4eb0da44714b8d8b3a2e345db912786624a82591c37324ad09ee13d83090b3a172c09688fb24ea449c3038aff02c62c8c2d585e12505449e2e585e5224d49d6184859d025a1d7444f911124ea0e6c1648163119a0d24476836504b626ec3698778a4eb0c242ce812d15fe23ee1d78377057749d43bc427b91f64a3c56787630b3a0ec488b878b0d2e1b6435086f325764af40b182bb04f6141c30542bb8b962c8c2d685e1087e2d6a13dc89b113e1f94888827b05761c9295ed11516194aee56783b10f161bcc36c8697222e23ec94785cb224e226c44f87e522222bfc13d8a5d871a1de24d5c73d2285269e1c387788577058c161877925020d941c5834d04b626ea13dc86b102a1d744d589a714ba2f4c5ad839f04be185421f80b5057640ec462827b05514a061cf825f11d923ee9478acf11f60ec43c586f30d421d8c2ce860b0a0e1c942e582c30bc62bfc0b18a4d16460e7c12f889f222223b215dc39f057523ee94788faa3d3032c04e42bb84be058c21f86ed016a4a040e784b52512074c15680d3084a08dc15d814523d14ade0b1834c91f72b3c1d8878b0de6172c89387ab11f6227c8888329256e2bfc0b192a70ee61a141a6903b058e0e7c50b52a786d22a62893d12702c62bb48cc8ae8a547058c56f529583ee0bba947cacf08070ecc16b84030f15278636289e0a51714042d5528787c218b293ec209060d2c8e59185ad0c0e4a3a923c37b2545484616891ab214548063d38772a36b) (ReplayFast.packedGroup 6 0xe3487542a98dc20aa2a81c6150db6231aa80c6cb0ef953fe9b69088a9fb17142e3850f0c2153ee3ca8bb6a9f304bc56954f785ae0eb459154f182a253c409c85170b81498e9318498892b125424c86cd27d953d630f861b07f14e4635b9390a9e703648ea54f182a2040496285c6a9df143c30185c0a9db1f8c48454eb814e099c048533182864cc2a3dd47b07f953a60808724a9cf054c18e8136a12b135c86094c3212a1bc426d54e5a4420f448444b618c4e2d82a71c485015d5386a09866aa9bf119ca6ec07729b5413e366904ea9a30a94a6854db81860262a6cc1190b35535e3668638a9731284a5c421d83be0872a6ac4592979534e2679306a9a3190c111533789020fd214dc15d0b350a46148869f0535041608293368023007400b80110046009499c863321ca083c16a872489bb04c426e840aa99f0574a4154cd804608a416d8724a997057c3aa8340a8ff102ca3f83e6a993057c2cc54c784164fc410754c582be165e3aa8596a27f44fc0eb54c387a20fd2a60c0cf08ca0262a5fc467297b01e404c54bb8c0e51f2a5cc425080d52de1298072a96b1764a59c5090b8d52c626180bca95f182c94d860ca95b130c8e154aba70a04e2a54c49f09d1529e3f481d6862b0c5439254a58a12170aa51c04326915286008801700e5527e0f382e0a93b003c00a8072a9370be4392532ba2764caaa4cc4690131525e07384f4a41f12ec2b284188ff7123c29b83f48ff3010c1e6920e800f017413b800703f61fe43fd87c10fae025c0028110a92b0be4107549384a619eaa48cb29172217445d4548f824a0bec392548d82924c72042c083010a1acaa42c5672909522e01681d70fd21fac3e980038f6a000c08854898c660fda9f3c24127cd4c5e0169316a90f01dc232809aa90b055496254838066037c03944b989721314359548188460f3420383e328ff212c42a547d8de61e3a8a9c60721a145461ea83faa29745448a9914aa2a345448a5547b8bd2061483754798992134435954778c9a4682a3ac1550ace04e2a39c805044151c601383f8a33f03c48afc14b0a4215b6088915f0b0104062b681010271132e265919ea8df03f48a4546d846a077c0fe546b84a6092c31c5469899e4752a33c5070b16150aa32c4cf2441518e61e8643188d51862a98c72915718ac45588b6a8bf021c86754598d565162a2ec32b2805516e0628c22a8b30a64a248296a8af190c5d64b3d8cb62cf2a20c107219d50fea1f8d23085634da8b6d44122da32fa0fcc2eb03f14246355944f0e3e1c8430e86210092424411690cf063e041aa2ac7d70221514e06b945180fe02e2a27c03700660a62a26c0cb289701e404b54498c361884982544782b214e42cd544581aa031c611544385d62a1aa20c23d047232b2a1fc433085e346aa1ec0cb01a62ff2a1dc7b50f621f04995c7d3265550e61819402a86f010401e8c12998333046728237199d330611f8239198150d66238553186950ce4628837069950c61508c30a85f34cc37f8cdea807186c3109402a85b50ac5d18665175950ae32e8663174950a6831881ea84f189c64e5425808600fc63454238e3e187430f85750ae612ec20d54218a4a2a1aa0fc6930b5d507630d86212837093410751cb8d820f848e5541989864c1aa0bc61b0c3e0fe48e09092a82b186c30f853707f1504e45287b2a823187430f85650839503e24083f6a7ff00d49ff43eb80be21441f5540d81c6121427d540b8c36187403286789303186c30e806b006619e4354861b0c3a00e44c0897d130a126c32d89531a8e301c2348d22a6bb038c9ae54099a6e1c04672540782be01cc127824b052950162ff8b46a807092c1075401848608aa9ffc0f70102433a9fec0710cf14fee44f911106914fe607484f8a7ef05b40b48028a7eb17bc57747b78f6e16029f9c1eb05c14fc63678636a7df05542b4813aa7db0f441fc53eb889e136a9f4c64d0ead42c60a790b0a7cf078c1054fa5854a3e929f2c24304a219529f1c2dd04d20d6a9f0c657242a19429efc63d049a18da9eec6cd07de18f29edc6d505314e663949398a7b3039c07483c8a7af36647ca82771f814f5607080e9092d40de0b785dd206d4f4e06c91f8a1ab1c8c86a490d8d6209a4135890ca74f0f849d353d1889217029e7c24b04254f362a1848f0a814f2e1be8778a793141c3924a8fa372174454749018c2a24029e3c1c71bdd4f160a88138a7871c8c2d985bd206a0d8a85ad0b50b5d4f0637d84aea77f0ebc3c553bd8c061e3a9ddc153027943562e4845521a94ee62de9036a2ab1ed48aa53b78d9e0a5a9dac3772191422e30e908aa617098c133930aa72f4e5c31553b3819a0adc04b913b10354ec616a90a5060d4ebe16b835aa75b231442353ab8dba41aa9d4d16711354e9e314846d274b21944584829849a084a385c2c50fe51c163858705105140ce2029032a7471d8c9d0c2cf0e494e7e12d8346a4971c8c9be924b06c14e76224845307ed0c161f986cd0c7a0c142a2539b8a0e16629ccc6650c514e5e45588e6a72b1b34249849b0c6e038c33a8072a72714242ec926ca723196c314538f87e615129c6c16f2423143c92a503d8d9e40f245fc767242120be418821b117e20bc18943238ac60c8c392538b93e227e42e78a02a71313cc27d80dd09bd4e1e152821ca5bf)))) (q (q (ReplayFast.packedGroup 6 0x3b949b9864b18c6318400f872503da1acc25b922108ae16fc2b952df87a202246308c630022197c76f84351dca4dcc32580f71d86012c01c84770d66023401481dd03da098c8448ecb04ee23848d0c5350e4923861e88011264a3b0a32fc0f707a2012c01c853b02b20fd49f68595024a11dc24185610c721c9432582d3292e1aca2dcc4951ace16e477284351dbe468404480111d86012c01c805b00ae4b7c759815d09f6116498687c10faa044400488e1210e3b2c7648277000e197c98d91f91b894c36a6e80991b8a01d499952df8b723b9421a8edf23420f44044920f259b3b8c937c1b71b8a12fc8ea51a187a2022490786719dc611f607380dd08fa3aca2dcc4950212022402586710b721204a8d825325fa056c0d2508981d2094416045b98b72318c1e880890c9631849b986b30072012c046802903da530c3928531034a1fee07384fa8b7302241e88477096e023ca6192212a3a115c28385b90a81192e32584bd083519c66318c61020918d60038eca892b0224071848502ea3acc27b84bb097e1236771847d836e3712044c3d1009600e46318c611dba10c42198edf1dca0224a61933f08fa040c2468d6701024dbc014448d98c63b742188edf07a210cc7728c610112530c99f847d020614ec72e83f70c5e188c28d80111d86012c01c805b00ae4dbc00380291d96023c043808d04a244e46e286b31d6606dc3258ee30aca430223ecedd08623b7c04494c30a6e3b8429d8e5d0a36016c02b8ea101e204443eb87c308fa52fc6b3447d80223b742188edf08663b9404494c318c60f44630933f07ee3a849b7862f009600e423e8029010a01fc3258dc5218215940e18ee288fb318c63093b105b6028612994ca81130f4476e84311dbe10cc772804b0072318c63080890ff611fc24880a10a764cfc1f9847d020a094ca67819e843f015c02e82a100fa087c05b863f093e106a23ec04b08fa020c937447d8d664b7c32580a78b1619da050d3ed1dba10c476f83d1011212442198ee5009600e46318c61014e1584392946b0eaa057c99d933d2102028401440a788663b9421894c51dbd02261e88edd08623b7c2198ee50072029c29b847d091a4c4c2188edf08663b946318c610ac215943928ee305363acc0db8dc5011204140d68ea085371d5414d408980964dc435981ed011200a2053c3d11dba10c476f84331dca0044761804b0072318c630935526da029c24a93ed29fe539422591a128ee15843388ec90e4a077c31a8159214a04943efc2d3005118d62188edf1ace004476183d1009600e499282771d9644e40d240a7a6da3b742198ee508623b7c1e88c6318c20fcc05392df0b160906129867e814f10cc77284310fbe3b7a008c3d1009600e46318c61014e090476e843108663b7c77294890c66093499c933f0a6e079c008935526da083486986d50d65090605383d1009600e46318c610c6a545424092cd08ee4ce477284351dbe422491090af0ac21c940f382410052429408281a284830904327d1c31b89090603a8c6118c63b9421a8edf0ac21c940f3863f08b2359c0588241011a193c764934f261a4fe414b530d83ce016c02e820b05c60bfc72e94db0f821f54401810f0012087c1508ecb01d20b02120d4eb01221a9c32993e704824e84114508987a24b3499c8ee5086a3b7c9078ee3009600e46318c61097a12fc8448dc503ca4c34a8f8028a61b318c63081052a314b36a8a83d10c6a029c6b3804b0072318c630851b2a46545c25e84bb097e12dc3598ee31b8a01dc1f995211dca10d476f853b1cba4b349865521849a549433c551587a25224a909514aa2f029c91085072a4e545ca8e8572aa4f42bca9183d10c6a012c01c8c6318c211dc1f995251dca10d476f933f03ce00a416a934f265d54961e8804b0072093432586b303ca0044014552387a218d40538c6318c2007ca919221215e54942838267052e03a4124949d0b1a3b7c2b984352a2e3b9423b864b0d6518d6241863507ed549691085072a4a15cca9083f3269e0832a92d5252442141c1e89517241e12042a05525a442141c6318c610a763b7c2b98725086a545c17f8ee507e620a2a91cc6318c212f425d84bf096e1acc771951f1b8954861e8920f1dc6029c6b3804b0072318c63094c307ee146c29d86351cba547425e84bf096e37143598077259a4c34a8fc08d2a33070c75052cd80b6015c1378263259a5462a8ed4c30a7614dc27a951b81ce0692986cc6318c212f425f84b70d6637140f281cd038609b476b83591d41029e1e88c6318c2029c76e80e3090a0fdca44863509ea12f425b80852619029e1e8951b009600e46318c61086210cc76f8ee5291218cc1268011267e079c10680a70051546e1fa9339090a3b942198edcaa334c740888ea101da525e046802880a31fa489d845900ae01dc04b826f04ee3b0c02894971d65014622c81b703523b8c75080511db211a4211842d1dc23b6c76f85b70aca182a028c05b00ae014402e95171db6528c77294890c660934013820caa2f0f4490794892a2b3b7c21a8ee4aa27130ca88c0dd09e9543e362843b0ba211b289ac151226944c6164831322620d1a896c767225912be349868d10d622ec25786fb0c8954362f3877caa1705ac0b390ceaa13036c045525b8ba6496aa83c43908d953fea7f83f4aa0b) (ReplayFast.packedGroup 6 0x21ac40a86e1016a4a241568701042a488c2595369858e0d9c9cf5359906a4d2e41082eea67b0b1c12d8347106a208494ac73725291eb637687ac825300fc094533b8292522a99cc0e326b1296e3b38a5aa13b185484e509b8e46426a047c6ad011d4ccea0887248ff3108c3fc532d82ae523a848c69921214abe3ad92aea5731d6c95c51ab8ece46aa1ecc04b07b1202635d88088f970e3c3e5525b8e62496a994c23929a14c9686e94cca6374fd4579531384724dda986c253269520be3a5882ea61316cc9dc52918e9a4a4241dc5f7107545f639a917ca07f1a6481f4ed985923b62978c6ef27c144d60239134a5df0324a4341f9846a07e24c0c69913014b7e0a48110a59b094c9b552b584724dea096c5eb02594ab63c992ac83c318640f043cf8c2e0f3a477c0d511dd01461268050a5630e4ca86527184965252937c24d2659497635b9398a4371a64a2c51b182ae4da2480c6e5120144a60619308a24f0924893512181924bc288ec0d525dd44660a992b493c31ae44f050db8bfe4ac2474c74311d123363af88cc916b0f5445a509783c646c276dc037212d3b6612d839d068d023e082808f02e139761d993ae8fbf0b543ef4c63a1a644740b3836091c31ad45b786bd13e21aec58d86b916e6179c92e456d829615b2450c0ad0c361124838849b0d6605a40b683ef22411f2e10488d127ba099c131802905aa045c18347bf889217742e24671a2320d32327d0610f09193612791288c970924105463591b6209c187458387ea535c1fc457f8afe016c2c145d5886203543d144958976107a23ec03f028e1ed222bc637041907ee0ef81fa8113037426191d480a318cc107401181b647e2003c0891d42004476c84231db6012c2168edf085e3b942158edd00ae014422b8d670baa001c72e803502fe0564770859908d21254765847d00e613e4123849f097e3b246e282a100ee53743e580b688fb004476c84231db610b476f80510baa001c72e81590b321594771842b08fa3b722eac05101123a840088ed9085a3b7c2118edb08563b742cd859300da05742b292cd1d65001e02880111db2108c76d842d1dbe10bc772842b1dba001c01b824d0baa166484085650ce117560088ed9085a3b7c0ae8eb300da022475084231db610ac76e926f21063b8a003c51b00223b642168edf1d86057c02880111db210b476f84231db610bc772842b1dba16640038ecb092b4fe420b90da800f115c6b380111db210b476f842f1dca016c02b80070c464d0a22bc0111db2108c76d842f1dca10ac76e803301c6115c0088ed908563b7407184f900223b642158edd01123a842168edf02ba3acc07184231db612ec9664051892a004476c842b1dba193c0448ea10baa060c6b380111db210ac76e849527f205e47598ecb00b6015c0eb87e90fd6014489d94dc8bab004476c842b1dba125402d80571dc24d6c6b3846909f2039c06e8eb31b8a53742dcc7bf03ad12560088ed908463b6c2158edd097612fc7718dc5092a06dc759449581123a8424a81791dc112560088ed908563b742118edb01123a840b98e5d09763b8c8688525092a17dc2f88b7528ce2e2224ac0111db210ac76e84231db6022475081731cba149425f8dc502ea359c23485d529ba1f0c450445784a64202044c08900223b642158edd01ce037422b8eb285371f4ca53408980223b642118edb08563b742dc84f88023004476d84251dba1254073805b0536146c0448ea1084e3b7c29d8e5d01e204443eb87c300ae503427d94d51acd158690d8676892b022414d80111db6109c76f853726190a6e0088edb08523b942138edf092a0a6c759449580223b6c2128edd01123a840d681a91dc652b46e244578352371210fc6970d4e0a4a044c0111db610a477282530112146c0088edb084e3b7c29d8e5d043e3b0c22b862307e6004476d84251dba016c02b940d26c218d46b3445780223b6c2138edf08523b943aa845688ef006c1fb445780223b6c214867f1dc9087e0088edb08523b94126932d084e3b7c21487551dc902260088edb084a3b742138edf01120ff422b8ee12a02087c8a54457a48251ec2db926b0af2165210fc4fb20ca414c279408980223b6c2128edd090212142148ee5084e3b7c044829b034902260ac93288023318c63083d10022022410f851b07ea4fb4242848108ee120c6b38ee108ae3a8496f8e5d0a423b7c24a863907a2012c01c864b0d661c940829270892b4fb42b093130c71115e04483d1043e146c1fa8481090a05840d1808907a2087c28d83f5090a359c2dc90af00223b0c22b8edf086a3b943268ec903be2384137827721123b2a22bc3d107ea120c9f681590c7219bc2cd421f81120f4402b84571d42087c77284351dbe483c771940d1ace01e424a845909023b842cf809910871f1c42185d4a61b14ec0cf465f81c6538a10fc08908ae3a8410f8d6701c612142dc84f6843f0f4404493730c96115c75080111d86015c6318c6100f2125422c80990f821ef440187c90b7242bc3268ec903be4fe4765821f1b8a0374045449588ae3a8404484950b7312ec25f8ee30386371229ac25122251256279808888af022400883d1009600e46318c61092a359c2dc8e5d01ee197c76f84351dca192c9b992df298614d422b8029096f023c04686b288af0f440448edf086a)) (q (ReplayFast.packedGroup 6 0x164c5c18b4f175a0e7c2be8405083e4012808d0112c4f1e5c3a783b12541581e44d958f887e563a808d0110f2e1d3cb035625940a0db454f5607a54220663c5881915fd40463a7851b2c0e164c3c8962117362e24306857d0be24044b11c39f14a558863c5878d0de6182ab03c7972c0e0e7c52656078f221e5c52683430e56587c93a8369107244443d588fd2c0e2e6c2e781630ee61a0ca7156078f1a52ec5ca85eb2c0d587e1948a98ac3b00343f6561b8d4e0a5ab0cc5dd27a1585e1f783daac2b05b422a85c8ac271a9c876561182de0dd4155560f8cca2e8ab06c44929dd582e2ee9432ac130e7c05a8e38ac0f45fcacb816315c9581657b872b17322c0c54e8b531762140416395832c0726ac44c4bd182c61c245e856018d6e231295bd063256d57fe0cf81a5010205c2afec20b299957ee25b819aa6f710fc30a937aabf3036405d55f784b60e7c159928897a30e7c5e855f596622d4c2718bb6abdf57bc53d42db82de47ba16cc2d905b557ce0b793b087231b4c1c88778abe31a94af455ef9532138c53e55ed8c2a1b94821551faa92547a17ec2fd0e49260630f8621220a26049fb55eb8b8206142e455e98a1e180c2e455e7a9de1a94ae055e58eca143c9d055e3806e00d418355e189c62d1aaefc60528f957765d2865d1759521e0a79486aabb105c37893e09e8b3d1476681af1c2d41de30a86e7043641da8d9c86322ce184c360955d2365576e2fe8b7cabb3184c3609529250d192610d8648abaf17cc8cc4947a1b2251aacfc75f2096567aa02c5fd2809574637595d0abab26e452481f70d8618b2ae9d5d30bfe17dc5a455d3973617d45aa55d18dd228ba04dc0770186026aae7d3b903c6554aae6c2c714cd572e0b79246ab93180c3c655c78c0a4342ae2c5eb247d570e54e928f15a54ac636892b0ab83180c3c4559fab3e236aadfc3e115f556f60b1952aab7754549f0556faade166a385c7410e1556e63778650ab6f058ca915549807200dc31e551faa3e5522adac72b07c24724ab9517d8a0245f2ad9cadd0b9a2bcaad8c061005156be2248498ab5b055c09255ab90c611b2ad4c6150dca10fc46249ab8c2a26aaad3c7d510e52c9e2e985cf164d435e86b95a58d521c92ac6c2c90e6256328f5c2d1235647aa86bc2d321ad568e3788650ab431cc43ac84ff2ad1567e3488715068d567622785c4ab1b13fcac6559b824e085419355998c4e0f92acbc5cf2515538e2e794e2a9cb539426a51eb85a247aa951c74d2545281e503865b1411565621c88c4ab27200c1105591816a0ab2ac7c6ed118956363a68680ab1701240258656ab13173cac3c5f52331561610d88d490e321c427446478db6198c39e8646ab07058ca9b55698c2a55a2ac0c025004e45daa83c4e32a0d1bde1f087350c2610ec2e686bb22ce218c462911b0dee11b27bcc5231ef155fe1c780ad26da43b29d2d3a5259155f643f88caaaf7185437288c4aaf3143c39252c98b9a4b22abbc02707de532a16dc2db005155d6349834aaac71cacab1557387c24972ab8c3f9093955be038867e8ce319c4a95556d906a16bcab5c68f228555a63a49142aacf0a9c8638646aacb228c3dc55638c2a1cf4a6853b985a64ee2ab0c5010dc2097c3af86bb2a5642f438687152ab1557e3778652aabb0954462555b81ee0492aacc75f1132227c8a191110d220d3aa95c5cd2a55555e3af8163217b173421d90bcaaab3df46ff81c91d814ee613193b8aaa71a743588298aaa34c1c0d0554f806e00cc148554d82e203dc0d2554b8156029405c554987ea18f2aa3c3f524cd55160128170aa8704140b855278b9a549a947c741251d550607080aea17b42f4a95553f9e9a3c1c0df8eb0aa7b1b24462553b9bde3acc0e48f589c6303f4a734dfb9bf63af40e48f7a891b12340d981af1c6154e61028290a49f0de492755378a0217d421f85b097bb06dc6e1490d921a43541b04bc797ba2f1c32e8bd297af19945eb553588fe12443595533904e0c42a98c6150e96086c31a55278e6a0f84a93952b8a0254aaa97c2c523f954b68b38863236554ae21d85aeaa471734a9155298fe622a2a93d3a90c59549634b86a50925548e39a86b70cca14041f0843b0c524ea42d755218cde194a770c1a501c24692717ce2f1eae06bc77050558d9a18dc82a8638aa3f080c014551d87ea532a1e9c3d307e9546e43b84e8aa3318e431d83d10d9a0fd2a70c43329c1545e0ac8124aa2b012c20a8028aa1b091411554ff858a5342a75c65b17b5482635386ab0d6248225e2c6631789538e28085ae91e723cc35885c4a9b71c8c1a985c6a9af4f7c33e8636a9ab127424c803921a553463ae850111b5533633e8638a0ab080c82a54cb8c7a4f7c10554bf91761922a4bc25f0592525610d948f861e0a9ca45c8151055521e07a8138a8f70b240b1850320ce49fa86bc72305aa435c2e45477a8b24fdc2e185c50a2e115401454598a2a114c2e05433889202b49fac6d509354f76014804b25e14ee60ff81eea7630b448f7539f88a611549fb8029022e067a9ccc2650525462e10d918b26d54dee12f86e726ef1d7ca195373a0761a9c72e510f8436443c9b8c65d10614c1636a93db260a0a5a44bc43b0ba2225a99ec36726794426369910891571adc32d88ab26d54dbe3a5821b221e4dae32d8830a447) (q (ReplayFast.packedGroup 6 0x1b44808837702c205bc5cd95230efd555e34f8778a9f701b41605109aa9255dca7d437d8eb61b4480883770e821cac1be95570a021e54884906f21d22a645d292c7165a0b14aec55578da2404487bc3770f2a43dc2ef8b9486fb1b441be9010a7970db41b88cfb279553ee8ef958b00514dc695785aaa44b10441ed51df8d9a5524afe957700ca00a2808cd1120222efa688c79129f50bc617888f6959b166c2ba48b7874a49ca368c6d10bb61cac68888b72b6e2b5488b8acd0e7a58ec56485010f1a1e2c50e85eb0d2e0e7c9de89a72b991b4668891c70da1239e31b94c324491b4645b82c90e8256dc39593712aae1b445d58b7f222e15f45d1942b2ac6239c3a946d1aaae4dc428088b705921d04adb875f1a221cac30994d10fe6239c45486d1222e46ec3a0872b23be1994ab98b210afa1d4a368c50105921cac3af87410c261fcc454838d0da1555e9b887412b6e22dc395955717561e342f59428aaaf4dc428088b705921cac3af87410c261fcc454859d2b6e34441c686d1222e52ec3bd878d0f16172c2f386970db2269caab46d1977255cc3685371ab6e34441c6963f2c762e6c5c891170ef62e4c2f38b252ae622a44539371148958fe1c69205172956de2ed963d0f2a1cac45b873b2c7656dc5ca563d8f2a2b3ab1dd2071a21477e5d28b2d23be2eb2b1ac21b106a58c68a3830e96fb140427f8b7ca9ff4da44ee48eb82c62d2245bcd110bb61cac55987412562445c57e8aff0cc622dc577857d144620c445d88eb0ea522de88b8afd0c2a1e04ae48af30f16288c34b8831134e22dca7f91b2ac5b2acc1d38a22a5634ac45824d119a2258bc2ed962b073229441cc94bf8f2e2932979c39914a54a7e9c2813e910b52fc44250698e82086c1874d11ac5e58b48348d11253d41a668890109fbb086c05a8e109a2358c43af85db0e56445cae48d111fba2b4c5d88b8725e613fc46d96349fbb1d3c28d95c90b26445c688875f0e56587c3a08797175a2e0c27f857d0fe622a443c906913fe0e247ee83690ee22a6480785270bba0f74596926723be2e92834c75f04b60dac834561f8bb6587ab1cc16124a958de12f9004ac67086c3d656318bb60b2456985db0592587ab16d62d2c622bdcb198b99253e445c5d895632c6b22dc5db866310622942b19c7970f222ee43a0872b222e2e542808bad0c2a18d410d8a4c9a231d3c28d85930c2a34442be8b80ac6358b4164962f96061e5c57f562d8bb658ae569961f8f2e2b3aa0fd41f069d575616f835caa7b1d7c12d84392a79477e39591deab6f17dca14559f8436191aa14c39b05921d7c2808163257a16c4347c6930d1e419c47653cb8e1623c295ec39b0592058caac46458cc61912958c79515fd46ce53988fb153d0df61be90a30d3e4f2a830c39f11c5202e35b82b32576202c8ce4825858e096c0fb834d28520bd240cc3a310324da4343906690330e8c2fe959f12061e122edc5db0f2a20942ed873b0eb6206439591b30a024ac43098623257a172c2f3961f20c20f8436095b715fd4aae2fb91dd25b9418656e92ab02c228ac2fb92dd20c216aaadbd3b5255653dc12a81612a5642f444d86eb22ce575295ec819104a0e3487b8afea5630e3495885e720de2bec59492ab02c22924a9585f70f56242496e52b1aa022e928d9c825172a584457f48258bb61e54b1592b10a0220641c685db0e761d6c395962d0b96179c19495b7174a184c5968a99104a10ec16389ff108e1b4c95e91b2ac5b58ac958850110320e342ed872b2a022e941948a99104a4d144ff482586ce2092b15d207103158a61c9877cac4f1af435d89dcab6f471c40c5583a286559644c85a8a563176c92ec795172934ee3ad86150dc64eb2412c2c70e761d6c30981f70e322094177477fa0de2eaa368d1bf1665176eadb8997133620641c6874f0a36176c58282d729ee584495593b5140a2e6c529816104aa1a7c3ae91ab0efa2ee42c98b890c1a179c35e86e10afa17c45998d3b2179176eadb8819071a1cac3af8bb90da2177ca808bab0c26176c5c484ff0e7e0ca454f82c70fe622a4ab9877f1665176eadb881917720e3436885df2a022eac35b86130ebe414c5aa86df14a6097c2ed8b3308725594ab95253a0c622a2368d5b71736058c40c8bb9071a1cacac18a53073e558459992b10bce11143688a9f2a020b1c5d592810cca1adc41b91672576497450283dd24a5560e5cd8b552b06227c8888a5325020ca41638a9eab6f20641c683b111f61e2c3c6906f0ef61a5c37985eb0b96177c2f389a72b6e1e2c37986d9222e555c3c655b795fe2bcc57d8ae515ba14048c793a92ae5555e3a786770bd6589caab95b70a021d7c3958163073e16acab0889914f62cac16389aaab6f2924adb8a2aaaaf29345d68ba5165a097c30a86c12aad589e2798b9517262d245228b250cc60e7c271900caad70e4c3bd53bd82c61d7c9409559106a55ac2d85033a77a1a94a774819903240cc94fd4fb177d40ce40c83b10f161e3488b8bb70db21bcc2f58bb10cc62d4c94f95c9170e13fc2be9032a53f206494f8b032c0b0dd49b9529f90320ec43c586f3222e0ca41a196049033589c40c50118f2e4a7a802c6ed0872231a40cd0110f2e1e4480288192c222c12802d0110f2e401494f50699a2241a2802c74f0a365724ae39117149a) (ReplayFast.packedGroup 6 0x196c5e5427184e211caa09d4130cd9598e46093a9259d59862ee9052acbf113c30285c0acbb0fb4b0544c189821acab2dc53f0316150ab2cc3b12c41595e05581a0acab162c3055653896e550ab28d2cb2661593e0438170ac9b02d46e9564b83da0b82b24c5070b1615cab23c86b096959168528124ac8700e402280db0c9959062b18724ac7f07dc7cd563d85be0d8ab1dd11b07c24e92b1ac6d504ca0dfc46880ad07e60804631849aac670dc41b681f726974d2c47b562f82de4142afec3dd021215128abd157289917b62f68a8e87270e4c875530b871e048c93395fd24fa0fc4985562b81de4c5ab0fc43b1189584e85f93e70ca54a1e39a9286ab3310bcacc55778d9a55da87bc74521ed1dfe3b2877ea4c3177493052cf8e6a4b3a88dc73522354aee36192baa59b0114966527183ce49c2afec6cf071e048c9338209053249f41f880a30fbd45c636192bb03ee45c2af8c71326ed57162f2925eab87052498b559f8cba2f2289ed175227a567aae0c2c92c6a45d2adac25f217645d2ad9c5d32b19565628085cf1195561e2879618aae71b1cafe556da12e5462ab1c39b069d552636595489143553c3b285dd114154f634e863ca1431d8c392857921420554a91d385026d232e1cd88caa2eb0b248ba54bf84be0d1aa19c3d107ed4a0e82590d9250550a63ea9330a5074a0c2d8541f8d8a56529dbc6130d824afa96bc6a509354afe3af86eb04be2312948c729059207dc9b4836726b115f62be8d10a3bb47743c2525d87ba15122bec7952a0a15f45b7525ba222242c41c87ab0a0617bc3c2868b0b61487e3c88b72a3bf54f441b51b3882e15e287bc6e90bf21e123d7c06f00da0d02140c7af050143a607b9516a14722ec418506985664afa802c0a508961262636c265276d1cae0a7813a8bb702d42ff8e3c80d301a41c68c6c80d3176c2be8069072e1cac63690a3159246fc55c906915aa23ec5598a1d02c64012851d20518d941a62ed857d2c794016ab08ace98db176c2be962a984f57c4ae04b7d84be580a3bfc61d2af11c2e164834e8afb01a42be83af06ea2df4613877f00d215f41d78c2713362df44cb88ab17362ee48748b330a021d741a1872b0c2655cca9188a902c21c2c96b91b2984f1d046138c6d200a1e549558b2ca00b1e545264c6d96fa43a42be4c2796fa43dc2be4b7d8afa01a41d79010935707dc50148818f262e52263c017098d15f64d585010afa22041c6874100d20e5c395877b0b96232a4d5c57d05921d7c440838d237e41bc3a0872b184e26ac5c88b25172a291430986c12ae6097c45487f3200a584c5be4c2791020e343bd85df24ba2e6a2bec881071a46fc8378afb15ba26ac57995b30a022bfc3ca95732b6a2c14454857d112a2bbcac3915315c926ae9038881910258bc8088c27059214043ae87410e5629449409429106a17ac4d5923f1761309e03485010e820e5c39585cf11970b243ae8163257a55b4a0f48818e8201a41cb872b0e9e146cb17875f0592404490f88cb17322944598825f20d2164c5c384ff0afa04bcae38b53016a17ec948888111b6309c4698c6ca0d3180c8a9923f16a62edc5d886bb2145232eab1879700d20b243af8741072e176c395874f0a36477c83489ff165a2e0c2e984ff0afa56341b48a992b862e9430983e1119621fc92d53cb86d22852834c2c900d20e5c39586c706d6096c1a39603106a174c8a3888314562c8483492912b8a2caa8efc7970ebe180c8a9923f297e2cb45a78bad04be477a90fd0112c5e0b243af87410bb61cac3a7851b28662e6452884490bba53bc2c98b8709fe15f409793cb24aa1efc28b85eb027e487c9485433a866558ab09d153169150ce3cb90112c5e1d7c3a085db0e561d3c28d84490bba53bc2c994bf28662e0c4ff928d025e13fc2be88352796220c3df85eb2521580e8858346abfb0dac946910ba2161dcaaecc99b0f22264aae6c5f128514d161c485df2689570e81e954724ce009c1e892f123d9565e2e98b20a8671d3c28d84490bba53bc2c9943300721b543a080690bb61cac5268987170613fc2be812f27961efc3c390709143584c45053dd84be26e29e5c2c902c2439c4668c6d20cd1b46131805086fb545432b40698bb61b44034837d15a623ecb1e8ad49157177c913437dac3e01a636883750da222ac1be88fb00d24f2c5cc85010eba2c8c16187410e56445c5d88a510c2a086c1d2863480d30df43c686d11156417c0b5875927960df4591816105be1c84161924f27c623ec39585eb00d21e5cab18bad0a02580cacb44c780c60492034c5db0dde4bc4034860b098e104c3d490cd27ba25f44a989752a462612034c5db0e9e56ec035806906814f2e36888ab02de417a8efc6c5214544261d290a38c2a58ca455c6d106fa23ec2ed872b0a36428cae688ab2296558c96a91170f1a1d7428081610bd616ac9e5889917621854ae148aba1461b449f1837d0e9e22ac884816702d6445c8ef51098d9a4f8c1af835d0d4e09ac16f91089157573485186d106fa23ec3959563297e445c3c693cb14062ea45db8a9d176207dc45553cb8a021d7439587970b9e2a644ff812d27955736368837d2b6f05bc96a50a38da2428c353878b06f952fea5f8a50aac72e643cb8b9486fb0df4368901106ee2ee48df8b332ac6555c1af556386fa))))) (q (q (q (ReplayFast.packedGroup 6 0x17e6095837505564df43048a9b05a20d8435385f927c11c3e126820c8bf317e4095837505562b443048a9b05a2262c4c78a5b170a04bc2fe8a4f0dd6366c4828883228e1d1c14e83ff0aba1c5c1884609949e1bac2fc8d9b120e20548b3825d14023a145d392bb0cb23974527829d04ba28043298bb50de241a45a845f99d0a1e04095837505564df44c7898b06ba0d7c16f82d10d4e09ac9f08029153611ccadd841317762e145a885f90e1e22ac3044e8582560dd4155825d131e262c742835d05a239e2742c3752d2a41bc5dd4e79a6fa0d741af82df0d3e1a9c13594cb27c20f440144e5d82560dd4155937d1b3b0914114426985ba09a41b14d9b82560eb456890db20d62d442fe85f7170a41445cb412b825605bc5cb4d878c0a2d426afce271ea226360d78ed68c6b3b2c0d78e148a0b10fc5a84383975e08c4939412b8a0a2cbc12e8383177a23ec5dd83af131e262c0b3816b06ea4f8c01490d3131a04ac0498d5f02f205fc31a898f13160ebc1ba93e321a600a412e82d1248a0c1c34f8337041a0fbc82a849721120f226afc09327c60a7412e8a011fbe0db413e827915363e647e392450492083434f83ef093526369f1825d131e262c2e5967121ca0fb42a281230c6b55dc239412b86ea059c47d8bbb075e0a7412e8a010c6a0db454d812b1b3e05d4aa58f631c760ce419481af026e3bb2095c2d1131e262c0b3816b06ea4f8c014829d04ba060c0bf85e31abe0c1c19b833906520834568813707de35a46cd859b025645646ce46359fbe060c6ca450587062ef447d8bbb075e167414e825d14021d9c4c7898b08b217440b3816b06ea433c28286352a8205d40c180af25f63f1c7b18fdf00da38ec13a81b7035e0db47cc90131dda2a6c17c94e88a0b0e0c5de83af11f62eec2e88375053a097450085051fbe0db454d88d7a5a24912282c25d140202541c18bbd075e167447d8bbb0ba20dd49f1898b131e059c0b590cf087611643ae8161053a05e40bf85e90a36439446b8f511d0a05240eb87e90fa6045408883710a0a42d246bc25d14021b1c14e836d04e609e454d82d1274641f45278ad120ee2eba31ac3af06ea4f8c47d8bbb053a0974500898f1316367c6ca85e906da439454d82d1274641f4527823115a22ebc10d8d86870717dc1c1969a88e72e9c9f1829d04ba280454d821106da07dc7c6438382c20e0c3bd83830eba0a7412e8a01131a26242e585e72516179431a8b2f11362dc442f86c920de2e9c39a83e12cc609c437b84728e1f0b8c14e825d14022e9c108963e8c6b225447f85ad0b561a2c1e5c70f0f090e4637290c2870317ac3c6429d853a2ef41d58a4e853b0e5c14e838115a20e94527438186ea4eba14ec6a7149e0e9481d8ad084bb39745d3825d17760e048374261853a410212ed4f72d320dfc1c88a9b15a20b1439987591cba2e9c3678265131e262c4c68989075e2c8c82f93e305be05ac0b78029172e2ed41e59697175e235c30a874b0db6293c1d2821b1f66060c0bc817f052e361c7a08e79055e032c0a4948f0c6a075c130825d0a0a58727d9d05f02de2e5c72e8ba7131e262c7d985d12ce258d45975697875e4f8c37787a907ae4bc272ec37f1cba2eecb4b8b971316263c4554e5d9cba5a66b4c8bbcad2f53dc5688e5d177a1d1cb4b8b2f149e4aac5b895c52d372eecb4cc79317693976b4b8b2f04ca397456883af11f60d7c5dd8161176a05bc5cb843b0ba25a6c2d6889b222e22ecb4c569b8bd617d4a3ed47d16a15a5e31180ad0722099498293e3237e5a5ab4cca4f26d62eba1c8d24f07225a5e5dd9695a55a0ebc5de5693810200a2945c5cb251616b45b8843b0bc22cbaabcc7652af141261d185ff0f09168652785a10dda2d448a9966d0a062e122d0ca4f04be5a342e5886b102a1c5c38984fd0ebe231421b85a1172e59b42e394ef0b822d440b08b850bd64a2405a90490aaa12cc3808bb4ad230ca454d568f8bd64b7452753c185921d6438c91112d1a0d1a3dcc6e5080a18543dc90411172219c9e08900ad1b0e7c527568b8d9a19fa76dc2031db55a2622a84492a3d3b6e76d88df0ca555b637795b92ada194a7f2c3b10f193a2674485251fc92f4e88b8bd2aceb1d7cb3a56878a06058c2d847e58fca16c2b3ac5f502c610fcb3a883711364a0438b85b08fc3058c21f81cf0fc2436482585b10e2e43fa3f2c89f0fca074aac4c7592b1158de3af9636ad0b079413656838926066424b5681866e08a2906c73f241959fe0348b74acfb15f4561567b8506033413f5679a02606d472956778bea5732138c69304e14b8e8d9841712924b8c09a90e2ab37566c2ae567584be563ab39d15316a159c62e78b70acdf17c45c255cda2fe173c8ed5559aab216c2a09c74d2b994e963a3878490f714041f085cd0a511c463ad86e90872231441b89070e220d1a239c43b0b9a140436083e10eb6184cb3188c122fa226c44c916710c6231443d911b08e611b43718529047a10cc067814b282542e61f093a5259d2216442855ca0cf1d6c1649067217159961d783b11602293cb328ad08553095c15982a8acdb571c5cb5607825e2e12ac4d6072b1159ae0979048acd317c48dc56678ba6446c8b28772aa1f0f8488d86fb2a1d59960b188cc91bf093433f464f8bde193c46f4a398dbe1b8451c4bcb8cc6) (ReplayFast.packedGroup 6 0x2c044c7898b0b8a171c2f584fd0a12145c2878b71170a17e4500825d15a204fc097874d0aba0f5454d83692d325634ae385d316a22cbc20286d5175e1bbc83843d587022e5c2848b710a2a145c1ea838f2a8e2cbc72e91510ba63bda12ed6910bf228043bf825c8bf30e045cb85c70a122dc4398850f09fa17143bf826f0ab617e454d871115a11dfe095968d16011c465c2812b16020b1c1c08b970ebe4da441a91112ad2242c5d787112b8e39e45de471187022e5ca7e86e58dde18261d8878a85b30b6439245f9970a04ac580855b15360b1c500836b04b60e6c886812f0e9a46122adcf4114021b1c0958b0106d6096c1c08b970db2221c4c78711170a1b9427e850916e217e43048fb30b8a53c42f5832915a204bcab9874d0efe156c62f8521031230ca304ca0102562c041b5825b0d8e1c4437284fd170a3d045d386130c121dfe0958b0106d6096c3bf45f9940204ac580836b04b61b1c38886e509fa2e147a085f9174e184c1948ad10eff1d349e0471187022e5c0958b01131e262c2879053214e49542e38b510bd6180c597845308aa2ef43ef83a30efe1c4430a8bae8bf33d040958b0114020dac1c08b970dca14245b885f9165e174c1c2819f0342521c97d8e2e8bf304ac580836b0dca0e045cb898f1f6617142f585f9014a0e140d045f987022e5c28a851709fa2e140958b0106d6096c4c7898b0052080c2fc86cd2d3218f4ae39221102e2b4409f812f0e9a4f041c28c5e902f0e045cb95c716a21b644438a4f017e02d440b8baf0e9210142ae8de1034e37d240bc6ef25c117e64c7898b07022e5c28b85150052080c2848b710e461b1c0958b0106d6096c3af8b2f2a3e174c34f8bb52ae647640f7881715a223c411385f92a062eba7d9c5150a2e142434e96888dcb0e045cb910502562c0412d898f131649542e185c7165e113c229845516a218443ef93a320fa2b445d7910d0c2a1b948ef4f4187022e5c8828765131e262c399873115362dc49c98509024652942e3854508a611543ef909f26be42b492c819c8a0b1d2cae043819e822dc41c08bbb0db21eac0958b012b7a14127a0c3812a0a2eea6c3c50124751f2e8dd8bba8b43184cb004505a3762cba255c0a509350e060958b01070212ac54d8a4f073e4ab47428bbc870304ac580816302562c041c08ad1059228045da96990d8e0dac12d850521a248fc5a88baf26f6293a282c12b16020b241a68835228e1b643d585eb0a0a2d443038b8507364a8a282c43f0dbe57c42d8438194025a64363812b16020dac12d86d90f560ec41c0832915360b1c3e5834d106e16843c6878b0bd61bcc28285b08f9704ac0b18b0087035a641d8812b16020dac12d81630db21eac0958b0107020d3438b85af0b5610fc2f5947c87030e0438446838e261c1c38687150d0112ae36c87ab02562c041ea8163165e10ec2e884ab0b5a17dc5de44ab8ba210ec36c87ab02562c040b185ad0bd617d48688b5087ab0e3c8df8bbb1316263c3e580ad2d32293c3418b972c1611242ee94ef1b0e2dc41fc84ab07aa58e26c3c123272649640d24683871e46fc5dd898b131e1f2c5d386bf0c2604ac580967502c62d44222838f237e2eec05686d5131e262c3418b710bc6048c24c81a509e207648c4953900e51a0eb4c898b131e1f2c5d386bf0c2604ac5808a4f04be1b643d584ab2c162e5c28085cf0b565624b39966e8957262c4c787cb0a364fb45d3872f0d7e04ac5808a4f073e097c3af83f929ea009c1ea93a315a24bc416488cd175e20d4ad0874b04362e14aca84ab2142361c5cb4475ac6e293a237c4750d0611ba33dc61d0c3619ea742c12b16021ccc93a883711760974568881504be0b1c5da82a7175e1bbc91f85eb24462d448a9966d170a1d3428193bc84bb0e24171825d2d3139e63a2968e84bb0ec412e4e5d931e262c1ee9267174e0f8459786d5015a126cae790d29b370f741f09267174d296e2fe8b5120a62e1245ec8f922ce4aea416c36b1db1205e3c98bbc8db304ac5808a5b1776366c1b48a9b0c1204ac5808a4f04be296c5dd92ad177a5a3436c8bb5117a20b440b8839054e2ebc88b923f2cca2e5c30192a317090a9e370883104361bf41534d9b949e1b6441c812b16025a34a5f4a5b82562c0452d825b13ea280252dcbb514b62ef436e812b16021d7c1c691bb20de2cbc5d386bb0c261eec21d9205172d296e5da812b16021d7c1c691bb20de2cbc5d386bb0c2617e4527825f0dc21eea2fcc43b087217e236cc12b16020b1c54d82c90c130ca456845f9acda2d421ebc65707ae10621c1c39922ea086c8b782a68577180cac3425d82562c0412e8a01149e097c54d878b0de62d441c182af05762eec93a883708e7205494443838f161a9c34b8a4f02562c041e4821f052e07c414e8bbb031e1dea14ec2c724ea0da4399935884bb2a6c0958b0126d220dc40a8bb50f16293c36c86f305662d4405a91b48257263c4c5825d14020a74095837526fa0aac5278ad10bf22ef41d788fb06ba2eec1688473153639e41b683828bf30974500812b06ea293c1558ad1053a1bac2fc8baf0436296c168860906b9296e095837505562b4454d82c5149e17e45d7821b0e8e0a74b188a5a8c13366c48388150c11296e0958375149e0aac56885f9175e086c14e825d1402204c304c8d51769)) (q (ReplayFast.packedGroup 6 0x333c34c86ab0c3a500c65f829304ea28244e7821b1379281e8ae8a0d1f661aac30d86990c3a281c52a8aad22622f5456c833b0436500c656829315552ab652a8a0722ba283435587210c3a0abc1de835b17aa2b645878aa78e961b9c1cc9496940f29545e2833b154e188430d833d041e1a648ae8779155a281c1de86210676186c19e820f141a3ecc6624a078d561a641498a0722e20db4669515d941a3ecc1db83c1214245cc8ae8ccea2e728347d983b70c361884898833d0676083c66251718566281a52ac61b0c3a296452f865b14a945665068fb321421d5c8988ccf22b20f041db915d99ca345c14f8a52a2b342843ab86990ef22e128abd46318a1430e8618d26a16b42d464f5131978a186c30e81292b3e2f52698d131086a10cc6985131a5d6350286fc429084e350286bc61b0c3e503a861cd370c86332a85acc8f0c8632aa856c42f086a3472838cbd921613ece30e862104613a2e68c8627196d2ab630d861d155937865898caa97931cd48384adb9d163372555cbc91bc22aaa55bc6ab0e423eca536cadb14da0da455b50a78c36429a850d0a10c3a28343108253045a42b419d941d198b2834390861b0c3a2ecc5d58a5315aa2a7c10d8cc5195a0e640fb8b0516462812856d0a10cb22834355861b0d320cec1de83b7283a1de41498bab15aa2a7c5df8a05058a1cdc1b69170a14f18748f850a18c3a186c33b5089901e0a0a83bd2bb24a64da265cc2510cf5092630d862104912abe65c8bed08ca32d253ccbf908ce346a507cc9104ea325a4e3c9c7141e2aba4e3c9c706da0dac53c507397ea33b42328cf4a0e31afcb335055a2ba2efa81dcbeb192209dc64650378c42187c03395b0a027315460681af18e93fde63c8c7b04ee2fa27f3c24321b93ecea8583609e8332cc669827717e93bde1ee85429db712141fb4bcf8c3a187c2b4841c979b14eca7a4b13a84e3232588c18702e6469a556d4eb179d29861598a60941b283434c8329155a29745574aad97720cc45e2861d0c3619dc1948a0d155a0e24a018cbf0c360e345074aad8c3a186c198867717722f141949403197e283435586992192341c13d8aad0ef2283e5e781f7141d2ab668386ab0d3227d41498299136a2c4c1de93ff1a2e0d146454a0d97721aac30d861d06620ca433b8bc5155a28348648d0706d21e5c5884a0d97720cc41948aad0c3a186c33b8bc5280632fc1c48bcd03ee1e5c5064aa78c3618745534bcd9772186c1988bcc89571aa434c84aa9c5f188430f8e2e954f2a8c32d8aa6979b1e5c5e642ef858e0da41774e8b987e148c66b4e858d3206340c7877c9cf3063c2494e5d848e43725e2c61d178938be9fb9104940f186c30e8a0697b305f408c8193234d2f165e286650cb62f625e2c61b0c3a2f145e642898c3618841448249849208326fad42f1a8d37860fb8a0a9b370b1c39b825b03ee4674619d18105dd30ae65e86271a3d2ef664e8bf91906032c0a491569777001496f4bb581fa517a5d7d431199d2e9e93284f8972f59fc094480b84ae202a45fd5e3117d2ab63cb8aac970b40445de4b71a02204a25a8c069243d2cbe034812896031b3c337863885e30bc43b94ad18b161d5a566c50f27a12a6e2878a008883113c2204a5b8dde562a527cb830bde2e52500c047009615e24c7d5210d9e19bc86f498b8cde55b24c4c61f0835221e1d192dd209a43fa436c0f52469219609b8acc902f0dd481b42ada206522c15647e3859259aa3e5c15325891eb67f38e8b0a463fda3bfc90510420b1c1b392948e2355d483946e58bc6069236cc1ff1db50e0e37383828bf32254389918e8b77093c160455b835238f223ac5090bb2597a220c6f309bd10f62f7850324b64a0c1a789030d1a1e121c8c2c70e66580a1c0c7450bfa1e1210cc12f226107463a48390839f1d94ad285c882571d94287860321ae57a2094c381172e04ac580877f02522eec2ef925f241628045d386c3039e07445978219058e1cdc9b481f7106e20d48b38821250e18b417a8b7107ba04248b9421987022e5c0948bbb0bbe55ac54d41d182521f2a0e7c3650ef504a61c08b970252177459785d916e2172c3bf812b1602073c5a8821906d2074454d42198d8a1cc40958b010ee61a0c23a88f083a31b1436c886502562c041b58a011b36541c5da41cfad320e04b364129ad32293c0e881610efe0e045cb86d90fc659b45a880b52bce2e142fd81d307022e5cb368b5102562c0452786d90fc607440b095e7170a17ec0e786ed016a156c568825f0efe086441b8815117604a4156421982562c0493a969082531bb405a812b1602097c3bf86d910da2624944823701a21b945d784051202086425a84b3088210f421981288ab704ac580825f0efe0e045cb86d90fc6233441b9111102a242c2ad8bbd2cda2d4405a86ed055a086c5d7923f0bd6180cb0381d28ab70e045cb86eb21b6296c83543d58e861e1212ec5bd0f1107463bf8381172e1b643f1812b1602263c4c5825d0892113c5978b5107aa2a6c2ad8a4f08a611543ef838f0d8a113c3af825f016a02fc2fc87ad042a4ee4a3b939f005217ac2dd81d5022e041c09381d08bf330ac3b88c1887ab0e045cb825d089e2d443bf812b16020f545009369106e2054527906917690f563bf96991d0a293a12ec77f07022e5c36c88870256) (q (ReplayFast.packedGroup 6 0x44ec2008c1d00ee025c13782490fba32d2200c4210802002c73c8cb5078e32740a4932b0fbb09f48ae4421819645ca200c2e3280632d4175915c87b3108464e800b2276320c1ec8bf908020f1c66b4401819a1004a25442199060f645fc800b22760524a268d090802108467643d999061f741ec4d1ba15a345a5dec041231e3ecc66347dd8fba335c5de90a11a1303c400587d3021e0b8c175940319692ef60ad830b01c600cc00587f70286319c8439135198e092c65a818d19da09d40fc47dd861600cc078800b0fa6093c3ee810f028644d463347dd8c42186c8938cb505d64282210c3c119ad0f6664e8c8307b206a460e43d9993a320c1859419035a3482185c00b0fee00b40988cc700820f641858cd7046e1f7464e81491a120a8460e94531a361f740988cc70616335c11b8041084200b45fc84011779346e1858cd70262331c016804100161fdc1ec82370fba32740a48d1b084234241508c1d0e021ed443991e5093e13b2684cd1b0e0210848f047dd8616335c0988cc7077e342414f87dc9037119c04e47dd99ae346c3808a4c8803186c310826f04ee4bfc65a430b80161fdc0988cc707b244ec1858c1d10362fe403b8401193a025c13782490fba32d2200c30b183a06d4200481b8782188430d9127196a04c4663800b0fee1f4c67682eb03f209bc40d8081190603c4087814922e5206e35486992a82124c0c1818f1906327407890708617002c3fb8131198e0f643e980451cf232d41858c9d0292206c019807f219e03b48c08ced05d6043a8c0c6a90d320a340cc849325f5206e0988cc700161fdc1ec8e79196a2fe440d915d878233b273cc045049e002c89d861b0c4200dca01820d224e0b8c1378bf92656512c0a18c83176a319a185c00b0fee04c46638cb506162fe43eec7dd19da206e13e81f88fbb2fe400587f70262331c1ec913b02ee06446418d1f14f252f2185c18d1cf20c2c67643d99a36186c31080d50192033c0698cd7183a2fe464e818d224e39e46768cb5061709bc0fc400b801604c612290dc801700b466380410016319c0a1915d1a2e1ec409883d91a3504c6663800b18ce050c8ae802d0082345c3d8813117f20334065830a87b30354069830ba2e6335a098c033198e002c633814322ba00b402087dd1a2e1ec4084871f0e421c6c30e81311a3a508c1ec8d1926820c2c68483bd19ae03440638c9d183a011403f8175288104c6663800b18ce050c8ae802d00821f7468b87b102121c7c0af81310a9216549ae8544826303bc0a18131061634241de881b19ad345e633861d0c3e108468b91711a4610a468c841b097612fc69081c9183945c612987550cf5345e390871b0c3a347421394231a2d108630d861d0842346a005c00b1a1245c41de8cd69037034440d5171a2e2030406680c717f2514460e5171998e08dc0058d09008200b48b891810f6145c630d861d215a45c28c0c14910370efc64e4421886250fc8c08d1c88030ef4684400b872e002c15c83ab13790ae6350878a8017331c40d842119ae08dc0058d1b01aa1c0415c400b998e1a841cb81530802186c30e878b137a1e0c6909171215a200442a861f2632346432192b50016102c2a4813c88430e5c350842122b31e2c4de4421872e331c40087e90d561c8430e861f0f0634841e383c1193a0d6c0a4915d22b2429c98c84211a45456668d878f81a6075a210cd190c86088c1ce8afc8803331c3508401063a34243c7831d1a120c24400871f0e421c6c30d861d084205240a58c9d1a3a4ccca3a8d19003a456469191818eaa524a8acd32927063072210c31d1a120c24400802d0c3618848ac915d23b2348c85691b523be077c65a80372806092c1068301249e33b42108c1d018e030c8c04421808e187430f8bb519060d1457e86431a32133c2b78420a3bf4e1c1108c1d0c8602f42678d18a3b3456418e8d0902a6011c184880104a6476465a81df270e3074a4e80b8a3b3094c01b8072a3032fe48938cd6a2bb015411b918119ad456630d861d22b208e48b8515981820c7468483090082200430d861d0f6242b4691949328ba1d5465a8d1d03be10c49c38d1b01ba3072200c309198e010440087dd005a1c8438d861d18ce0c9c0a180ef026215241de8cd7046e47646909159018245741ec87b1183a3464150840125d945668ac83bf183a06bc64e515d8e421c6c30e80c101ba0f648ae87b0a2b30efc64e80d1034e1ec464180891a3651a48ac51d98a92187430f8557083a34628dac04104721ec28c7c041007e331c18f8c66a3031fa40eb9173878e32728b8d1f11a45457668d9159884a3462856d0ad08522f3c68c51318c86348a850c18d19d939e635486991cf24bea838c149021d345e1ec8d188f1f34843c787831379331606280d118292c4601a8b10995b00d48384bc586623eca556c65d02512aae0d78c0c94ab2954536c1a70352302a52ec69914b9090e30e8621048608b252acc570376303a506c0350c42187c04380f7005128261648a0784b6580a4e7cc5b18e6190c63449c78c3a186c8d149bd941a3ecc85086ab0e42186c34c915902be45743bc8a07199e341c4de83bd06b6345c4e7944914da32fc18589c718e6513c0239188939f457434c8779139d26f68ae86990ef226f44e7c33b170926f68508a0719ca45746838a0d1f66) (ReplayFast.packedGroup 6 0x39451a90c319960a945194a358072421a518cd0f1a6e186c30e8cdb054628c4519865b14691f3e3508bae864b1f3c30d861f07ee1164a6e87bd0f9244a43508325175f0e5c1d59158864b0c941e383bf19a90c963e7861b0c3e0fdc22c94dd0f7a1f24894913b018600ac01e80b10c3a188415182a1064a54345d74325a9ea146c5e290d700721c7c30e8621085208fc3d883250212320c2a083c30346310ca868c5a988744d4196946e864b2f1401c861d0c42331c64e8047234e03d461e8c43064a08c264ed4f5178a00e464e8bcd0232469c0248ccd028e316a663c173193b1874310950d18791f3e5e2803d0072301c21483c717e2031c11f87cf193a44d40a880fd065a04da64ed4f50a362f145f3817317ca320e0a1962a8f9f2f1401c8be90f9e06ec5f347cf97d201f406380e7226a0544843824b17de2fb415081df016e4ad440287ce881b186c30e861f1942435c5e294f507ee2fac22c802b00ee030c04c87c10f7a1f2405b840d1cba323c15091a3192110363ea88450a3632ac5378ca3179a30e49988c57081a31fe18f8fb2881b32ac21483ff216a323c20682a50a92446464c4a6f8852200c38f857b0a8250e4646823d08fa315c07a886d29ce0c2418f8c992652323a475c00b11d629bc6528c798c36187c1fc8c458bc60fda537c8eb14de002a294c4ff0a5129be35483ff0d4202c427084d90c36187c5378a8187ee319c2f194f494df1aa435587210c3618840ba818f1d0a06340c3836119fa3134849923d2602186c3108211138232f2475c6a907fe1a8405884e109b2109400586ab0e42186c31085cb11d6311463381751d0a06340c3836118fe30dc849923d29ea4c0c1088c7913830bac5378a8106d62702633c6a90c361a6430f849907ed311663a8c4501922fac03b846710e20262622c5cb0d521a8405884e109b21a640c0877d16a606043b88c96983b159c30548eb8b961c7c35481610b8e0ffc35080b109c213643558721038230741b2836111d62b9260ecc1d07860edc64c4c1d992e0efc6744bf981621a84354861d215e430426d856f14a92f1630d861f1db52c4669a84a51a5529e60a892c48803011c07e8400814332ac0508ca28fbb12a42568d2681431d5c3a881288017002c62287dd1cf215240508d1d14f215bc68c8427162205fc0cb818b032a320c6768c9d17f2053466b944d0f8245045de4b118016311453c80f5029e39e40508333006a1c7c68f853f1c5e44c253cce7901420ccc354871f0d32319c85090ad1a3e14fc8ec877d2296508c24943338e3e011c0258574814339e43ee856718ce41c40508049198e019473c87dd0ace319c8508d1f282234640058c450d521c7c30e81730b8e45cc4c1858b0c8619ec69140a19cf21f742b38c672142347c0058c45006a02840918119219e12ac1998c9d030e06245888bf9243633b4a898bc514f22772199ce790fba159c60e40a18016311473c87dd0ace319c8508d1f215a056489881170666504468c861d230202848c751819cf21f742b391b518cd45ce354869922e544c601a8699219e04942559629229502867d980a12262331a199d1810d3239e43ee856718ce42848ec877d215a347c0058c4502b200d4354914b0926126c07183330b3547660058c45031205f464e81a7190546d68508cb4a31f4be45d851819cf2162c30e930d1a46457668d81289cf345740058c4502b239e41988598a2bb002c622948718ce42848c0915c9cf3002c622948718ce428473c9181a20a05cc8384e798fba504468c8e79198e18742ca91811306190ca058d22a3031f74a088d191cf2331c0058c45024604640508d230c86002c622948718ce428401a90cf0956347c34c861d0eee2e4c59585d1176139e60058c45290e319c3ee8049215a39e47d9515d80163114a438c672142347c354871f0d3214fc8ae8c9d22e7061c0c4849b0efa452a8aec00b188a521c60ecc1d18cd428600590a1188942b60058c45006a38bc850c18b20e3307464e4e798d42183418d878a859701141654d2182b2166260ec00b188a069c0d78c83141a307268dc61b0c3a50b265ac6990eed1f7669087dd1a3e39e4641859f0d521c7c2e0861b0d32188468d89f52c5232d268dc6a90d321f74838849b1a42347c73c8c830b3e1c7c2e0800b188a186c310914b0246346c65ac211196a2e4454881f713f1346e0058c45024639e464190711a42486c0c48d1aa0e334843ee8d1f1cf2320c2cf86a90e3e17040058c450d32064c676877d0ee22e6273cc00b188a283460e8d2102e606dc64e4d1b835a3272506c0451419345e30e861f08391f760058c450fba062c64e47dd9a421f740d68c8299af09bc5e2c27d04f232d41248cd6977b160403485868fbb002c0bf8c448803188430f80332d250f6603c80cd012d002e0168bbd07b2100466b800b193a052406891610fd61f7469182530cf60cc419f8bc522d6331c68b823722a9342624f84068fbb100466b823f001632740688149177a00b468d87b4884308fca51430b80ee025a005c40119ae0f64185800b22760424354871f0d3205dc0ba817919da2fe424d8d1f0a8a1df413c80cd012e01dc60e80890b82452a200c3d900161f4c30d862108022fe40198081224e060465a8ced05d605d464e8149021e03b407790cf008e319a200c4210016)))) (q (q (ReplayFast.packedGroup 6 0x2c465691a7243645ac10894870a9228d45378baf215e13c4196807294df29bc062803d150253743e087b5029a38c40da8d12950329bc6038bff17da053460e4585801611f4a7a871f0a8249b430d861f07ee2f1401c86ab0c4216140588a810422401c5ec930495030284062861d0016508c8608baf16b25094a7a851b178a29bc5408c0717fe2f9c5fd8bed0aa6307611e87b69503002c5e28a6f0142031430d861f07ee1164a6e87c1146a1ed22c2c61d001611f4a1190c129ea1c7c2a08119023e49b428d8bc50142186c3108a81141a05f42c2921b04212a06050800b178a53d428d871f0a821874a1190c1175e307401c861b1502161480391a695030284065802b0c3a002ca1190c1284a186c30f83f708b22f1401c8621008a0374014807300ea08cc5404c1d97c62f9c50689e897f303440658bf095032d645404bafa1be34a421a8d2c96b305340a28c6e95031ec489d809917ce27a60d38be88b0b29bca128c31185230445f18c0b183e10d40a6823d0196154c3db447d814227a4518800b0b0a2a046988b5908fa30c46a08cbf19ca00f40a6802f047645525acc6a10d320ef43ab877716af04a43c5901093d327a40504b118086010466449e98d421c7c34c87570eee04a45978d1b20221e2c573854102322834a7389e895cf2dbc3cb8b728b0b01942c24a818d521c7c30d86210c3e0834107923d24da0fea537c02f00562fb251ac23321ba45b2518c0d328b527ae5b6865d16d527a664581a718e51f766a094611a59161601c871f0c361a6430f94f507ee15048028119219d02de639842918d1029e03f808703450286053800b0e3e02dc60780450b0a435c5e280dd29ea02843ee94390a8127063e1888e8fbb1f7401c86ab0d32501a3eec61b0c424bfa050c585178a435c05087dd2c8640ea3eecbcd0c36187c1fb845929ea146c5f5803913821f5c3e1809d019a1f724e0cc39008a4cc462b8bb5033902862c280a129ea435c06e80450e3e45c42a088eb84a642622c2d0a71942011401c86a90d32188430f8cab01421bec5e6941529ea30e484984990a36035c03f802901da16143eed6431921161622c8ca1195610cc30e80d509de21cc3ea81112662050462b8073179e091485a8bac881b1beca0440b7801600e430e80b729ea05748b8840d01ce16142c590c1210e187483683c7008a30546188c1f18261bf4a2b4585881a2f140739171282a2f3401c871f24b213e42c284bf098601142bc8bb50786068a3e7c4bf215d10368b89415179a424c01c86a90d32126420680df0d421aa438f87210c42187c92c8585008a01fc01480bb02ea041c5e7856709a9103634c941521261aa424c80df29ea00e4350861d0b16103486084d9008a41b2387c79315a502de30d861d23e2002c38780b68f930efc3c5470f81ce1d5c27c858509861d5c09486a10f12002ca0b90108cc310144b94585a2ba30c2206c699282a424c354849901be057430e90af0072421c9838c23183e30c460986fb28ad02de38f861b0c3e53d41fb8a3126a5029e00580a7016e002c20694f488fb1d5c8ae440d80161034518871f0c36187c23e8c450a8114f611b827909d70a849d9447d8c3a127c85787dd162200e4354861b0d32187ca0a83f7093205d438f8721093e1aa42e38c1d020e1a6424c861b0c42187c802923d031a00a4981806502ba127c390860b0b160efc75b8340881b127c192c0e709f1087624f95d2816f187424f90af193e12942568ca1194e186c30f83f708b22f145f594dd0f821f54a7a851b21ae1c7c05b8c390a820674998948518ad02de8a08bc517d6030c01594f50a36435c01c861b0c422f340918ca3084e02dc62b855308fa051c1198585041e1d3c646867b047a32aa05bc1230232047c4018beb018600ac058861b0c42011c5ec91a7243645ac1088a6f0612323465589c71cba3244647823b05420872053c0b1001600e430d861d064a029c64f90af27da02dc86b8bc50976329c33081c9039a315c7188c98816f186c30f83f727da187486090af009602c435086a90e3e136ca08856f18ae02dc9e693ff17f231d205bc4590a361aa434c8beb0932537429e87c1285230e2053c00b0c36187c2068bc507ee11640538bfb018601dca6e87bd0f9202dc3e783bf1a15029e30d94f5178a435c05880390e3e187485790c1097619840b984eb014e1502330c04b0e3e1c8438d91a7023215045e791ac89d71c7c0b98541179e162c8ae8d49039231ca206c0b100161a84354871f0c36187430f83f907ee10348578a3111d6136a206c00b081a02c435486a109b2186c30f83f70d561c843108c79146248f46338c470e1e05d40c68e85196e41e4678836113811036518840d01621a84354871f0d561c8430d861d146a13646968c471502063c849845902ea02b40c68e850b8e321467883610cc213ac5ac8afd06d627aa330cb5713d20dac57344eb805a10cc064803d0cb619842758143029631a469481c3183a34aa540c61b0c3e2a0251ac6a10d521c7c30d861d0c3e42bc9f684db07ee23aea089352881b02c435086a90e3e186c30e861f1a4e42bc86093ed09b60fdc28d94110ade11646358a3118924f349988bfd0fae1f0ca6e4325801623ac192840c9463061c0c58c66864b429c19286a907fe1a8405884d90c3a0efc687815b1462) (q (ReplayFast.packedGroup 6 0x52c201dc00317d6031c1e38bf080172ff406a8bf100060f1c5f5400381960314005943d17c6000c5f389e9011206cc60140038196002c001943d138e301c0628be31fce2fbc0508bfb0c860a6c0228bb500750a6e000861b0c3a00dc14d899c880306b4601429b8c4e2fb201dc0cb00162fa40628be3018202e400580cb003a539c0d58bf6801700ec0058a3080771884001861d28020314005829b185200ec60f80010006271c61886210c36449c60886270c3a304c32184010eae2f02200c9c70ea230c214dc0c5001600ec60f80010006271c61886210c36449c60886270066030430e82491826190c4cf864c84930124326403b800603040258d17007612ec12480c1018a000c0058001138e30c4310861b224e30443138d17007612ec14d83dd0e3e2f3c20081950a85100661480010802148c0ca8c088803186c5b5429b985e012c00083dd0e3e186c6169053049210045e78c0d185214fc2cf851f16cd0926019871f0c9a15ca050c4bf007501fe3a382c9087900ee30e8988801701fc06080b8800b0f34203400381a22fe466280d319b6000c0d9930709863382001cc5d0802506463d81ad19c10006050803b029200b4000800b21261164a7a851b00062f145fc8249000a0a6c3f487eb04562fc42108bfa853702840058003178a00045fc829a800b0924005847d29ea187400242498142002c23e8003178a00045fc803b0292424c22c94f50a3645c460394a7045744ec3e98bbb0131000e34c90a70492002c23e941521261aa424c87f10456000c4398043084a1f3a115c0010c3a1884119822b19811f3e050803b0292002ca7a851b146a320c645840118e5000e3f887cf084a010c23e815f0d32000485382490016505484986a90932028401d814908b253d428d80390156421c5408a351906000c63d840118b91f3e3e790a722ba21ce23e80a11a5a50445e78b10800700b421986ff09de21cc3ea80028fe31f3c853915d1a6d1f3e853824900760004005847d29ea146c050861d0b1643043e78cdb1a6e349c11f842926751f3e005847d0d32505400090a721261aa424c8039081a261c055906c853700ec0a481d68493000405080d301a2336a0efc0ed022100ee005847d29ea186c30e803b2182162c33b800b08fa53d430e803b2182162c5e681291a36314201dc00b08fa50545e6909308b202840008c3f01a2311c01d8c49084a077c27788770fe21a64354849903ae051461a8401186e06a4a298c0883bf0004005847d179a1c0461f403b801611f45e6803b22e2314201dc00b08fa2f340008c3f0c3a04c401d8c3d01ba190c60482a1149500ee2148001001611f45e68c3f047e2f145f280a1282a010c068909308b2075401c815f00763024022912b049630ec13b9075033a05145da8c348077002c23e8bcd02be00e48438c3d0c862f940008c3f2126116430e94dd05421f04494880300e64ad412581df18750006005847d282a2f3484980390d521a6414d849901d2271c0008c51007608e48468c3c8077028414d800b08fa2f340008be5019600ac34c941521261aa424c89c718a203a422c80392c86193460480470076012ca6e8c35188e1f040a293488003002c23e829b0142000406580c52c862f8a000c001014205242dc40b7a2ba31ca000c00b08fa0a6ca7a861d16b22aac0008bfb000b43042c5915c80032d64555824901420524005847d0d32505484986a9053612644e3845929ea146c01c8a6d29ba026403a8001000a4c5c5ff81b3016e011c5e790cf01fa321205bc61d016e1f3c6054bff88fa002c30e8c1d0f9e2ffc6424c1d983e50446174bff8c3a1f3c0448d2a96b3002c23e8699282a424c354829b0932271c22c94f50a36028401c8c0714da53746458c31008a02245da8b119a9206cc6394aab808602840a48699001611f4a0a90930d520a6c24c80e908b253d428d8039085209246419317000a02645ac8be684931a64005847d282a424c354829b093203a401c8239049242345f742498016424c4e38459014247a413782491fce45b2536c0cb291a4b2ca5e429b81c2514414d818101c2002c23e80390c9a02840238b1114da2aaa588c0a1181606a462a429b81c2188430d912700162f1423e8bcd014200e435086a90e420c1c58896430c9a28c4023804b09b22ffc14d8c691816316463084a505d624c214dc0a10292002ca7a851b05364cc25ffc0a1184606bc6354baf85360452588c00b08fa038401c8b1116b3011c3264b11801611f45e68c350142002c23e8bcd2c8606bc604447d801631e423e4a818c361884660912722d929be5888c7f284928d607893169383094c97e4585886213a4897858088fb429c050800b00721c7c23e8bc529ea150408f8585008e270406080d1019601cc1278bf09383002c01c847d178a1c7ca7a8541023e04642c28137061228d430f8621008e00a403a861b07ee1164050861d138201640a68c2917fe50e418f87cf013232ec66692e90f82077cac949c1801600e423e8bc50e3e53d42a081190b0a28d430f8621008e00a403a861b07ee116428d8a6f141a30c46148be3290e10d404c854913821602537c00b0072011c38f94f50a822f1430e91a70f9e521ca568570946b002c23e94f50e3e150408c861f0c4200e42c280470c360fdc22c811f24da146c5e280a10c3a) (ReplayFast.packedGroup 6 0x2b6e4598997876e1e324bac4e3130925c601980391c8611a46aa42b7856e265c94d8397126a1b4c39986f31246454c3c495c712e217ac4ba850307620ebc49b8943058a1d349de4aab8f2e04a2550c1b5038e3ac2545c74b292d1b4e4c8846188c224d4459838d0ef21a5c3c4878b006a00dc82e86d288c30b8c23046d3877e45ea230c067071a01ac3bc86d30582248c4c28461122125f612f838291670adc4cb400b8016390c72384a11c811a5637d95aa856f261449182b711661a543ca88c5867604a2459c06700d6203e4fa82c08d2b118448883952a9d1186aa48067006600dc01c82b312fa24d40fb8d7d1f0e46ec27d895308ca3e2222fc4671f9511761b686c50c2607dc230904708ba0dc447c880d08be231222ec45d08d2422434a446186da1b1445488b31146231c40788f7050611841b8445f88be0a0a541c37521912a0639885f32b9928c6162896c9413173c39886c523b62302503c3e10ba6276a4f4c39d06d628224edc37122ca411a15bc2b71321271e1ba83c8933f00fc641499d8e8e419a4c4c5ef151d12a6254849a92db184c8a2493384f23e2a44bc6c5112d224e0e181bb1d7d21ce6fe81bf1b7d21c639185428fe33c2c96c8eb48f9f06148284705a7f616aa321c51922ed167e382889889bb3dbc7bc8e728953111427c447d89f24dfa210c6c7140d101e39a91ca864f1b040fb952685370b1c39c85d30d8a0a6a165c3e1208d0ade3c9898485370da48858348851301240238723064d0926a6e84a510e1045e1e6805f0ff2217428d9327080d028606d82c0812b0a8415b4057a16214bc392403b8d824e9a005c00b2036129480c400b895a12a480b4009800600041ee871f0e42186c31080090016315c0c7818702ea06346388c350a8a041c63085250486302c063803b18ba31cc8938c5920f2189ca21403b8016031c4e38c5c8017002400180c10016061c01d8ca101925144607403b800600240058187007605ec63a8a550c42186c893800107ba061c4e38de10e4205ec355819306c2325c34c81950efa18747f38243014242d408b8afd15420da45e1403b8012002c0bd8003030e064c38f86a9032a171c64880c7181e090c08c94390d321df465286ab05263234507938a80170024001805300ae00041ee871f001605d40c08183187232942a280ef0a4a04443e888530076324406380d5181e32840508089193e329c98383cd0aae342201dc003192e30e4004800107ba1c8430d8621224e323418382888017002c00480330006014c060800107ba1c7c390861b0c42041c121803b1872303c07780c71922449c4e38249191a378464780950332325c175810f262251b204ac0c1001200cc0018c3900020f7438f861b194a1514292896d0c9900ee38f8721020e002c004803300a60304354861b0c42063c0c68e850b8e00ec0638095224e271c1249079053606ec643429b80020f7438f85450c3a463c8a584590956433c025915700960004077852526a224cc67882eb196d02560dd8c7a80771c7c354818f0b8e00041ee85451d0a090c0298c09185a30340778525229611649a881bf1839002e004803300020f74354871f0d561c8430d86210c3e150c0059127012a0a6c08382cb031e063474290790b8e0d8401d8c29181230b460d8c110a460bac4998a7115062a2c014836b0ba2028c05289da80771c84004800b012a0a6c165818d0e3e063c310861b224e41e4742800107ba150c0648421138e00ec6a08c4b197633e469c862705d65082210c71f0d52171c00083dd0d32124c8a58d3280771884004861b224e1c7c00083dd0a86508c68b89c70076313461d943518a2147c5b0403b80020f7430d8523007634b46788cb71d16510a01dc0ef00750b2e0018a5518e90a6e310861b224e1c7c00083dd0a86000c39081750302328c61c8c8d192e0c1c291828985d62a1c4e38de0812b0024060871f0e42090c8fc81068017000c0058c91194630e406380d501de303c65080a1193e00ee2a980948017002438f872102ea041c121800b051230a42a9803a851315240638cdd1a2e154c66c403b982a307c01d94448017015c00580c7181203bc04a8c28848700cc310861f0595025602b80010a4615b2005c00107ba337461f8adb01de15b2004c00300a600041ee871f0d561a6400580cd084211f4a118d17001233646488c5d19ba154cb2d82430316064461f8adb052e03bc9a8809513dd090e00083dd0d521a6424d829b19bd002623e84212846345c00580c30006030400083dd0c3618744e380090612090c1e38c57181e328c65590b5193e154c5c58b1323f20a24a1c819a80133f9c004405591262ef2004c47d138e1084a118d170006014c02b80550002167c1e38ca3191e42d464f83cd0aa6102c26e885b001251ca2cfc003078e315a23ec00b019a033c001847c8843002c06680cf0006108423ecca1078e336a210c0c109f2000423e800b019a030c60a80a119b20f3462e842102ba015c38f849f098615e467085950aae146c203948110aa11a43e98cdf266214e461f447d878e108600580cd0186000c060800107ba186c30e8c0f1922011405089c71fce42d432680371bc2267214dc4690a3e2c6201dd4231a2d002e5f3800b00760a6c0e48be28537000c9e98bea807706fc5f4400b8016300c01d8be30182))) (q (ReplayFast.packedGroup 6 0x1e4c5ca86c90bc61e4c59685ef0d92176427e852b0bca2e844628d1102521c8c3c9875715321ccc3a286590d8a26248dc836506da0da444d88990f56459c484896d174a19bc57f89ff175a09941ad839707a925b68ff896c918b344446246c99a2217642f28ba10a56141c39184fd0bc61b223ddc2c712d91b262e58129170e2e645988d09087633e43d587571a26280c3648d0b176219bc5db8ba90dba1eea689c9090e8a2edc36e8785072e0cc45918ad3073a2c0a688c5e51a211eee30987ba9a17185437187bb8f76095c5284d098bde2e6267ccb99236e2cc2678c58b025133b6127824b052133a624283f499c300ac06690f499bb051c21385531779336638080d509dd202630a840510111a2e34586872b05335e30d872498ab0b5c62a93b4994f254c44e917c960f00b40a480d10f4525260ac853b0b291d4e0c190528ae30e8496d44d594ee275c95d8b0688a3368413e8f9a87ab1b8c1ea43798c260bac17395290c59089e04280ae826b4e2426a41338de2562c87084172582089c12381350e3a3164228894909be0374039808b09f604ccb454135a58243841238227082e1bc4ac58ca70ae246cc09a81551852331426f420986f24ec413282d124fa1b3c104817b05311ca639493970ea530363ae961e91af0ebc46b437b86f6303266ac8f70ee511c621c86bb09c611c2666c3a51991332e852951699930b149544cc78eb214048fe917e97b347940d0400b80162f62662c00b225532ee005950a956f002c55b412b801604aa40bc00b102d0b6600582d8995b002c9164ca780164b8a455c00b1155328e0059634993f002c985437d80160df2486c00b1219327600591ea9933002ca8a4c8f80163b82642c00b28ed320e005913498c7002c63147df80161f7a63fc00b244d31ee00593f68a6b002c29a4c7580164f0a637c00b249931ae005924a98d3002c9ca4c6780164352630c00b26113176005922e98b3002c8d44c57801643f262ac00b23553136005903e9897002c8d24c47801646b2622c00b234d310e00591889873002c81a4c2f8016426a614c00b21c5309600590d29847002c8724c1f8016433a60ec00b210d306e00590808053002c0144073801601ca60ac00b20d9117e234845e982709e413a8d4c982309e413a8d82822f108c08b4c0f8e3e49740004c0d80162adc8964c0b8e5e440246dc6130e6e0b1446d4c038e3e1c7494f4bff8016444a2c2c1470aa612942c247e387361f8a5fdc75d1b0d2c2e1d28b0a88fb032c23e4095818e0252115c0cb045527a636389e888bb1d6422e4013858e004a573c06915cd22fe16888be87230da41c8443d8e8a10f23f0c39f0fc12fe6398967684e31a141384bcd80d259f2327c7450c9d2ed639996328d5f1abc5da4a8b87322a2a491cbcd12452fde1b38d9a85df1ccc177440d89c2103210ec78104390f5e35283d68dd31ba4824487b8e6a21ea5f7c6c12c752f9e36090b88a0b0e64282482586ce20925f1c6c12a4d043e0a1810e800b108c00245118a224892220c605088128e636e8a3892eb141c4ba4bc58c062a6a5e0c75f28f5228636688a097771d0c69d4bb58d3e48225c5c75d21792df636d918a96cf1d2c8874b618eb2507a2edc3ab0bb5209639b882496b31d74ac74b198e5a4a3a37bc75d0ded023e354808e8ff300c43fc4b138016094489c410f81de043a588c31f23e51a4634986910eba14046c3956495b71e4c4c94a01835237424d4c79502512686283858b0a81264634b869d09b125864b0899a930b06d40e38eb892eb012c023858b0ae925868e68961132525c60da81b11ba525863c9898692a723049d4911a929f159c93d44b582a604049919522896702d437084b509661a4c380928887b309e41ec4943801652da38cc5010e8e1b741ce94d10e324eb448191110f0a169c1a74937879a108c1f34935848a484a491c53b02b2166c2ca8755214a4cb48d885110b0524562839168922301bc33e48b380161d5c12992488f4f00b40158d5a84ff1af412b82b304fd1b4e7c788291fd5193600587231402489401445b982a6548a27bc2d5060d11f62dc944c88d7138c572446185220a5c0f2820e85db002c32642b7801603a432642818016011c8b140678e62173c8ed94e28073096c1409174806b1a5c35382988017002c3698aab1309002e19d800a806738947e482a51f51002e019800b12a500ce01988b3056e00d201bc0b5073e38fa019c9230016254c03382b709f224d401b82c511660ebc1cb898508c200cc01c849d0b96264449a86b91286004e399801280d70da493a897d106e1bf4851403791660ec449b403580ce00cc01c847d0f15004e1b48b7c8017002c15b89608017002c491400f825e3bf2005c7a7122200d4033806b0f4e0b0415b845909ee22cc00780bb002600e412b923f0836002c17680b5006600dc6aa8e0704ee3872176c6c9087224d423084e308c626a44d087590e660db4af68772806b25d42f580b500ce01ac3d382c10dda10e415b845909ee003c05d893508c200d401980370072390c6aa8e071b7225c470e84b108d609dc17582ed10ce480448a47a78dda10e403382b708b213dc00780bb126a118401a8033006e00e44ba80b5184a390c6aa8e071b7230844b8846b05d60bb47158adb0bd612c443387a720821dcc12f8373129d) (q (ReplayFast.packedGroup 6 0x135434692bb12a62a12346cacb16d61cfc5d244d58ef6172c2d5843b0b5a227c888889b22ce0cec3a1906f0aba135495d936915f5135634684d514e2329c53a468d94d2254c53245ab86761d0c8df82f314f5135612d870a88e7003c23987810c1d11ce8df84f30ef605e400785eb20de0cec4fa833d04260cfc198818302c21d0c3bc86b50d2e172c2ae875b0f1647943ab8e31077a182c32c80eb183611cc2ba84fd0b56226c44f9167115a444434684d513f61c0c4a989e513a51c0e19d8743237e27d417989be89ab13cc26a87031436096c9b48a63069e0b2453247038e0630444f94a6384b64da41a7871505922e2c53144d5959e2a9426a825b069d1a363468a33159e2a941a784d494671b8436f86db14651d6e307800f93ea41bc00789fb0c261de434b878906760cc40b091bf21d627444fc875b13ba27c44e189cd0e7254ac28087472a5d27464fa8a0488a3140c28089ee814317bc4fb400f8e8641bc19d89f5067a084c3bd818308a2003c3bc86970f120584875817901420f2471889d10ae62a8a55eca910bde2a32551c33b0e8641bc8df855d16ea2a8c54f82f3157a2c145dc956114a52af65ce933d15f12a8e39a8739154527462bb89338eae105c8f840a18ef21a5c19e869d237e27d41de80a113a115ce2fb95da88a315cc1de84511fc115ce2b993d68e7f1b743a391dc8ae715cc13a827d1b2115ce4998d84801f1dec0bc800e85cb27e45c8933d15e5003e3bc86970f12574c83791bf157e012c3bc86990ec20cc419f952309e60cec4fa833d04261dec0bf81610e861a7c00791970ae630549f48723030607bc62c808701d60ef47498fe11f362b7c805400fa37e13cc3bc86970f120cec3a1877b0b9641bc00782f30e7e0b9455e84e308722e945678b9517722e0c2d687370a064aba55fc7790d2e1e243bc86990ec20cc419f952320de0cec4fa833d04261dec0bf816123ca2afa56fc2eb2bdd2afe2bb8d0b237e0cc419d8abf001f13ccaf78a67001e2a3255fcd0b237e13cc198833b0e861dec2e5906f13ea0bcc39f82e5157a138c9638a4d016a382255ecd0b16962d245aa8ac1168e1cdc2819370957729342718a2e9563138c4f348afa52a22bc8234a2984fa288631389fa94372bfc235c46b15b9286650c87010dfa3cba50ccf1b0df63c7a4f9cf9104ee365a4e8c4db27b213ea4becc131c0609dc6a848c58dfa3f4a3a1c3310e8615741d483ab14391d0e3bc8697072e1e2c3654727806200bc0158d808d971b2c58292f315a91b2eb1683a1073a287228eca2907522862239d58b18290dde19e821285e727d42398903209653fc239890705e60b1428e837706622ac21bbd16706ee0b343bc906f157e286c34b8abb0e4e231455e451d93ea274416689c885e727d44ee86cb165611cc36582f3120e459c4628add06ee41bc59442f392062b7c59d855d06ee0b343a1875b20de2afc59b88db120e459c8378b37208e07dc39b890510420bcc875851d16391b2e2398905228e241c8b386cb12fa2b7c59b855d06ee0b3495d8779157e196434b8653042a27ca365c61d0ec21b2c905866f24560cc48fd919311cd25f65948473120a451c483881522ce23fc85992bb06ca19643bc83310d2e194c10a88d512fa2ae44f9c747061d25f62ae8a209157196c83b44739156157423989f313ea2cb456e8b33058e0d9c9b486f320c628ac3c58c5505660ec4595897d157122ae4f98d171155315617186f12166344c59442cd86ee0b32455cb2d15ba1b741bb87790d3e4ed455c87470f0a22ac2fb8b2491572554455447393e62c544aa847321ee2c8468c8add18aa436c55c4d1993e6345e163836726d2418c85991c7165111ce596855d15ba096c9b48a2b106e0acc2394d138cde584a4f9c9f513b927968b3875f0d82446c4f289b713e610e412f957a9a2300641704d0ba29e4532684cf670c4e3d7267cc53707f931be2f989e698d73ab40d78de8956b01c42ca4a25956a086c5124a8f88764eda4cac45308aa00a24c4c21b0dce0e9412f82c9235e23b24b6c7250a7e0f7400048c58cb64aea2aec8fb2a0a15745cb47e79aca06bc6a746498dce19222aec55d11f61f9619d8a9e8abb0ddc837855c8e7f3fcc74a82eb1f41157690388fb1736541447d8b750aba0ddc3bc86b5237e27d447d8a050eba184c0fb8b3308764b3c5dc8a531152095c37088c68e4f459c40a92bb252e091410a822911aa0e5c9f146c987c24724967455d91f62eaa166d5572769085e1c4819a81671b242ec8b9b059a085c059873f0d92178c5998b0506522a7c39983690be22a3a196c32d00e50b3610b80b30d92178c2e58b3315aa2c1436282cd05d32a7c173c2e914a50b3636480b3160a2b542ec8b9b05ce13f42e5833b02521c9c46542178d9217945df40b3918a1cfc17386c90a5614c428385330e4613f42f185e50bb2146c5df8999132a266c5998b9b15aa31bc21d83750c1a300c635835b2cd217c4097816102f2060c0b5839714a622647328f010fca3afc6b68ef91846451c441814d085a01dc059933b03ba15740eb8217079a1f9c18982cd0f392316364899b18de2a0a39fc6c90a0e2e22173c6c90a0e0b9c5c442e98732004a173c73f02521d34364833115a90b9617382e505d23a32173ce7705ce3e52364c6c90a0e1e4c5c185d90d92) (ReplayFast.packedGroup 6 0x527432f4af9824606940718af902be2afc27d8723238a02b41839303049600640394af9824606940cf808124da151c391850b090a197c93e83f695bf06c46db4abf82460694a068544957b038c27d4aa381a229d60a48bae94e315bc09f4a6d8e0236aa535c18f299e49b2534c1290f2e2b4a4d4c9a9170929963808e9694c72af454f4a1788b2146ca614a13a90e0c8c43649f78d321aa424b49f385fe1c924f7c6b30b7e594a4f2cb2f16dd276637e8eae93ab1bf46f549d39bde3c240dd8eb293a33a8c78581af1bb9272e4e581c1035606f46df49cb8fe206a40d38dc68c8721cc32181a7035a374a439c9cb0c8621ca4e5cdd71d3a072478a4505969a2b945178505158126fe13e8e00937752ccb2a49b7aca2025a499c3ed00511d6e10d85fb080a1d6a460c3db005122b607085ba9137236c4814893984a433203fc16300fd20a60ad80e712851ee630d86cf0d651d6e05a86ed22060ab441586932c8d1d0e0a385530b0d1cfe0228cc48e330f34422884d269a1022143c28703ca082a385c7230a7d1c0e35486a109b11bde00e80b88da700b4a1d46c988b229b235ac4192442142c2a1468d82ba1652327c509089e17642e046438352224a2f7c07129f516b66ec8f07035e3a7a257c4af0f710b2e00f82ca845b07ac11645ab939a04bc4fb4589824e46340d381af1bcd15ce2b989d4814302844fc4271858e09c22b9c9cd073226e2294c4310b11135606d807288e711cc6b180cd1cf911ce06780d51ab90f2e2b98b890be22e6a1bbc6331051003e1c6800e864f0f741fb80012b010bce1648747230a49fa172d16f20d108763c0849f043a183c78642cd83da09b4165c01d05c109c61628ab2826b01241238072801f481c09a906f17220b2c09a82710b56003c19d87430ef21a7c83791bf13ea43ac1668af306be4df410883fd172a07dc5228b6505660f8432142cd83ee0d9c12d936920ee20dc8b3880d259e467437e8b68859704d44fa89f884e713fcabe8528826b04d42ae85f713ea04d42ae800f04e609c43bc869f06c20b0c16683770b5509ce13986130ef204d42ae85ab0e861ad43bd85cb0596329c17290eb14750b9621d86eb04ae303444d8907079616a2165c1350bee1572139c135059a15742d5874320de43ac2fb868c826b41bc1398afb05ca1d0c138936910721eac13981350b561de434b877b0b9641bc5d5843b0f1217ac0b185ac84e70b941388743267a09cca828aea84e70b9413881f7026a16ac3bc86972cc617ac3c48b04826b0b942d5843b0eba09c419d87790d6a1dec2e5906f237e27d409a95050596184c39b81f715fe1b74575850107c24b3c3648be7115215ec463923904e60ff436942cb85ca04d48378afa826b54143a1827126d220e43d5883704b60b1c2d587790d6a1a7434b877b0b9641bc8df916708761d7417987390a022304aeb8bbb0bde0b2c2f58b7f16962e8c20b813485e72dac5b786dd0b410b9619882710b560b941798327058e27d41bbd50520de27ec30983770e8e11cc46089f088e722645fd89f086ef329c4e54327864e27d419889cc864f17bc2f58271058e27d483789fb0e6e184c3bc86b518de27fc4fb8327122a162c49943278eba27c49ee871885e727d44ea42e593ea41bc4fd85ab0ef21a5c17289d90f1217ac653950513a50b962d5843b04e21de434b877b0b9627d416382e514161e244dd85eb2502058c94942e593ea28144fa906f13f616ac21d82710ef21a5c3c485eb194e0b943709505136d0b9616389f520de27ec30987790d6a54143ae89b704be42ec9404271867627d44e1833b152216ac19d87430ef21ad4837875d08765414172855d059a0bcc36e8327150e29941388a12864f17dc65391dd0e8e29a2179ca8914d6285c3a392aa85cb0cec54c95050b560cec83782e5152a0cec542861304b61d7419d87790d6a1a5c39a86f7113623042f583310f12299c54f82c90e310b9619d8a7284e3184c12b85f72071003e172800f02c20cec3a187790d6a1dec2e5906f237e27d417989c314f62a6454a82710aba0c9c54f42718c261b743278a8d0b162a14a9583e117c62e2c44d886304e10c9e007833b0ef21a6434b87612a0a0c9a179c47305cb1dec007906f237e33e40b0833b0e861de434b89f509aa17ac3c490eb06ee0bcc17285f713f24d0c38144d593ea41bc007857b0ef643ac3a191bf05e6135419d837719f205842e5833126861c0c21d85ad113e1eac888890926d21c2c8be868d0aba2bea385cb6f15862bac9d5855c8e072d945c88b9507c207dc7cf8f970dfa190e1de8f8689ab27ec4fc917d13e111460f38210864f1e2c1d8878909aa04143058171246e427a172c55d0e8646fc179906f16ea2744172836704b64da441b9167058e19c41658b9c85cb2c241938af8801f54142288b65001e17ac22882e508e513568a9810502e2008400f864285cb1d0c8df82f3066241bc4fa89f915922e445ca82e507c2157482386dd0e8e22a447f878488e70cec5484451801e17ac1988161067627d423984d513861dec2e58703087616b444c89f520de27ec309873708a227344f882c50e8e2fea228c77b0b961c0c21d85ad13ea41bc4fd855d13a2454c6538451139627bc4e9874d2579135600785eb0662058491c877b0b9616ac21d85ad1136459c19d874320de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69419b847302be2afa239c12301860e3c17b903d034a02a419b847302b60b8c28d8cf8814f01140538c2288e70e3c09180ad051611ca35ac0ad08ef048c93685470a160fda239c3070e46057c1b7c54508ee01ca061c7d9018603640918385014e02e2061c7d905ee048c1b783850346030c1e38b47078e076c091838516d1030e3ec812306520dbc17b815b0a3611cc35a926d0a0e300c69183bf0b76030a35ac123070a068c19482f702b6146ca378d2315be0efc2ddc97b0faa3f140e38ece88e7076c2dd40c38186146c73f8e7d1d0236d4239843108ce537c35a87c7093e546a061c0c3019e38723eac9670f821f549988d298df63b52691c15b072525ee70e86fb1c49259e37d94df1fad0e4e6c986fb1b190dbe3ec836f07260cec9c9926d0a0e258631889a886df1f640ec80df066e306c0ba82f7077e491c1c9833b00e6527460e859906de25844a280af0caa2f14a5d91c5155646444b3897b2cea24ba68fcd1f0196034c6c64d1f9ade033c7a549b5936a37b40618d6e9a3b34746918d1e9a4f34646fb4d23819e03246a54d1f9aea030c6fb4d1d8196034c0628d548fb3048c3ec83850349346e75c81c91ee934664c28f5e9a2f06bc0d98e229a2737340d98e4e957f011406b80728fb3514c3ec838505ee048c19d8339157e056c171851b115a33e66628bc0957f4e6c55f4cc5a242447470e4c9f9e9e29d47414c4b8cc6583a5e0cadf14ea2e767a586fb1e9d2b7e74186fb1cf9237e5ce8adf1b611f6619b87d888e73a0473e8d5d08ce11ca3ecc2f706720e1493687230246151c0d2819f060e237c04087d8961337b475881c91e992a8e55081af1d9916167348b9d1b6911ce73f8e7d08e6396c6da85851cf526d606580c51a9d237e091801900c24c0c8e28c4a8fb3142c0398c230156080c1fb42f786760bda3d3c74d178117b639785ec85ef0bdcae2838f0f4e4d0c9868c9f14b61f6217bc38506721e9c9cd82f68fb3237c4d7879513690bde1c287a7261a4d0c19c82530246151493787d903b60bda3ecc123060e15141f98c8f0fb1056e19d815a9363038c58442cf87a250cc337841a82b7056c28394c9059d237e956879713610dbe35c86bd122d0b3e0ad85090a0e0b3c059836f0c630efcb10436f82b60b3c1b786310cee14c4933839302521e5c52886d98566280a318c15b06de0e141bec0b30dde1c8c09183070db20df431888de86fb1c7c38e80852bf50b3e1b783850f4d056e167836f02b6094c0ed839307b226a217bc2530246151497e83d912c10b3e1b78253055e048c5519343261a057c66282d505ee0b3c16982f90452413c3ec85370b3218f4aae869709e64f841be8c1b013e03ac043819a8fb3413c0918545034a0fc43ec4aa386de0e4c157812326a64a749368aa3096f0b3c16882f704820fc4129867d24de048c1e483390fb2066c25b83b48fb333e403087d899f34bf4a4e958b043e02ba670cc9907b533161b78393154512a625484fa98f31a6c356849897cf094c83e867c977739bc73081af1b712aee55889dc88270b4c16a87df07b6104c64c860a9547094c33e907d13511b6652d86d9184512de3b18253024631e4937867d04820c1c52d86ef0c5e0fc425b87de94d705245dd4841957628aa41fc203184520f60638df68fb3027c3ef47a7824649b42a3872324de0c1a1ecc67d14b601ca1b7c2af0246146c3d3883d14320dbc37e82e314da299406680f102261f5c3e1944b07b209dc5f383010e023fd21b7c6fd154606340c787a7107a0abc50c812305c6146c53280f102261f64420883f0e0240ac7fa8eff0ee229ac1b7483f8e020b8c28d81230f4e299441e82af143203c408987d910822a8c0c6818f20563fd43b8883f06dd29ae0ad82751f46092ca4180450376394241fc0470f4e2a8c0c68ff502b609d47d1824b14d614342838138907b2a8c3d3812302f205dc0ba86fd05c6146c5368a650e0203347fa902b0ee209e41b7883d107e1f543e1932102252a8e3d381230a361bf483f82e315462992653c9cb18df378c62ac1af1d4d2f9e3808fa2963b09dc04e4af9807a372a510c27714411e9e1c28af90bc61fec57c85e302460b8c28d8b1d03361e9c27d80dd17ce31bc6538aa318a9329e67c8d1297cf0b8ca428ce11a2d1e9e58e8af90bc6048c171851b198a329c27d80c101ba34643d38d1317ce555268ccaa319f31bf474d81b31ccd329e0918b1d194d33160918b1d15f2178c27982e30a36130c6628cf91a2f344c62ac6fd1d823d6c6ff8d7b018e3152689c6fd1ce933e628d8ce181a229d437e8e67035e36ea662c123194f066c637c2af1c620f225f3c23f17ce37e46df8435133d2f9e11f803d17ce10d46bb8f551d76315613c89b780ee26da609c1b7035e3c12608c1af1ad92f9e5dd81150fae43d467080c71a952eee0a581431d752ebe0a2814d1cc52e760d781b51cbd2e460d88dd4970b06bc0da8ef0963b4d7457cc2af02462be40738b1d03462d1c5b4c4fb09f247145a4c0e702b60cec19b925929425274039966102e2006482e90ef04192d1e0918b1d0346039c0ad939324da1c8c28684fb060e4714125949d00e6006410690ef02e12c76073815b02462c7427d940d238a02b42a28723060e4c0c1258019299d2c76091926d0a8e1c8c2858485060e0fdc125903d1613) (ReplayFast.packedGroup 6 0x96c9bb41e583ca08426aed4a1293a05c26adcc2909b1272635a949f19ad11764e48acb15a6117455c4d55a7e24de41008207267e52841704ce58a5e04646724d4f8a5a0c9a6a6c02918460f6a5ebc42f0852405a146c19d051a067a5e5cbcb17ae2f0a51ac1491469312600f8c489a33346477f4d4b805a00c40158d608b77531c99785ba918306c40d78e3689971d8c0608d1d0996597c8ea44cb8182002468e8725020a011404394692c9e0b7426588c095f3010c57c4d3b8aca4d7c8414d399a7206ac0d38ecc9a733c640d88e9e93932ac44e44d35970a3952698c67f0ac201c48de4d2b8a5e0c52691cf3b1ea628a47b54d1f820a593a68dc0212a893396aaf907d064307ac19082e099a7334c0d381ad1e09334e75781b31e6532be6f0903b13f52fc6000829117e2334c6728a29195d34663f487d30fd600b499894a31df5344e30d81a526c6186c0d2819b0bb204141f54cc59bfe33147604cf99dfe06c48064cc5838e3d9a653ce591cd6071c6d94c9f970a39423f8c0d1018a380471286271c31030e06187f09893008c0b84c039806344c0d781b71df9300e68d8df697cf143428495fe97832d2420d4b69820e307a5a4c61f2b012afe2f7859893a327440d381ad1df902ce01f80b29517377c0d78ea493db06dc6de49859b9a261477449d19e5a06cc75349cb81a23312166c2cd0e4926fe16695348fe31fc44e58dd7038e3a7241ec83d198926d674f81ad1da5259e0d381b103663ca24b0cdcd0dfe375241ec0d51079232e05480728d6b114410885bb8c421c9225bc27513f50fae1658170851700bc313842f07d502ce020803d1b81029e053828b096e02cc0ec80d9008a150e19b80728a63140c46544b78bc6056e06e84fa8167029c2f2833b135202cc1c283c902460cec14580a70bb2056c171851b075e514c68f819b010e05c416a850d17ce2f02239cf4b1e36069c767428b851611cc0a8832903b604dc19b94a088e7029c14585e30ff60a2c09180a7065205e4059809f0bca056c28d833b155611cc6da8e1f1c3a370c6ec80f1086253e42b6447382b6029c059828b02f20efc169c2d31e32071c74f42d3838206ec766428b8166029c091828b05a60e141e48e3126ba066a169c0a70bca0cec4d480b3070a0cec1e481230652029c2f1828b09e617940ad82e30a36454c1d782d308e626d455584f7096e29d45698b87025e396a25bc6e10de637b475881c91e9a12ec32b85ba88e7029c9ae828a86fb26fc70a428b8166027c053815b02460b8c28d8cc50516150c1c2833b066e2f041be867c8517056c0598cc5014e178c2f2812305c6146c298833b13522f0425b8be68167048c1de809f014e176414585430a0e5884059428b8676029c2f2828b13510b4e84b82d32d010a2e1e3828b070a048c0cd80a70a620ef419c8329013e176423945bb97622b4c5458b0289ef2aac5284473a22e1d8c1ee80010f16041437990af08e50a2e0538531077a0ce419d8123070a0ca4127809f0bb2179407088ad18360a2c27b89a908e7485cb104413847a08e47c042b99d5206c4793409f814e178c2f2809f24d613cc19d85990227454c4d4409f813e011419b833908e6056c15c84130226048c73e82e30a36347c53a8f4a8827027c02283370672104c239c1db00e5104e19d8113013e0e1405385370a5617642f281230336021c239934308264c32239c11302460ae40ad82e30a361ad2089d453013f0ae4053815b013e387419b8473022605e41df8f1b03823f12089ce1d01d63d2c4b0811288e738740c781831e9606a478d4113835e3b3a04fc2b9014e14dc29585d90bca0cdc19d833902264d0c986867b13da562c03981db01d6027c209c9a9066e0cec33d89ed2b161d8c5f3923f0826526ca9e41138572029c29b815b02460b8c28d847307261ad456f8179143203c403c81130fae1f0ca6085ba88e70ae4053815b031e060c239437b83763b5215cc0a70bc64d8419c824f09aa048c1c283bd0676029c2f283c712ce0dec4d4819b0a56176468e82e30a361e2c3c682b90de617aca42905d15562eec5818b531732294453a87e086f70ef419d80a70bca0dec4e8930c93db1a5c351949b0c790dee4b3838502460ef419d80a70a56179455f8061057e4d7c4d4833b070a029c29b852b0bc6179488b915310820dec15c8a1b0c762d1c555839f006e3e746d18fe304fa27b25a3cc4b02512afe12782c1157e0c1c4d482b98ec60ae4a4d4abf85f200d45a34967814e093c0708967077a060c1e38281157d2d1e3c589a8957f329c4e58d191bad0b4e169830693a3445c4d44967849e03841de80a70306491c1e3833b0bc6179414089a90f161bcc4208a1b13960e7c4e84961808e05540394115a66204540a48eb08fcf1f9c6b747d988560f9a3eacc510df6312226ac04509a91ad668f86fb193d16ee37d8fcc88e728645ce81a912f50e3ea4e80ae85ef35d437d8d7a8187272c4e881b5036236f2053c15b0246146c17b80c3071e40f4239926d0d6a1c8c28381a503460c1c53c81ff078e0efc0538b4715be16ec1c944738246030c1c782f7207a11cc3ea81db09f613e405681a3078e2d223eac4730246030c1c781a50f8f02b405484fa88e7048c061833705ee40f4ae2847303b2076c1e3957f06de141c284833b12c111ce0618123071e)) (q (ReplayFast.packedGroup 6 0x1bf41b743518fce0d44421809c87072b2c1c18ba292f727ec32d89fc905f08a40f4876306620cec19e882f077e0ef41db83af189a0a44082949f0e4a14ac5f3483d9496196c524482f8ec658843c585bd0c0a16dc34b86a70d421c942a284f327f20a541f9927084531d541144573870a0faa1b7c573105d027e081809f07d50d467408ed11b1e26dc71042299c1207a411480811a761d8c198833b06a20dbc3c383af077a0edc2068105030605c45f388e524c226fc2a2436f946607a21a8c33b0662146c114945303d2020469d94850ec60d441d783bd076e10345ce883d020a05c4472949f06de38045dd81af14ea3b741758ec686df25ec5ce4351867a0cec19885910ec658843c585bd0b6e1a840c083c901c222b40b78d5506dd08a669d81e91a3e16dc1148bf71b0108a668f81e90b6e34ec5fb8b7d156a347c302822903d25214198822f20ca47e469d85b7034a0f045ce83511c02327c37e8aa29a3f34ec5a54b7d9a7607a45a585b717ee36045be4bf7876e06925bec1e90ec634ec5a585b7181e04142de8545267e181419d83310f161a5c6cd949f0c72353a3adc3a50eb52d2e19e81e90ec6182cb1086f3075e0ef45a5840d1a3e03aa4bdc70112f61bec0d78ed49697023c0af8c1b09b20044b27840d020928ce0c080ad115a0f224efc38903491176519884108d62d2caf7825f17ee117455889df07322df269dc1e902ea34ec1df8d81ac421e2c2db93549a770efc0ae859503d25884302878b0d4e1a5c2db85bd0ec615141e38d9b02ee027c0ba8297059a0cc46a742cd8d421a5ca358d8c851b030c1dc8c6e850f112493c41e994da0a343b190f90c161bcc22285e3013e360405280ad01560b349b292d52cb249ec6c18d2124b234ec261848b181e1accb10826d050e0e5c16081e9209e195c2d68db78dfa37326c1c2cd051a43e430585e31b0634c4b2c927b26ca360405580ad0582496423942cd851a360405580ad013e178c87c860b088a1bcc3b1962125aa5964a29927b1b6e13641db8de3033e295429782cd267137366e6827113860acc50a4de3a1f218c26dbc04b1829360614685e321f2182c3798db71a4206746c081a29b6f027c14685e321f2182c3b196211b6e14ec2978119093a364439284f1062a4b5417080191829373641782b31496288c50a88ab149120be2d589cd137220bc4fe4db78bc636d60ce83bb0345311e390871f188d295652a90129a531b5414b49cb8d2e4b5a41ec9cb10790a361468d290b2531566db8db5035231526dacde3034e3732114c229222d35de0af833b2c8934a61468e089a23336c7538de3038e3c9266dccdb1b6a373266dc1c103763ba21bdc6fb0e020dec7124adf9bfe3c5c0dd8ec0957f42949964a6d82be165226ac5e91bcd0a3653685d90a720a3455f819b26ba514c3059621077a1c0c26a8c6e957f29b42ec863094db29b488284d511ca181456f809f051a2afc0d0819f260e046496a83b105c200644dd84f318dd2afe1df8ade94db182c04f828d0ec618c40d0819f157a14bca43811925aa5964a298c6f0e0603843928d1105d928064aa89930ba225da267c4cf19ad26ee07082ec88e72e7450c81a708e618ee3808d2888e72e7423986fd1401133e9f8863b05f2092c914439387261bf4536428d9376348414643c58dfa3bfa146c28d13760e2455f43518e02336a146c9bb051a4d947038e1f0b2614ac9af8763013e17640c883c51c32182c37984cf1aee4d9c69c872506a2596416580b89aef1d8c88b907d0cae0d449928320878b0a340c889bb1c0e4d949af8e1918dd0a364dd8d77078a0a3455f4d77937635dc2c94d399a722e726bbc9bb1aee381e93585989bef445c8f64d7795be0eec0ce83b128a649ec6374adf8f16588435294b294cb2b7c37e8a649a7334e437e8d769be70a149144de7a296372e6fb8de69b931d545ce4dc199be1c046994a8b9be62a2c0d481a71b9131be2d68e071b82372c6374df78e0237da500ca011431387e30e861b0cf2103270cd47502aa52824ddc9bb1c1341946c28c149c0f1c042d64e019c3a1bf47284df982aa165266dccdb108137de37d8fd69bcf3f4437e902a937726ecae383b72c41377e12692289b9706a40d387011b9937063808db68b5b16b46e081a9034e370a6e0cded03763ac26ddc0db05d926ee30585d913761a946dcc3b70f1536de75c8df703763c3a6c0c3bb0f1528060d38efe8b1336042c48a01231936d60de8e3699b71bec01946738ce601ca206d409081a1bf466d4b9da0fe2e726d9cf31034e3c0a6d8c1b1036a37126d5c5dd2ca535de6bb8f2b034e3bc26c1c44521e5304e6098d831ba902be04080ae9b471274010844b24c536862db85e89b3705bc3054d97892606544fb4229876208a26c9c65725e207ac83e44938d321aa42494d918d321aa424d4d8d8c6e18e4914933e96d31c8438f8b689b0f3b047be81bf1e2d1cae07a872a9b0b018c2ca41ff83fe00a257cc03f15f1360e0d98e569b0316247554d7da8b2346a114d5b92abe10640138228936b26d40d981a71e3935960af834089ab05546b2425184a213526bbc1ab03623aba381d4110e0535d622293f485331a64355829896972d2c2718b289adb1a6435582969acb1d8ca554d638d3a4a1259ac6972c350a3e332866316690a16142828e9ac3) (q (ReplayFast.packedGroup 6 0x2b2c65e8793175226ac54e4acb905e003c4df914b139713c460a482f89e64d6c4e54573905e011c565857294932e6c3c98b988d5b03745244573905e15a42b385730d5a2a8a417c82f008a2b2e06e8c14905f0f0c4174a259c2e370c0de8dd8905f28943aa83b7105d28962c5800f0ae6414c8a584f114492a863c98b72944b414c2c58a2493df27bc0d681b9190127be68a81ab191115ce27991c3064a15ccb0689ef08922a842b38755076e0cc44cb86fd198a2e143658e3e8e1f1c3c56a4aa18eca536c84f49979e8a2a846e181b11bd915ce192935b159615cc4cb4abf836606dc6e845738ec6162c2af8331157e0dd40ce909f020a15ca565d1c3064a003c2c5860f15962b6c1c4894915992b6e30795d31a892b366498c17036e338a565c60f23860c943aa8aa30a092ad6b3c8f7a905f20bc55a86fd1542388255acd3519892a8e2c796410632548a53acbbf1666174c5ba4a65971a548a524c4c5011528ce6628b851721289600789fd937e30524f7d053159a13ca4ecca510f26294a455c793153a2c0c5d48bb11156280a4e8c38519951ab635186ad09bd1a6e34d86ad0935272ea7a8d90937f25ac4c985cf12ed26de92094c30af126560948bcd172d25ee5988793166519d633a83fc92934e2c15988c5907a28ea457c6a90d42136a421c767224520f652285cf14a120be80a86fd1f8d1f9e50282b314a51f5e56d899a8e4f3f64462902c8dcb1834308844f296502860508a048daf012c0148c2307a2151231ac631205236b4232901e851f2dfc97b8baa845b0a3c11646318c6236942318da88c63119c234901a8b8b05bc306459786da0d9c57041eda93e0b840f682928a5f2654a59441395e6174458141e98d6e1af44fd4035806a43440f443ed87da36cc0d681b31d550fb67898ebd037e3dea1e2c0dd23f108b659e8b3883d307a41168d2086af535c33b422d845a00d41f6422d806a07a41168187290e48fc986817b26b611ca116c0350f121a840f48763045a14e46bb422d83d200d40ac822d01ee0d5c19d812486af1e243b186a101ee1e34352852f23a21c94091835707620faa116c1e9078a08b401a878903d20f1435285c50d2e1ddc20981590b2d0f1601a87890c6207a4a43853b139613cc1e289d11b9118c60f48173006a1e2435285c50c6117260228dba83d307a40aa80350ec61e2409c86a1270907a601a81e907db0ef43c641e9806a07a42e483ed247e4d9ca2985048b9300d486881e9260e0fb43aa85048b2b12242794585840218f2295cf7d1bfe12b47b9450588ba1bf4272cc132aa9133e6698d868997276474f44959f9a1c0480e445d88ba2c22245c2bf057a35720f4c1e914d9117668b8bdd1da5104e27984d487db00d41df878c83d300d43c681e90f121a843b183ed075e0ec420981a50a56176404f8724882700d44cb43ed806a1e240f486a502f2474431841e9806a1e340f483b7033507a60f480350f121a9429585c90c610f16380837d936a54fa0f4c0351b6a1e3208ac2cb017d00d60f4811502f60454690811502b200d42ca422d9292419427c849c806b1d8c0f48115006a05fc29d852f1b22272c392878b06ae08b43029659013d08b63aa822c85ef18d47a1422d83d204540bf80350a7612749fc808913961e2c143849b0ec63644297872506ae048c36a934f24521b341cb817d02e608b4a428ce51a560bdc6e682fb9e9e3b540d78e2485ef1bf43f3883d12f60df405a8ae516a60dac2824035822a34840f4811502f600d408a81590b2900d60f4811501ee1d8c2978035141a1c9417b86f30c0a1e2c1ab964e85ef07a48f28034845b05fc0be877a806b1d5408a8123045a0ef408a81e902e600d43b1853b0a5e133c17b822d0f0e0e5c0bf817d0ef61b5c17d8605078a13ec25d80612b720fb455b8bf1066236da1f6c72506ae594a1e2c60516950bee08a81e90f0e03dc3b184f30c16366c20688e513de34acb2542f786064f3a116c1e9022a05fc0be877b0ec614ec29784cf006a521488b878b0d421bcc39284f3083e49c417d81731b36132c1e482af049e0cc4116845d05ee403477f81b11eed0bde3938af908262f5c17b83c5028a45521e2cec71ad63bcc5148edc85ef348c17b4035822a07a43aa8034870711ac12f884085ff0bfc126932e806b14bc29d876327e205f401a878b070650e414c43838a5e1c9493883bd052100d667686a1006a1c94181932e86df1b34ad79652822b0454a644353878a3b3a115cd1d173a0e4c0758d5d046629940a4933b03ae1fa43e9822b2662139468c43518d9e594a166c7010dfa33e2114c6fb0e023f0a109cd470df634ca08ac1e90ec608a408a8abd26b6122437986050f16057c2ca8c0f157a122c99c83592ca504565368755022907765288a450ba228aa08ac82f03d21d8c007833106760cf408a83970f0e0efc1de83b7075e06943728d130b6e14ac36b8213013e594c83e8db717e1045619e833b066220bc28d81e904520224a428763222e58843c58495045e16742de86050b6e1a8416686b509e613e49fc89cb0e4a116403080c101ce4f641ee83ed05860d941a98c7b03ba0d4408a86fd198a2e146ac82771c1504562c287e706de22bc08a87d10fae1ffc3e194dd1c36389470b8e0d2626370a1b7ca491596095c1d283831f4e289457e435186a2) (ReplayFast.packedGroup 6 0xe1e3638bf886df003c5df40918eaa0dd41c4800506ca0dbc2879661022a49542f5856502c22ee41be833101222b3a1becaff13fe2d3cae8825b069620dc888881512160f545d68655042a5644526436f800a162c1c2838906ea2ee4198835715fe2e5454c8b6f13fe2b3c39985cf13d10d5e0078bb686470e8452642d387562312166caff153227fc83b8ba483cb079424c42858bb214ba0f2c4472ae100161e08004822f2d543c98b52822b143c22495ea820f37ec55f8f03035e394a04fc1c31be102461cd83a70a39001604f8005022a10349ae8197022e07940c2871f0e42041c8dd86a90d5613ec0ad8091206d07960028115081a045c35086a90ace2f3c8dd9388822f027c0c28117000a0454206809f26ba1c6c0cb828503ca178c27d815b00c2311a142c09f000a045420681910b1e091e19e873f14a9045e00286a10ace1e244de8115081a1aa45e7938902aa011c04f85e30b3630541db80dd09e21e4c0894115a2e2001604f81910009026e1698a24800b027c0c2809f064614dc28382cd000a026c6fb89a906de4d0a04dc09f059a0c8c04d81170bca141c4d49153075e0ec483d8c6f014e045208bc005022e4d0a04dc387059a001404f83230b1a091c04d82850185091e12385370a0e13cc8a9837c850b091c29b85e10bae1b34827847913520d5c9ef9153050a48fa1c3c2cd000a091c08bc09f0646045c16685370a0e0df64d4836f8ec21dd41c583870e4a4f7c914863c86a704a40348b1a86470b3417d409b8136091c24393df0e7d0c161e6842308150bf6321887318d606cc4f642cd8eaa0012142c55f0c1e1e1c3b1907b05fa37ca08bc5670599001608b830509e6454c04f8285000a17944d44305813e178c14242cd86461e32142c117000a079604f926509f62e9c8a985e71351045e04f819106a5026e29b859a800b027c0c8858f0b16027c2a482cd0ac6159c2b48117173a0dbc5ce935d08b2121c23c84810c6e3da40f280051ade3d3c7a68f491e8e37b425687190f825372002c3050dfa3dcc7b88dff0a56001442a884522761f3404d82b3225107965ce91c30e7e131424f837d19263d3c7a48f4709720f3400288551096566479a82fd050a07921bec3050dfa3dcc7b8800510aa44ec584824b1e79045e2c5809f06a6045c1b7c4f3001e0dea08bc09f06a64d741668567032e172c22c84870902045c1b78acd15450dbe06e80471829045e6a585690ace163c3a783650a92034437e86f906de0eec08b837d08460f3422f84cb056a08dc11d91e90f821f14422884d119e102c1f183e50e6a18ac45488a3114e23dc47487730f31132e211804301a243d4239c7ed22c1117e6d781b71ab10df681081b71c91045e8e1873f098a127c119811706f90eee0a48c5315450df606e8d2501150dbe6979027036e0dbc72541178086045a1bdc7cf0bd10dbe35691c286a7027c0c28472859b027c0c282cd173a0d4c37e85ad295a0df21a9c4cf295a2b7a182c6fd1af50b3604f82cd06a60c140d381b3035e27548e180dd295a131427d8c89090e022a182c353099606a437e830486a716b4a5689b4860b133ca568dd4859b0a340d38a18851b18ec1a9418d93de32a463b81c51935044e5a98bbf0bb6294204fc09f0c3a186c0008cb507ba044c2068493281619dc2c58dc11302452a089c09f196a15cc089800107ba4d6c6c884f2813f0f0c0c682cd051a160c1c689a9013e19dc698923e813f141c90589a9108641ecaf38df70762027a17dc15f0b350a360c682cd05f60c141c689a922a637dc91f8911017a0c8c1464305848e482c4d49153247e244427c42fb859a06342b382fb070a0dd41c689a9051a1d8c8a98df7076202fc165909e85f715942b382fb0a0e091ca56920b135241ec061876322a61e1c1d784f909e624449c783050cae429419042fba4ca166cab78155241626a48a98ba7017a0a32115cc7926aa0dba0c6c2cd045606340c0838d135211cc8a9935a84570b341158567071a26a43b1878d0776284c1d8946f033908ae166822b07760bec1c6817703b628644d49153017a0dec66d42fb84560b3422f832484570b3417d822b071a26a4239850522a64792115c2fb0b06163428d82cd0aca0dd41c689a908e6454caf3817d23ca08aa17dc2cd071a0bec4d4850522a6470a17dc38d0712160c1668565295a2aac4d491532b7213cc27b91c517961b6417d4583859a0e3426acae70251117e8a9838d13510e4e287905a848f19dc33f934f048e4382166c755059a2a8c3b284d4859b0dd41c483850ae6372c1db800f0b160cc41e1833d173a13543b2850f2b9255e45a492290b0634e40c08393093a0b3422f897a89ab0f0c2b9800f0b1613542398181105d11ce5ce8a1908e606b42b3872686471d8c0aa9385064604da124c425049101ae1cc806a9673178c6514b1d891a54ea40dc0cf10352c260668b1c8c870584321407f873a01fa57cc75d2b512b860a685288e87109c3a147538ea6414204ac23701291f862fa87e0915f2aac95047038e0622ba56dc149175d07ee11a81fa8a23111cb0b412b978a04aa226c44d0a210ab61d282ac95971c8c62b4249819e0922178c73305e127463588c6293572d542718b32905f0dd463c8da313a2550c0ce45738b1615cc417905322a626f438f871b0c36003c1c283890d6a)))) (q (q (ReplayFast.packedGroup 6 0x16144689240911b113c2e085170f9e286419e833f034a02a427d8c1b28a6135a421cfe910e63ff428f8ff88f9f51c4b0546d9905e25544218b8717522edc58187390e8a184c36e92028d3b474434e86b1089e1c642d18b710df248c4910817b052e554c1989107212e1b2c1da8f0d07ae3ed45608a2f04362d3232aca1b0b8b57bc1b495f48b4750145c485fb16a902163bd80848ab304a45cb879513c90216042860c8a53277455889fe810b02140cf8a250b8a021663f80850a521f3c2ac93931319156636589890ab114a62d18c7f0a52439c04283a78d960ed47b183a728a6004436c45e1802629322d1c5e10a5305a429480ad034a1dd408f8c428a5331fc0428b710df205ec19886cb076a1d3c28d8655201e3d8c6cf9009029a032c44685288ab30ed47ef42a7815a41541ea86cb03ba1bac12f83870252132c3e38a4912f61c3c3c9843b0b461d1c5c38785120e241440a88bb132a220c1538559176116163678584932b2c0c5988a51276e2ea2499c1a1015a4154265879505390216042860d0a5e170c4998517132a28640cf4a258a5e26542e1851714330cec19f8124926714bc2f0c331122117162e18517033e14bc19495ac810b021430644c195e62c0c2e78aea853b0cc40944085853a23a414e8085034a03dcad6448392662efa1f8c48309810a7614e85c52726262404281a5023e0fc450c87cf0b8a1b2c2f04a1996e2284e19883b487e30f242e285bd0eca0c541da429d810a069414e811d03fe310c36c429d810a069407b85c502c20fc4ad681a5023e310c14e47c7a0aa0f542ed81dd09960b1c1d087c6853b0a443ba81f120aa0f542ed81dd058e0e8414e843c87e302140d280f707e256b2504c43522a92556417895510850fc604281a501ee047c1f885bf98861dd20e9cb87177e2edc56986dd025e41aca7681d287e317ac04285c50b7e18443e781a5023e058419783b50d960fc43b885e18bc23d421f8c291166a48c44f683f1040231ea4f6d43313de13641fb89ed23f127be1fb84fb13db009c037820e865f2e1c5818a9d177e29443a2832e93ab2c141b48a9e92672e1c5b98a9d17622b4c27f8739058a4ae2042c0850c19141628288e986760ca44ca45058652029c19d850502511f1e3c9843d973210f45c345db953a2a442e88a7a810b23a44da808489a70cec597408592661f1c47486110b7a16fc3b2817b0b8a05842f589110bb62624439896b010a134c4c487cb06621b2c1da8d5e8d5f2a7454f87931531021605587652a6a02143574989931227541b6915a93132a74539836b13850216987849127da021431c45db9312176a4eaca0306ce2c0a4dac33b1221263619d8994931321cc2e9897b165925ae744851f0a423a1a4aac5d306d22b72499c8e9122202a460a42ef965e0bbc575836b13e1244609483bb965e0eea474c17b0df1229e453914a8f8f184432187c70d5a229e43989cb165d21ce5ba8aa116dd211677a81af1c89210e54e85d314f520be5b98aeb06d22a123e7c33116e11f3678a81bd1d7d1eee87380fd075a57fa3c1d487020d1b660d280f70db10ce619c80728eeb1b546b190ed0936099c13189328e4f2f9c2a041ed83da1c9238cc449089e13ca37cc5090a811b964eb836d14ed1b660d291b105211ab607180ae8d072af40d2467f8e621cbc3998a868cab4d841e44643a81a05ec2a3432f858e221a042c6b3010a5a12196c32f06590fc61f89230898b13148a5463b8ebe1eea1ffc3ff241918ae13b8f368b87171c2e1844f0c21178600892c5131a389a2edcb8716062efc5288745110e0b0c39245839dbe06bc716457384c600a2297c5090dca170a0ffd26d02464164391850d0a160694183808103fd14ae98d8b048a3b37f40e38ebe8517000414587f9196d0e1e3c88387177d14165dc857d159d133e000846908c62ff2265cbb7172a174459644c580020f740568d9088bf2414410890722ce07dc209d0472bfa0bd21eac41315b90eee5a88b74874f0e9c0d881af1c750e9e77681b51ba10e2e000842f084634b21c3c57d15a50bbe5978b72812325ac4bf83e112a900161778091196a0bbc2f380910002186c2c5800516de0e165d283e116590bbe1ba82ee86fb16dc54d42ef85de0244000861b0b1600145b78987174a0f8459685dd13010bbe2c58091000a2bfc5b78bb70e620d945ca85cf0c362e9435f877311ee208430d8389070a4b1c1778a9886f7011402584d686471ccc5424115ab7e2b72048c091022a0c8a1abc0b513110c8e007858b000a0d941c2838906ea0c8caf38185184d0c8e8a9914b176e27841918357147a2d145769675073e1a0a1abd15306ad0c8e57a8a93148e0e7c00941158b1600145b78091022a0e241919153000a0d941abc9ff169e0e1c5ca4323801e00145db41158c060452166d04d0ae102461ba8389070a003c2c5800501220e2c57f8a9916de2edc4ff8b2d0e66174c4f4822b86622b3a048c09106ea0e241c2800f0b1600141b2838b15fe2a645b78bb713fe1ccc163822b2cc22e542e78323084108ae00289ff0d8e162c5b78aff06ca2d3c5408b95022a177490885eb0aca05840c083a306fa196411582cc812302441ba8389070a003c2c5800506ca13cc1bd905322960e2c1ab8aff172a2a645b789ff165a1ccc1638a090f0610821c5c0051771) (q (ReplayFast.packedGroup 6 0x31606289671d5a06e475141158d72289a089c2910d9e0bfa083c1bf038a3ad2062c1ab034e3bba057c1a9034e3712050cb77057102160508085156e1c8438f871b12da1a643be8001079618346808d431a7a1314260938b0a3e0dac5b940a1930202163bd80a1010a31fc1e540858142021405782ab033e0684395945305f902be0508c7f010a02bc7fe8f7b205e0534062811308b2041c0bd8dad0196075c3f4913b29ba027408a8e52818b031409189b4818b3dec0d2833b018a2442089d02f1ef605340b5810702f6521c6d68f030196075c3f487eb2276450466e902516e20cc47bd8dad0196521c7818ffd022616ac3c1811584f200447ea41139b5a1d9c1378265012e027403b8e5323ca004499a84d128f2132414886350d9e27b2083c1a528a6041c3dd8ab4818b3a64817814d0a36514c72980c503ae1fa43e987cb26623c0a057c0a102d6058463f8085015e521c0898123022a02fc58e8b7106621dc41174115814231fc0578113024605ec8a580850ece111408a849d26aa4db4a724115823a13c42a14113810a028463f80af02f6521c08a81dd02d6059c3b381e5185e044c8d0849c83cb04949c5806d0bde02e422e8b1d12920a9c5db41138142521c0bd816b010a044c05f8b1d16e20cc49fc845d03ca09e46bc8c111aad07964dc85ab2c9a279a0eec16120aa176c0f281dd06da3fe47ac8d99163a053406581d70fda47e48f2801110ea037424f8fc111de3fca0eecb8716622e643a28503087616c43d5890925ba07720f2ca0313f217444ee41d39c7a3bbc0d78f64822b02bc0bd80a1010a09bc08a8ff91eb236640a680cb03ae1fa489d91e9103611642348ff303de3fa208ac0af02f6028413294f702ce1d9c08a90ef0daa4f6c0e982bf03fe13e40f2820129a907fe845821c822b0284057817b02d6059c63f81152295074e0bd80a104ca43bc59c9305077a4f8a08ac0a129ee058482a81dd07560454058877103a5045682a83ab014253dc19790550dd60eac2ed80a129ee2e840428b71051e135c88f8029022a14fc318858509fa2c8455c81ff16510a3e37583ab0bb653dc0f7853f09fa308c2c294910ee22e1c56981ff8e8a226c1c041efa6c20a446b18b350f5227ba057c0a1010a06940f780af1ff23d64746852103fe0a3c7f980e30d5a12142a38b5f0f963b8c58e855323aa12fc7f7428f829a034c0eb87e90fa64cc43e58ee283ff0694a7b90e728a62c720f7c0a102d6417419d8129077649b40ff883f08ed02be0d280a118fe0a3c057938b054e2dcc5df8b870e8a2e640b088c525ba240c86c953703de2d4a153c36d1522173c542422f918a2efc16982a6843b1dc424141efa8a6452c0428445114e136c84a95248227272c5b840af81420a3c0d28085015e02ac60a8b70815f514c0b585470cbe43c40b38c7f015e41542ed954103ba01bc03683ab0272300c19b811306b20eb45b885410a16308c1fb9233045e07bc1bb87568227135c10e811306da279a19bc45d286643042658b710dfe19bc272428f834a02840b08c7f29ee02b4054914b21e2495c0ee91f9072e0a3c197c771054f2d4c05a81d2851f151c05081a5015a05ac0b380850c862dc426b86d7022b50cc86082011601028604280a1022a0f2cace85a2822b021408a8f5901423c8c0cf9487034e3b8a08ac28f0142262482c8114851f0a3c050905913690a3e050819f010a0a3ca4383ec851f0214050828f034224cc153428f8342067ca52959d11d20a3a177cee31e46069c7ac428fa1624c1c17e40a181420cec5b841ff8246069419b80ab0671045619d82ee814307fc08a8ba102c2262419783a70a56298c05082c704b60d3441a911120c623f45b883d517122efc5cd850306e21cccab48bb3051e173c5ba428fa48642cc14743d5949e1e4c85443a783fe26240428f591ff23ff408a83a71d1a1c9c2908872874f03dca43964f09190cbe0ff8115010a0f2c4c48ffd20aa0f542ed82c71ffa0f548a58161074610f43c8812906621c9c87380f72c9e2c7214dc881173507fe14d81ff13690a6e08a83cb02c2021414d891107f602b40d2832f290e0cc436583a7076a1dc47f043fba2963ff4817882f07f610dcaff8e9901fa148c781901f0aa6530c812429b822a0f2c0b0808509160a6c3e38ffc891702b40d280f7023e122c3ba429b82c20a6c393843781ee593c3c1429ba0aa0f542ed82c707460da421e4115822a4e4c4da411582c20454042829b10e610dc2d1898928b2145c0bd85290945145e0428115086e168c0b0829b1222113c2e0851714320692294cce928a64252251c96b0f5910de0b0829b131221cc7fe8ff90a423a340b495ac8537262428d91d123a610dc22787190b462dc47f98cff1ff23d643a79231143657bcafa852915c2488416389e111223fbc6b088cf2ba2128c08b879a822b2dc419d808502c21a7408a85a3089e17046428263131a17143e79151053629d45998bab208a2dd214dc6d91eae17f40dc8b8715de2d7c546829b16411b662fe8b872b2e2d7a2e2c3fb0bfa27545df43fb970e2bbc1b48a8c822b021434e888d010a51646428263022a08042c288d107e90456a2c87cf07f6210c41781150db229d208ac4f3203e40a42e281148db320bc36c895509fe2e1a446c085089e170434e8b71190a098c446898d8402) (ReplayFast.packedGroup 6 0xf7414c818301c24d840fc94670b92528409c41f98f0602941de83310602512414c87210d32415c08bc11728a61c0a08bc6a10f161a643bc83850d9625ec08b84e31a1d056e00480010c3a187c28d858b0ff2107469694250515029619d878302be056c00083dd014a124c6c880e303f205ec123858b0232090c09c437d939e260a123c4c7182907e618087830eaa0294a01837d0d32056c00083dd09263644071877d181e4d6c536905313f902960ad85e306761e0c052815f03f205fc858824683f3056c05284890f061d5418086ab0d320a5c22b85bb0c362fc43c8813119821164000819b03f210bc37e833128de1b6430d92c70f8e30ea0fccc0718a232fc6678b0904f21ff40fc40a5814a178c0ad40a582b600041ee8d970f061d54206815b055602940558183066212dc19e89870a5512de6c2927b16d10df63558699052600041ee861b19fa337c6a38cbd185612da09cc13914a90a562f483010fae0df40cd415b86021aac30d86990ef2056c3e6943905260a5455e86d717e21e4455b8718852b0a5435586990602056c3e6943905261e0c0ac87790e42187430f840d070a162c20e85ed06c2000438c8b2d19fa118c67a45ed881a50e4506817b01d630743d642958d561a64180815b0f9a50e414987790e42186c0bf819506c22fc438c879082b70c042f686830f9a17b4098869906021de400083dd0d56186c30e861f02b61b5c55e9437052e115c5f887910fae146ca33841d07160a5465d8718905f09d413c8bec8faf188430f85e918f6066a2f6c7cd081a17b460783848bdb1f34206869906021aac39085ed052e115c18387ba8bdb1e0c3e6840d0bda162c1c245ed8f061f340af840d0bda092c22b8987119517b63eb87830f9a103434c83010ef21aac390861b05260c1c0c192fb06c21c0c2ec8b2d174a2e0c5db8b95131217b45a747d78f9a10341c2430187820c023e7c149028a30d2275c4f92a22018400543018f060c04275800500020f745368c0f0f9e056c36b800a8f9f064c6c8430186021f34275800107ba124c2068385181e064c2678b2c86031f342758df509d6351c00083dd0c360c046158ba4870b0e145b747cd8eaa1e0a3e3c0010062000c0a4915489d7065c27543858002186c1c247bb80020f7430d8b2d258e2aba39ec61b0c3a22aa275c1850f061d54180861d0c3e1cf4098800514da107428d8a6f071606642f19361052b45b400083dd0d56186c34c80cd052a32bc36b815b188a03b4ae18be5187630dc61f8c3d181201e413b84ea8e7b1e0c3aa830100020f7435486990c3a187c002841d03325a0c1e0873c8f5b00041ee861b0c3a2cb45d68ba5155e430c3138465180d1cf653787830eaa1a6400083dd0d56186c39e8295081a32bc3558699052a00041ee943f0c3627fc5968ba51fee2abc1f0862703e628d4628471f991a378450789fa8e330cec4c445bb8532000430d8718860300041ee871f0e36186c12583010b751e46000861b17ea32cc5108d06839f1c7c39085e909e618140e740cd800632440668bea8f07186c30e91f68ef732d48a5445780020f7434c86210496115a39ec00319420354648472780020f7430d861d194a325c85a8de10ee22f0a38ccc8d192e2fac5148caa8db3010401f8c5a8daf018427d46d1825201a44f546c7a196030a32ec12912fe19744c146ad80ca19ea34ec3a5073e2aca32fca69159d190e61185408c772cd41488d630f52083a31bc431226d0a1e14384d88c6b2d1caee46319c7e2e147b3462b9d4206bc6ed45f3929e295226dc12900d2136c1cf8aea87eb42fc8fd820b004e0fd22edce271dae06ec79045c581361c0468844c985221b4414b4417882e15d2114c2291fea1bf47df42a3854613222d8d467059e2452179c39d05e5168e43b8cd88ab71d042ad458f8fae261a2c2d5d9025115ae2b58bc08a8b141c2a2457d945e29142f98a528aef141c2ba455b8e7a2b5a151c29f054515667d58fbb0542389a169cadb05a5150e2bb804b18b90b4e53582d3028e3962277c6ff09dd14f664c823082671874099452b8b1e01ca294c66f0c6d00f601f803d1b89145e0948a9f0afa299a0f6d0a503d9142e6b8862b1e850a8e1518e0e89cb093410544db825201a451d44d18862161a265d467215e2452264cfa51c29118636a846083a31c8c27e84050e92220c45c81d088bf1cdc22f44c18e9a28c2257c405095d128e36390c4891b2f2c5e3448ba282161a242c75f058e1ce497a43d58cde0f54919448389fe18ea23dcb93159220c452241d1ab36074223bcaab15fd10f63998896886f2414481894717f50fee007855887db0b2453343238e620c8a1ead22127e10eee399872f15290eb688b8bac87431d341649142859b0e8416688e287571bc4a9043a78f262bfa1acc3f318d10ce608a801283ff3c240df8eb2818b07fc0628f64866f041c78581cb1d390cbe03b853c85a72b6c5358e7085731c7c77b8000855700041ee89f6854f31d42e3428f8e421c7c4b6426d80da13e2050c0a11e223d840de8eba845f08bc1368eeb037638e2136c1bd0382373a10ec21d03de06f46e9422f9bca3c9c0e38ea8843b07040f741ff818a1f320f7ce3d1e5206ec77741e5819a031c6a941dd828e052c72f41ab802a0064056826d08f5047608e81ab0ab5047679481b51bd1))) (q (ReplayFast.packedGroup 6 0x4c6164956282071cec2ad40e18e6e0de2066c6890d1502de3988cc6814b1d24442409187361e9a005c2d51595002608183ea80071bbc54b40018d321aa400083dd0122002400180a500c6002c2cd8c0f027206240b981870efa441424d8a00814b002405b8cb5014902de001800b02ba0024048800107ba1a6407384a90b36061c60740a58012260405b8139000600041ee861b0c42124c8a58c0f024606240c3921b156e133c4ee821114f6165c05240b78006002c0ae81390012024400086990b36303c0918189030e486c3be8ab7016e11a44c48bf4816f002400083dd0d521a64048800b000605742cd8c0f030e126c0c48ab70efa048c90d8131049a32e453d89dd0b2e3d02005c71b00120a3c0488cb509a9000e048861d0006012402586ad001642d44c1400b8006024430d861d0cba000c04886ad008e31cc02281af1861000e004809100020f7406680030956307c0058c0f05f5002e0ac94d8800706440c98139000606140048c0f0246260432c8001016e11a45f5800b156e486c070400b8012303c275800b02fa130c2008be8832704e40018191099e02da0c8c6210c3e002409c8003030a303c08c80290246260432c819301462adc070c6210c36084400486990efa26240709490830b024430d861d0da1000e09c80cd00120004310861f0322146c60790a71956000c08c8123005201d40c28c0708d202643e0913b109a1fa40cc800303ad0666000805b028a0f8c63983cd179e34b20c2c6210c3e00a400486990326028c3be81851a0d064609c80cd001202442c99265106604c40c88d3709ea414c3bd4191812200042318352830b2adc4c44139a14e00246a3809122b904c6048867a819b0024048861d0e360a3c30d86d1214e1c6c004828f000200c430d86990c3a351c6558d41000610b428f814d16d625a44c08b6514ba2dcc8a584c50ba24e2c06687b70ff217c42a48d2d11ea3522066c61b0c4208cc0f9820d197d02de048861d0c3608b459b8aad1675002606680630122002409885e50b350026066809100c604c4a2385990b36178c0488061001213d48a985848013146c04886ad00960e2c02380090092186c4c387d5014e401c8b6899f016d04c606680910d5a012c023861b0c3a0ccc4b9865d0fb90336066869902621de41c6813181221a843c48b70819b1a640988779019a024435083bd16ad04c61c680cd01221a841dc8b56822f057c39f40cd819a062c0668091288e033408b819502fe429c3558699052e186ca1c813117e21e44417809122ba35046458c07029a11f2098c6ab0d320a4c00083dd0c361c7a08bc197019b033434c8779071a03360668117156e1aac34c818f052e0244390861b0c3a19dc22b830717e226243c84117832203368538131022e50441c5809114de033422b8d6d0146060c8488cc122ba31443e38caa819b1a64a08838b01221aac30d82930272066c06685bb17e252143e7915d0f22314465f8c0704f608ec13a86d282730f240c181390762514c2f9413981222dc2098c6a1012236e45b84117822e024435086990c3a18843bc90a722ba2dc46a08c510f160ec41188cc102620efc65541318002148c21680032675045e8538117033206140c8838d05720244000915d16e235046288c07191632ac0e785230d91045e34c82b900020f74354840d2d060e12052c2ab012200041ee861b0c3a41cc0708d07045a2cda048c1170272029400083dd0d521a643bb8213093602440b991051402084c098809103f2048c90d861b0272401c3558721014a05cc1b08945022e1a643bb8cfd180232f4487827d122d07e608b86a9027200041ee82130d32126c0fc40918d5204e400083dd0d32045c109849b0c36303c0484213814a045c34c877702720114023818702ea303c88289bf190e31c40dd8c2c82b70dac2104117822e1a643bc8139014a1a843e4858e827302940ed8c1482630f0c052411783220292070c0011966189c68340a5814a0c043c1800107ba1a640af8755049e1de40709439022e04e40748131056e306c14087270426056c09181a703f236440bd9105137e321a0fcc0010c3602420adc3010f061d5408b80e12872057c09c81310d321de4052824f01d2306c39382b70502084c0a2916d098e07e422c815a842718741be41f982724d84052413986761e0c3aa8699022e038418087790272162c0fc858f006a261a0fcc783014a1d5418086990ef2038408b81390b921c0c2c586a1287226044dd8299156e182c3c48d0b1312340209cc00107ba124c1c284c71302452c1094117867603843c1853902fe029485885c914a9038619d83010d321e0c3bc80a5049e1d540af800100620f74354944901c2045c9ea8c1b026229bc1c5828122da1c9c00487cf22a9045e07080a50602323c0708c0f014a1e0c000861b022e024415b41178f060294180944905320384607872106620ef4591811681c3038409c80a5049e00041ee86a90d324f541604139814a0384a248301015a0a62070c0a5049e1e0c0af800107ba1a84354861d0c3e04e40fc9467083a1724070824301d213d426f83bd0bb252ba121c0a528920c0434c87790d421aac3908331077a1e2c1ad89bd0f761b2c39e40e181c20e3a0fcc139014a0c0434c87830ef222b414a8d850fad04e60529449049e1e0c0af83010002) (q (ReplayFast.packedGroup 6 0x11416085f3002a2694494891307320acc49e803305120a9ca8291bb07ea2d1a00ac017002a011402385e7178a05c42e245f3873e24aa2f3c6630096198481187011f9d177e0258049008a177a26bc4d712c90e564d38019003641bc90583950bce54722f6c5d30121179616b8eb6850f012c02282870c15177e7088faf094a3ec22dfc6cd2b5d16ee30790e10c19077e301850f0eca077cb2445b98e9619222cbc1a121d20692271c7df048d12c636a826304f5113e04281730df10fae36f843909c612c208ec11d2c9107ce0f9819e820f113c32787652c16498408383ea8b2721b40d14585815a178c1f98d748aff4984056934f27f22284230449382c6140c164839b09261dac38245739a4e23044c245639de206ec71f40cd8e7214043a382c50199156e2c580348a230e342884539867610da298c5d90df1144687581d089df03f493444e982ae178c092413b81ea13a409d4427884e457a275c30327cd13a62b182b889bf119c27495a7022112f698f94de892f12ec9104027804e0142200c86d290e0fbe18c8563048d0e3e1298c1a83cf0dfc1c790ef04ca23440f3826508010e3e877837f015a1b5426d8265260a27441c784df02d600a41f7849708021c8c9fc84bd0a21137e87783bd20bd136e16f816723dd133e2ec8c7e8997178c2df44038ba6100a263c6c50cfe1dca142c16f05090fde31783f723a60fe2262c6e70436559a251d505086d0f5e0b083d72969124e3a6853085330a648a4443782520fee034809086473d6c71981af1dc90b960a981f8845b1d64251411d8a0e04740efc299032647ca08ec11d065608b208ec74f19e22454283811d0eca1d8c35185490a36574c69f857f111644ec3e982e5099616c462786530296077c58842e58ece1d840bf8195032e062c6448c051a0632a44c4826f28990476351911f023a14fc43690af07ee0c7ca9042318ba61b1439882c706d22fec66a420d853204fa0e8c09100d206660078128812304ac5ba809115d623ec0cc89f101222bac0e894f715860dcc9f1905f02562dd451d83a5277e445c6ce86f316da2d0c8f28fdc83a30244575812b075e2dd20cccb7303a2066454241d181222bac09588d716e906660488aeb02562dd41d7837527c628ec1b6911726e62db411888b7158504ae3c0819881232dbc0e88a3b07f60834561839b05922dbc0488b5f0256454c87f82e5168502461918129041a2b0c5b7839b07f6124c5b6923f0bd61bbc370825b059215240488b652b8e2d0c05a90690fc60ab44088161042a412c32b83d7251a44942e385df16e5024691f85eb07f6096c191820d15862dbc0488a850a0640c455585cb2ad62dca1fdc323025227c44fa8ae682570244542816102c604ac5b2432381220cec542420d81220ca45424091812206660e88b6e81232dbc171820d001e2dcc51d832306d2097c1fd9275106e06645b686ef247e18242f58ac313162dac91186131686454cae38b5f01222d920ccc20d001e2dcc51d83fb24ea20dc47080130b96097c0358ac30c123f941d886f30bd62d0c57c8b65206606621fdc39f147508361a184db11c228ec1068ac30c123f941d886f30dde17ac5a18b6d03321854ae4967516c908360948a3b058e08345b68663255108360948a3b04be0b1c91f85eb041a49d49b488ed16e627c49a28b64841b1bbc3a08837106a451c21b830f244604bc10a8b4321c22d7a0e8cb7507f62a820cccb6f07622d7cb2c86090652445cae386a714762a145b68b430e9210140cc816121f62bac3af825f073e20249038b1b16e6495493a81d11069066651d83b1222e2db45428b6f2c0a2bac12f839f239e20dc45d8331033204a205bc74b016d0336066820c87db0b0c123876704e20fb453944b999e2478a25bc06b14a512d63af95b4895706840cf945310da1622249c21b0c8e431cac2421984be1d2410d8218823b1c742a04107a1f205a4b2e82670ae50316062811d020d122633786cf11cd11f61c48b3488af0b14a9844378e824b0a210c1630e620b1c1b4877300ce23c434992b68603316418042138e9a084a20ec2c5255d103606e91d488030ef41e0835a800300048bc41ed800207b20d5c00103550fc600089f287d700041f843e380024e821e6c00114c90d460008350877300046d5438f8002224a113c001044d0e2e0008cca870b00042dc437d800212d21bcc00120f5015e000805686c30004af242d980020b621a9c0012af10cde000952286670004b29431580025422183c00123410c06000912c85f7000425c41058002041216ac00129350b3e00083148573000499642ab80024f22153c00127450a6600093848117000404542978002239214ac00121490a4e0009084851f000484f428b8002423a13dc0010d65091e00087248487000428387672c92054c532422dac922b4443685b0843b097c8e742138c2a295c585420d886e41aa0ffc2cf0ae907e600094aa814b1c5c05241f3a90e030a0ebc23704763dfa0e7c0c3077a31ba0ccc6db0c89064e0009322832307fc0d681b31d41041e0628107066e259c751411d83720cda04fc09f023a07140dc81cd1bad047604f811d1e2a07046fe409f8322064c04f8f0a832706b40db8ddc832304747b24189886613ba0c2c161043904e615388f281f703ec50c400b8bc6002a083c1ad020d) (ReplayFast.packedGroup 6 0x43403d810b153e14042e6873707c200ec081889d0a4d040e1bf826513ea17341f086c10876140413786590e6e184c3ae887d10f2459c431952d112a4b3c964846d0d2e54ac0f881f5012601e406781610522025c8f7937d0f820b0c16b88570fe642ac329810302ca196c3a58ad882cb1b0421d85cd07c211b42198bdb2a1e19b203dc07b1609042e086810b167d01ee086803b153e1cdc2ce81650c4a0784478807b163e27d45a08b2706d21dca03dc1e111e221e442f803b02ca189c54f81f50c4a00bc163810d04de1cdc311843b04222dd428085cd259221ec30f852708da033c175843504461ec489d944b012e01ec338422393ea26ca0f0cb7516662254ade400d801a51520b2c165021a2a7c45481e1259e2dd2108c5d106d2131a0f0cb1f033227d45a04199858e0da48c34165953e04340b288952b7a2dd20b2c2c70e6e167458f89f516821afc593836926961dca086c03b153e1cdc309875d04222dd4280819912b625644f18ae30d8607dc163836704b6101c245919d2cf60a0c11f8443069a026408687c105ea20944018823103e05948b390630fe618b49b483df0f420784186829f0445122e1b382c703ee1cdc619444384b60d9c16381f70d861cdc3da87c1088630cc14142238c82088a221c34d0131101e3338b3e869b0d9c03c8443069906665ba8a9f140a101cb3f819884232a7c311859d166615741ba86070bd228140fb840716f60db41084407940e2efa108cf9304224df40b085f2821727d44bd403b80762cca034c5f12d0d00ee5ba89530be22a7c0858b7500d21d742808bef12a617342038737087600ec0678431223622a444a952b116221fc43d861f0916161c44888cf0f31122e1f086b7140e1e5c5e4944b01c21f042a6848a879f067c858858882172dd40858b3284b322f41b8410b8a022a7c39b86130eba10ec1f085cd0d822fbc4a9911b080e00ec45488b10862225443f952b10f6187c03c810b1332096444785f117790966067802b10ea1f0c2768097094e128446383cf04b2003230fc5010b9a0f8443d814b0a4d0d36280825b058e20941a688371072459c3d590470a4a16ba066c5f7019918762fb8b94802b143cb0a80148b1355442c4461babfe04140cf46078b9a0242099c5eb02660f2a080c0c3013e04040c945f381222eac5f18b328bcf55340d045e5852a04140cd45df852a04922e2c6a70d3e037404544e3852a56b200ac01509c5113e00a844e820f0054083457f802a15fa0f3c01503cd133e00a84ce899700542654285802a0a12180c01506010ade00a82b68b1f00544144535802a356a295c0150c85146600a867289f300542954359802a0d6209cc0150271135e00a89ca810b0054042432d802a0cb2262c0150ee912be00a8d4c895300544e044a3802a22ca23cc01517fd110600a94ce87eb005458943d9802a250a1d9c01511d50e5600a881685b3005416c438d802a32b21bdc01516710d5600a890c868b005464e42f9802a3212176c01505d90b8600a8c7e8583005429a42a7802a22fa144c01518cd0a1e00a8c6084f7005497e4209802a3162005c015001506ae00a8c4280e7005461c4065802a30a2031c0151849018600a8c228097005484c4029802a00a2023c01500e5011600a8c14806721147b6401b838e3ab200cc1b31be1005600a87810065005e30a84af108d005600b899b002a1b5c52d80652382264c00d8623003215244c38679006a1d5c555401b802a01842f184f90de6011436683f3003612a2022c06300c201948994019803225d44b940199556261a00bc437002a1b5c00c899b002a018c030804b002e011403284f90de6454c2209621277e0cec00d8d5d024a36d200dc763002a4efc0d54019802a006c99b899b002a018410480470b3a17a423c848709f2167452d8763002e006c03286f322a609ec6c285190032479a104c01523761b5a023c04b008a011c2208976808f005403084f50bba25da00cc763002e006466b878b06aa18f416782f905c1005600a80338a22163a00ac04b008a082426b898712ca1bcc302860700ca00cc03180611aba182400a8047128a25cc4bb893b02c604bc7518ea7077a1c0474f4209924a261c0198945050e264c0078208850f296c4c186150d722aacb3a833112ee24ec5e282c90eb625ca104c4a3132501260978ee68067249452d8983130e0ebc019801514b6018c030804900ca1d2c10d8fb10bbe1bec3808fb71f4e13141ec867905821e34104800f2b6e1e2ca578b230bd61bcc4ba82c312be24c44ae89bf0d2100ce49d83b30bc900564928015072e17941d2893a802b005401982870f2e24aa143c033002a1e5c1cf894a806700cc094894b12560e64198893e8067249400a894507322aac198893a802b00541538033071a2542019ca5b073e24bc49486db0689005600a8033073e2512019c04b008a246c497899106f61bcc3028607222a0e542f582871242247c48e8927243a246200ac39714b60184032803312a2252c57e838d0e9e0a2433e82c100290e36007894c806700cc15386df068a24bc4d78399066225021a2c3f514b60124022800f2376481ca82838d134624b44ab897912de0a8c30a825f0d760d145c543f580c2019440742a7833226b2019c03305131d3c21b95c5132500ce0328a5b0e9e19f41cb80610092))))) (q (q (q (ReplayFast.packedGroup 6 0x21b4620801d19d6013421685230132212c428888b0fb61604a46854921ce31f200ec053003a49a407f92e717c2144c123401d80b633440268c9508e6007467980530c2e2164020927b129e15242b48cff297233ba020c85900a6007467986170c2a33dc218804119de102c2a493ba808300746798cf7086221d4020805310da016c668804f0a92488424f88ee809f33dc6208c7d01e2467c2b68cfb0a36530c247819a8083014c8fa401d803a33dc029804e803b031c00e815300a621b4023916b01c6066a00ec23300e201bc0638c9500b6334402986190c2e45ac09b886d18fa00740768c41005a12a460e8d05198610d402080b9160e306403e879c818f016c6688053009a186430b8151190613bc073823318fa49a4436801d01da310401684a9183a34146618435008202e460c80c700fa42da064c04d1779016e127828101b630640728c9517c206dc1be8cfe80a70c7c6618153063a339c02d8ceb00a608cc11b8cd104f6039406d81431929014e07e8c41005a054c18f8cc30082014c67b8309009a186430b86150442201c3ff880510ba0504125814519a203a4679843126ea1ecc5f980c10192306c60c8cef260e127c20440e981d20a020a2c14104960c2430c8615063e330c11087ff01fa3104016831d19ce01040298cf7009a17546798c830502325406e8143836a30620a0c3090c32185418f8cc3044220043fb805b19d6054c0298cf70c2632c40fd826f028210c421a8cf31a0a0b041298cd1136209dc5f941418612186430a831f1986088430980fd100e230c4028c41005a016c67581530082014c67b804d0f6603042548d050ea219aa07ec05b19d60c6418f8cc306122f8430c86150c2603d418390b123620b8c65882352629016e18e8ce702a60c7c661805319ee0c2430c86170c2a184c216805b188203d407e8235047208dc6588d0519a246c428d83e7109e201411282a504a2306202dc05319ee10b418e8ce7063e330c184804d0c3218542918099109e214440287db0442089411b82a519a2306406d91f900b504ee216809881fb0c2430c8615063e330c110880110961ffc020805319ee013430b8613006210b43d183e70a3e33ec0c58195192a032c5f940998c2e184c29183e680a70744029809917c20fbc11c94c51a09014e02980991bf1014e07e83090c32185418f8cc30442201c42e80530c2e15242b3856919fe33bca5c840f19e6127c2568c19260e10340cd40fd8612186430a831f19860884403885d0c2e03f42a485670ad233fc67794b9081e33cc24f84ad2386306207ec3090c32185418f8cc3044220040208053188200b430b8a7918fa03c43cf807500fa4e0c60c409997c2026407e8c950a36014c62081550612186430a861319d60c7c661813b044220043e9884b25be24dc076938119dd04ee02686170c2608cc02e823707ce334442584790fd21e3c67940fd8a362f8409d885101f904ee28d805318822f843ed813b18fa0fbc53c413b809a4c7207ec05719d60266296819280b74c7463e4059846e08e466883f51a09015e30b861307d21f6422c87fb19e5014e5f08400809b2f8430c861500b2013464a8149029a05146208cf718be014c1848319063e015c66187f501f9014e0268c95028a317c0a48c4101ea053467b805b02822f8430b86150c261cac09d93ef0a92146c29d8cef28fe33aa026c099009a13bc62f814302e63102026cc7d009a31040a18c5f029633dc04c804f97c20a62026c09900a6013c0268be10c32185c0c5818719f62fcc03c886d18be051c0798cf70f3a1ef4a4c892319d503f630c86130385026602980590c32185418480fd19ee052c0a38c4118be05cc07a8319063e31f46618221100244ec04c41c385c60c0c0e1409997c2062c0c38cfb17e601e404c949908b233ac1839241057103f6184804f009a016430c86170c2a03f462f8143188207f46618221100205cc0fa41fd81fa317c0a18c410636339c0b981bd18f907d663e80f30f3e01e40f7c18717e507860b98c7c838707f465840fd8612013c02680590c32185c30a81c3183207bc07680fd18fa01f43cf880103c107be184805b00b2186430b8615278a4e042a48cef0816216c40281e1844207420e1c05b00b2185c30a80d90dee4f149c0854919de102c42d88050386074618f8cc28387186430a8221061202e400e914882cb21b40c380c2826707bc086c10d038606fc6e3410d9bba072475141039a1a4102052c75b025e17ec20280a480f74864857857680cf1484998403b873e10fc2fa81632cea1c4c383870d0e2a5562007c03b140a040c007806700f629845ef407b940a2a7c033810d02060cc412c8bb5058a1bf456c4067821a2a7c50286c300f62dd4280875d0b3a04cc1b6825906e2196447c88f711e2203444a919d04aa1a4c12b80670b52288c52f81610cb643ec52c8a1f0982290c960857c82670dbc081410d8206003c5ba85cf177d00ee03d803b03ce2c12081c1d11352074454f807b16ea140401d86130eba16745878bdf0252297c0f386bf0b9e282c12c825706e2196455688f911ee2f545ac888316322d7456c92c12b462e3c09983fe80f72a7c03d8b7503a22efc50285cf020501ee03d8b748217173c210407b93ea2efc4fa85cf00f5040e1638bb480f72a7c5dc8bbf0d6e108201dcb75172e) (ReplayFast.packedGroup 6 0x16c0978d0500ba3254110815d01ce04d4661407d8086016c03e405f803a317c021803119d60f449078cff00be00c467583d10086483c67f8071003a317c0df840d18f901f61928c9480e3007462f8043097e017e0e48c1880ab185c30a84290811014e0218031281a33aa020c04300820784021801d18be06fc0dd8cff295a3062027c549008600c4675801d009e317a016c043005a00ac6208bf3030e0102027c54f0aa633fc24b8cee80870154029804f192a010c67b8cf3006233ac00e8c5f0e1a1a1c3838713036206cc0088cd100be33ec29b8701086e0244038874f0a4e1fbc43c88cf11fe1e143cd4071809e3254026916080bf0154029804f192a007462f801119a2010c67b803119d606cc67f88b500be2fcc679804d08ce01c4620853b01ee545c8b08be10fd244ec58483f1196101c60278c9517e633cc23380d3006233ac00e8c5f009a1e3c3f487ed22761f4c43a881b1612043c0c4826f19620b8c1bb8d0480bf014c02a808701ae02e202ac04f192a007404c8c5e80a731f402780531929013e0188ceb008633dc679801d18be00fc02686190c2e05740278c7d01e601545f9802b019e01e43cf879d0fa21ef40388c1901b2011c119805f0f62310421294bd263a285c6774071803a06ec62f405f8c2e186400e8c5f009e31f4079805517e600ac01f80790f3e33cc067804d00de08cc3d883b30866341202ac055030e310202ac01d18be013c63e80f3007e013430c8617005a015428d800d00ea01f460c80df0171016600e8c5f007e013430c80f3005a185c006807d183204443e8885300ea18540df8cff2bf2534c02bc49f081e33ba02ac03119d6063c67d804f00aa0f4c1fe92412a02171c8a54055805a00c4675804319ee063c67d84410466037c0278c7d02ba33cc00e8c5f007e013430a8613092211fc02a80570d1a166c1c985650e9e1df48c7923d0a324f949c5883d1a0a334415894e080af007462f81bf19fd015606f801d18be00fc026861901e600b430b800d00fa306403a80b8809f01640218cf7006233ac027853719f6146c00e8c5f02e631040778cf3009a12f402a404f808633dc02785490d19013e0bc8cfb009e007462f8cff039201569e98c18809f010c67b8cf30c2e185434681750aca2fcc67780cf08ce1094124840b1832214ca79886f2951010e00e8c5f00aa325402180ef01e60784620404380aa325402f8cf30862007462f803f0c32185c027805718fa010c60c80c911121e7403b8058808733cc02a8c95009e015c63e8043188201340ba94f317e6127c038817919f501c606784310a42137a02bc01d18be06f41df8ce68087017c0188ceb003a317c026817318fa06ec60c80431112015c268405f805a00ac0f78c40809f015464a8cf3003a317c0278c19037631f40bc8cfb009a05cc6208521097a01660ba8bf2809f007462f854f009e33fa02bc751259a341202accf30862007462f8057188201540d98cfe80ab007462f802d00b206bc60c804f009a015202bccf30862007462f81a7035e31f460c817f002233ec668817b17e600ac23385a300b1013e0188ceb003a317c2a4855328ca33ba018c6170c26013c0188cf7085a04ec1f28c41018e00c467b86130c2e013c21683e70a3e33ec09d8c410316010602d8c948063013c30b8613006233cc0208c9500ae0f9422c87fa80af015c020c03100b633ca018c6170c26013c21583e508ca2fcc0188c410fb2149467d8041031e3252020c6170c26013c21583e508ca2fcc0188c410fb2149467d801d18be060c0d38c7c8063013c01886170c2601c4682842f07ca010464a80c7003a317c01f804d0c2a184c15b8cd1047e034402f88c30dfa19a2020c6130c2e013c0388d05085e0f940c38bf308d20102038c08919e6185c309804f00e20f940ac875507b2511c0718cfb08d22fca044c6130c2e013c038808907c9031e679808988ca118c5f9819519f501c62158cf300b6015e02b8c9480b7007462f81a7035e06cc63e8c19011233fa027c031003a317c424804f192a016c215842f084633cc6828cef00e231041d980dd013306bc60c4071803a317c01f86190c2e03bc3ce81af00ea4cd460c405b806221440278c9500b3007462f803f009a069c0d781b118fa3064673801119a2034402f8237047e08ec6618d051962078c18d921480a700740d38c5e809f2124018804f00a633dc29180431881014e02b884d0f8221444248031003a317c01f804d0c32185c0298cf300b6030407280d901be017c6688c1917e6016411d92ef00ee330c658826f0f3a13ac0778c4080b7014c679815d00ae212442980310c2e185402d8cef0812127c25292e51831016e428801d18be00fc0268c1b0466017c06a82ed19a1014e0ae884f00ae013c28d88a50c2a184c07380470b3608cc3a7866b00a5015e215842f19e6014e2c78d04809f21443ed801d18be013c9988c40809f21240188043803a317c01f86190c2e061c0b98bf318fa01e4079879c8083062c67d401d80a600744368c40803b014c02084ef18fa03c400e8ceb009a18549738549008621541828cef0ad233dc29193570275010e029804109de31f4078801d19d600c430c8617109604ec67b856900ae33bc292804319f61e7c03c818f17e5010664a8053008233dca37894f18fa06b467f404180a6)) (q (ReplayFast.packedGroup 6 0x1d6c5c140198392006209acd1101361bfc09a81c11bd606f44b041c1838e070475741358136344437f8563026906460c882ee847f1b9c3a5949484731d6495940598a22016202bc51100ad0106288804080e3144403840678a22019a02dc51100b508de28886ae80bf144402f42358a221c62119c511091908b628895f48133144404c42258a222762111c5110e1d088628890548433144432f42118a222f4a103c51122950816288938a83fb14448cd41fb8a222bda0fcc511174107d62888ba883e7144456341ef8a222eda0f1c511173107862888aa883a3144454e41cf8a222ec20e2c511177d070e2888b02837f14445c341bb8a222cc20dac51116a506ce2888a508363144451b418d8a2217a20a7c511140501ce039826902720d8c229845501eb0b7c01440d58eca0a542ec8124818b144432a409f8eca14545a440318062063404f80c528a6066c0a7832906320352018c09f018a21b401840d58336035407a82ab024906b698390cb166906a621f837111f223c42fc822c834f069c0d48d8b04ea35fa0d4c27d04f23e120d3cf8d1f7609dc6ca419d8a2226220c9c31d070900fe01f91c283130a54a4f824682ab05540fc40c789fe1cd40634187871a0b6c0b785b50511035e2eb80d6830b2b3c19d95c702fe28745608a67156602d434e85fb24ea20dc40a886b2bee0fac4e6808b157105fe2888ad281a71bbc06940dba09e55dc06d417183ee228c410841282b3184c48288dd08bd051e3ae814682a74b14a43819c8297052c26e8f6d0a4239b20a8c1a91e39022e1c4857e806f00dc094404b8e72480a01cc7590872410c20140378a22135405381710a2200dc3cb803914061b3c02582af28d605fc01b85110f2e00e450186cf28d6012c37e84f7153a054c58182c713521d8c1cb83b1077e29a43d7874125520a045d8923f0dde0544045830f062208540978657170e420c14986030012073a025c0370f2e144401c8a030d9e13dc0a98b031352012c1de82bf222e2ec4553832d14d1012e01b851109aa51ac27b815902e2054c025817f87920764078c1db008d012e4d487630f0e0ec41df837d0f5e3594045804b0b5a14c4199403982e2144427b879702a62c0c12f86e1153a0b1c26a80370e5a26a413786bd06ce0acc006918303e2413c59880f102fe0ec453487af007212d427d845b1f7d05fe1cf8fba81e30ef42f7824f222e0d0407894cc82e314443cb89a902e22ec41db911682e3144427b87970712280c15986bd13520d940a98b0304be2a7416380370e5a18fc89e8a690c121a5c8c181f1299a094c31c41598f2e14440a98b0313523f9491f8a69154e2ec20a9c7970a222a744d483af222e2ec433184f706ea054a01bc7970a222a745d4803700ae14444d48797075e445c5d8866502a60d941b9880b1405054e4d49373199a29a201bc5110f2e2ea44d48b0302a618241d886a50de61bbc33b8036802f10fc2818016806f1e5c2888b5309ee199435b84d5007600dc5cc91e52969054e288879717522a7458182c7135229a43a084f707322d9c5d88151061e0854120955e82a348fc2f586ef04be20ac413922320962d4c94095c7173101362f8874d0eb2124c3b48146804b1b5405683890342068c0ec83c703b601346b1849b008e0814103802501120492012c02502320fe2079c0f30b25052e26e851f0a4a39c20a4c02904123382073c0e7008d051e164839b0a061a3c0348503257902ee20a80ba828b0a8c2ac4143aaa207ca099c6e10dbe284200dc1850266006c6f441418a222dc209ec15f0eaa166209dc1791af904d67958f250dfe3c62088c0e5003b0074879410f8c6a04a2013c0272911043608681cb039a07146de40ff9c2a1c0471540fda7c618ea07bc16f06a903ce277886d034903c634b860881db354c6b481af1ae503a676e87011d9503961f986cd21e64d6c24d40dba7ce034a06cc6b90075035e22483590b22475a06ad487258a066a069c4190cad03463098733058e1d7c27f87f30331033e7d68fbf054238aa064c5550b71031e3af83a0802b1d9400a40bb8dde364a05cc3a504310226056808881331e041c340898bc61312043c0650c9901f63b383cc80f316440234071833636840d2406796a62e643f08b0280bf2e7c58687e116b5017634e8a1c80b71c3c567405389de014a02ccbb30f262ec202bc4f7149901561d2839b1445014e1ae82df24d1013e09b813d0a2603fc1bc404d815a06ac1484043815a132a020ca050f26280a01fc5c505f500c6a29819a805b04140b8401d89e2011a006c043008231040298cf7009e016c64a803119f614840068bf302ea016463e400d80a633dc0208c41006233ec290804300b63254073804f003a317c077802d007e013430c86170c2a019c00687d100ea01dc4298c19266a015c05d4031808600c4675805b192a120407384f5093e014c67b804f003a317c0208c4101de00b401f86190c2e18540c78bf300aa33bc20788550f3e01e40bc8c7c80ab010c25d807119fd014e02980551832470c02140538086015460c805f19de014c5f9801d18be010462080ef005a00fc30c86170c2a127c2618cff0aae103c42a879f00f20f1463e405580be33bc0298bf3003a317c0208c4101de00b4021803f0c32185c30a80770f4a1e7c402885500fa127c20780550812) (q (ReplayFast.packedGroup 6 0x2eb405d8014819b020c57f80a1149a02dc2f58061073e03345c185fb2b8e2d3a066c1ef06c2143c54c9619067102de05080b70bd6434412040b7972a020c57f81ef0e6202dc5c180cd28262b3a066c0b72cb2028205bcb95149a02840418aff00c2146c21b81ef0006454c1cb8b4f2332227c8889275153202dc1958ace816f14040418aff149a097c030903081432ee40418aff00c207bc39884d315320da416380a1159e27a41ce874713fe1a041da8501172a0e240418aff03de0da40308fdf0bba04542f040a18a360cc421b408380c2020c5dc80a100922e540668505153101261ba80488107146c023843680c307bc2e78b950ba62cb42e580832c1a2e0cae3877100c2146c21b82e10762293457f8acf22ea0b240de88351316031c5d240838b9607bc2e78b9505c2018428d8a13086d01860f785cf172a174c59684490b96146c21b87310eb2020c57f877100062ee405589ff016e2e0c27f833b00c22a6205bc1ef0b9e2e542e98b2d0892172c0418aff0a3610dc0018bb92cc20e4cae880b70e8e086205bc3a302c207bc05589ff11b2444448583810dd22e0cb308b4e8157112491e838927b20112041c16f027101e633786392a321a5c32840618e8a0b1c40c40238e8a120a00ed1c5016e00741f985e3027a151a00ec023088a413c8e2824d0bc6047c00e402380f202dc0118061209e4714126867d02821bbc06d4023804601e608c904f04020362023c3af0005008e023904f238a0934030820b004602dc1f9813d09d20ecc0ab80e501561a9424e80e7277e0dd404240638dca0da41b589c4808f413c8e2824d00c2082c00f80d7016e0fcc2f1811f008e02ac24e80e701ba182c2f3817d02a60bf2030c5e3209e080c8e2824d07e61b34085938f0a8e1c74286806100c643cc24d80e3010601e402388c9211609b2085d04f04064714126811b0242018c08840b7816e1d9c08582d10555042e05b87670a0e471482791e306f6162c4648ddf148102de28380b681b3018c2f1858501c902de366904f238a0fcc2f191e3049a15142c68123008e02ac24d869b0896111c16c8188814308cc0a0407b81320712033c5831ea9017679b8e03035e3b0a024c2e102de04b41aa402186da27fa002c3171269000e02e8021000a445c0248003170628fc5c0833b151a01ac1988ac480930174010878b0de6445c5178b4f169a0cec53e806b06622b02001c021222e0124525805d0f160014033833b00060da439982c7006a1d7c3c685eb01420e7c4718837106a205443584b30aa2152c2a98331277631948a1404980ce0cec02e86b900421d7c3c685eb080a01ec50a82c70e66005c5228021068600143c586f3222e1d8c198820d083e01540248184802f1d2400b407b80420d0c0029621014a0cc40c24067a22e29345d680a50455017619880050f161bcc88b817f036606fc0da80a5039d0086002878b0de6445c01095b714462bf45778ae5014a0cc45594021ac4200163c586f30f1a17ac88b95c900ba001457e861500ce2bfc5728af306760cc40108a731566024413880b680cf01740e18005ab9200145ca878b0de6445c1988acf149a2eb41ab8b4e800b0cecae4878b0de600140e88a1514fa036454840058f1a445c2f5878b0de65724122807b0042024402e8763021600141478331073e002416580bf0186176c0ea836900cd042e1cf82c70eae196419881010d7249d40858837117611ea080c1cf255205fa010c78d048a0174ae4878b0de6445c3b1855b0a0e15dc150856b215e008468d83352cb602fc080407b8366291435c83690216058c21e80911456156c2f1807a848b1e343b1837c80bb581402e878b0d4e096202ec05d06ea4f8c969878b0d4e0d6c391878d0de647949228697222e0f2419f93f9035622b4122858b0eaa165c2b9824b025a1bec31842a1883615d2125c573025a1bec51942458eae15d48f890af299501760ed804480ab015402e42338f020866198805a8423004c52941e1859a29320aecb05074e070a04cc0990251051600684b4825704ac5bc40f78bd603dc1e5410f825e03c65c48793037d017e02f833d02ba03c202fd25905420efc0ea83c3021e0cec01b814100ae1d8c3c695c922a61e2c2af82a70d2e0b5402f863904f1043e15783c305420f1c1df857b03b60a941258245067a00dc0a08057043204a488b91530f160e943a092e50d2e087c0a2863903c21dbc0878ba5258e1ca20f0d117042207841198cc8855f076c19642a589f23592150c755077e4c3488b8140832f371476482a11d9506562ec85410b8605f422741138a7e091c4388197032a044c0f642a3867e146405482910342085c271853303110a7e3378756852b180c7f291f5184d0a4e19d803685134afc4838570815f274c057862a84f32e945268b4f172a09e457f42858bb214ba141c1a50772066a140c3c70d8d012e27f87450bfa012a063c613018d09f6378898e8143127cb0488d323ca4b9405042798d7e00ea0f5cf391d8a06bc702416d83d614242a09393052a0a149f9400ba1f205b400542758ba228b456e803b162d09668fa963d23e503f61bf924f19da03f2129c37f0521029610d86e70149094609788db2a65093e30e824122a62ee2120cb950bea2d3a0e4cb330bda07120e3cab90ba605fa0e0c04113fd06f65a78bad149a) (ReplayFast.packedGroup 6 0x59c01482bd057e47d415280ba8033008400d813923ea0062010c0110037491c1348139008e0dd4024835d06be015c39182df0d4e00840ec938300a6006c01880730c1a183c05d844d082214d4a0681a30a76034a018c375009200849c183c70272014c04d801b03b60d7c34f835d05be015c923826920be04d4023818b031e079401883d11a96532c22881a70186183c308938d0165030e09c837500420f1c02480312706014c00d81d903b612ec1c7810c8167006c308853d0aca02cc0eb822f09ea07746888abb0c6d00c61ba81390042014c0249383003607640ed83c706be1ac4353835d05be1c8c02b804707b600c406184d9021a183c30885d9024a2192061c37506be1a9c358804900424e0c09c805300360d74391805707b61fec018c047072a120426c860e80430dd41af86b10d4e1a7c1ae82df0e46012402b905f02721d9c018813b0042066ca2980c3026e29c403683db091e089a010c37506be1a9c09c886d00420f2209dc1a1033e514c0b241398662007209ac00b008e089401b83a50662088a018c375006104b64b1899921b624e2095c1fd0389049e008916b0229049633a827a824728540e88bd115210296281816321a217ac001839705924a0c41392a2804b174c0e38a2b162a0294595401980320092090c1a5260e2c72077c2cf1691034e06981a2803303bc00c411f91be329a00cc0191b8e06dc75a410d826a002a00dc10d0035046e1e5860d004b00940e94119836602d40da402592e2147200ac0150712178c05683c71a5200941318267019900562f180ad13be047c08c80148113142492a8169011104566af8db1278e3aca088cb3501eb03d4148410b9ace06bc6a84107966a0a443dc941a81eb1ee410740ef803206e40e68dbe81d7000c00e40e7838a2a7c50289db175503960778553084d03760018036804f0e2406e829108fa009c0898533042e31241a8820e81bb1b5405685e30992358c24d40db814e002a044d2610712022408393f881b302b414140d5acc2022a069d55b2baa0492066c17902e6017c29540bb8a8615d4208860e808f002c0238036814318bc2b0405785ba03d2024c16b253100863b3835f01861a7c18a401d806e002e010800b075e011c3c5911700ae1a9c3798bad15062d3c1ba92d5159e02d49f191e5074a086c6ce8e1080170124005859d00420074b2c8acf03de013457f40499706007605d80210ec6002c2ce81ef0a0e454c127801d009211dc5748a2300060cc42c58ad106760aac1de83bf076e064c53b8b49001206a415082a313ad01260f780490ede00848a9800b169e00ec526401d817600848a9800b0b3a07bc3b68275003a09e2024c00b0b3a008412781ef00922f441cb800300ad01260b18048813f055c06a401983960062041d649136d01fe1bf818680931c241a586850e21010e2b5841e80432ee40f792ad00420c24119402180421e0404140218042141c56783a90f02002c2ce81ef0a0a22bc54c8ad10b160cfc32c804315fe090c03e860f082e42745d640438e8e002c0f7816306d20bcc41d81270dc6574420b8bac80432b3c021800b0b3a1e0430685f703de2e0c457812f00fe2bfc3b383750676083454c81e700423b8a021c00b0bee1e040f78b83115e2cb4281966906762a64399841c802b0e24021400b802a01245ca80bb0016028423a8b8315fe2d3c06682c9149a06f405a86ed04be0ab43f1821507ad005600a80dc8093027c05d4015972a012400a409f899e2e52031c16f0509005652680a106762a940318003072e002c00a81ef013e034c5b18a890e9a04bc8c2927481a7002c5c1806301420c245ca95c706760a5c16580bf126a027c00183b700164eec1de81ef025e4a9c0cb409f8676018c0508309172a571c005801515e22bb45748297014a027c49a80d315f9018e0ae8bb90106002c5c185fd01421d1c1648b95050a05844438a4c80172e5406c80150256133c05080db0c02143c18480e50b161d5c00585d90a8248c443681fe801702842eb80db0c02007414b82c301b207bc3ac800b0116018c5dc8b4f153227fc5d283bb0e8e056486d40e581b20372005c5d70a1e1d94936800b051d036e06c81ef115e0c2406d905123ea592206ec8af03dd036e06c81ef01b6162c45740db81b207bc06d9649115d036e18480d903de21b445791d30b621d5a06cc0bb01af1764af340a181422e5405d8acf0bb2036406b81ee81b30ec481940d7866222ba050c0a1172903362fd8b4e8177005404840b789620be2050cacf0eca00540f78b83012214241f18a992c222bfc1b480a1177217f43a281e081431d945c18015012214241f18a992c222bfc1d8803f08ea04a45a78a4d03de0e7c12f86ed24ea20dc1d688bb002a02440f7861512022d8432c942b238a2cb2041c0150255018600183af2b8e0ef414a95e70a1e180c613923f0af2479420d813b0bba060c27980eb0089005600a80a10a3610dc01fc3b10005005600a80b7149a02840418aff00c2146c21b81ef0e622b3c1cc803f0c062e0c53f958c807f2bfc5268acf073207bc164815b13fe1d8cae38b4f016a02ec2ee92610daa00fc72940bb84be07bc3ac8b2d022a442491f8bac802b02dc04180a100c2033457f8a4d159e0e642f5825f03de1d64ae38b4f0bf62e0c2879619165a045400991091532)))) (q (q (ReplayFast.packedGroup 6 0xc8c1ec80e300e6030401e802500ce00a419d83310e9e0cf40238763029a45843f487eb227645040038dc50e8638a402184f3053e1164230809d279e25f2003c02b035e0c2c00382b522a900c601b8331067e013a014c009006e007c198833f0ec6434419b8b1d23ca0642012c035003e0024023876322a600dc0af833d0eaa000c198833b0b160184027838b077a186c1148595031a121c39f828300d62c7200fc3bf01d50026149805f001200c401280530bb2007c031818f030601b4279806f0c06315488c802880df0024029801f00c6060c0c7878d05fa00dc030911880db1bcc302935d27d5018e02f800900c61814037406386ca002402985d900be009405286030b6e018c1de83c70502521c0384063814a17ac023836500be0024012802100da13cc00f875900261aec018847d0522182406c8063212e10e405a8c2107d6384c70e826110cd029602f806f818a00da00fc36500be00243b19453014a02f405f90cb24a206b4037801f08aa03d2052d5c70011014e00495c706ca014c972945317b1014e004805f004a011c01095c709e600c43b880d301b100963b1808b089217743798605016d002602f8365001200dc3c08047004a02b43b18003002a03143c383bf09c6014a004c03700060e5c06b80092cb200d402381fb014a2bbc5798a7314462acc281873304e21d3422b8afd053e094457d40a586d22a3454880a514cd0366572836914f9035e004805f06ca00dc00180470ec6182c3c480c5035a028c17283bf005a0bf2062c0030f120ef423e406d8dc204cc1b48a2280130d9402f80470ec600dc00183bd0762035c148806d0ab6141c568800901de5224089406d86ca017c01b800307620ef406b8291212e11f48a980470ec6036403681db01be081c0c680c523ca0f3a06fc5df00a503660228036818b13cc0628207031a369c7e88fb9065e393206bc05f015300dc054804481a7393405a8063a796288a02fc0470339002600183b1008e1d8c15580450bc600240ed965680af00dc031805f006a0cc43aa83cb24f600d402b8f050dfa1bec76982b71df9018e02f80350c19017e5368041827a00d414281690eca00dc0aa85910a12018c053805f0662091c1da86cb293e01041e081ab0b92067408a4041867a0cc402f803507920e240c08041022e015c146404183d6265c07682770081033e9d2838103e5033609a86ca8187125437e86fb1f95028600e860f023901a632781b480a71b5406c404d8d760f8488d86fb08d900fe3ac85030e9a47f4b34403b8c02193a012c1c50043004c35d8021004a00ec018803f038606fc3af83b12bbe13cc0da84390bf604640d983eb04be0e7c0818866807f0ec437086df2bbe06c201dc02500425962012c1c302fe0b2401081bf00260e6c01281b50bf604641f58869228e4a8a012d5c703c600840df817f002610ec0e1839b0e9a04bc0a3859f00d10086010806101ae10da010d15300261aec0e181b5036600ec0f140138376004c0508b328027030c56e80130042002c5908037007e013455c402195ba004c00586b922a628ac01d8b1480272c94009809101ae2b7400580130122029c53d8369006e002c01a847509e6176405380310ec60a5c001803f059605b41de8a2b076e02fc067401380161ae456e851b086e000c19d8061072e0ec451595c714f62c8412f8013162a49d4012802100a620da061c0a1008e2cca05dc33b003902ce03286cf05164e6463684cd0c66028c25740a18376026e3c9800a80e7042c6b8406b8f0e000a02bc10f044501263c989aa806300c415d95c70092015c2de85b300d6026c039814281371384018804900ae16cc28a8509001600d421b809b01be128a04dc49d0b7e0fe2039c06b0a1210dc2d985bd077e03ec0cf406b8a1201ac21b4057801600c4270926100ae0f1cae385dd24aa05d424e92210b7e112424c94f302e629e40bb803508b2011c04d833b033a01ca04dc047014210dc09495b9014e312c0ce8ff11d1e3fec7ff80e51dc901ce270870101fe36241248fbc80af002c01b805700d70edc00140578062495427092610016571c01b804709c21f2c06e83bd23ca08d4074870101fe06bc7a14049809258640184049806213848e98437001600d402485dd24c21efc28a95c7008e1d943ab805702ea05ec11a82e50241015e224849907ee1272024c5dd0f7e06049aa87888063571c00580310092029caf74049801600dc018800b008e0b8c2ec846b045a0da4284876503be156c12380490df203e4a438003077a0ec41908841030a0b2c1db812f017e065a018c00b045a1ae4023846b012200c439885cb0a7257bc062877311e2418c83088408063579c28d80310016011c2358437045a012401f833b10820e0c0c295ef018a01ac8ba95b3165620dc58a802100a71bbc9114049abc22c82018c3970053000c21b40218bf6571c58a401b877e004200cc793029d004600883c7003a006c09a804706ea01240b7817902e605d49f1833b019a0cf407e820b034e08147ef8e9100a63e62008c9c7003604e402383c127c60064922801104d647d418095cb0235006609c83c127c6008400e801b026a011c024816f02ce00a400c860d041200c432585ef23ea07ac09380bb0b16556c08f805385d608da018c047003605bc00c860d078201249f182090272) (q (ReplayFast.packedGroup 6 0x4954b0580ad02c24fb40798131232a06ac12a90ec804f000c00683430d96001c21b80270fca000c01881c4804f0d4c0038437067600341a1809b03a20b2c001800d06861b2c1da81b3043a0584828801909e602fc08c8e36803f000c006800701220d0c365801f004e026c0018001153e28140fb800926d1009e0038538803f001c21b817f0676000c0a781c5000e02440068343000206740e88ed903ee1dfc41b90db22ce06d496796610025001e001850f001a0d0c3b280010c46176400382ab0b16268416180f90e164e4c3ab83dd0cb20bfc9ce94b502c205ec0be83310d96592c19393db001606740f48349106e459c314872f0e6e0742003c00300760034000801f06c2001c0138a9f140a588c99e4027a55a0e8c00081d1004b4cf40a740078252003400086130112004c36080250e76009c0da800708720a240d94027a55a009600180010d8200343af8613038a2d5454f843906d2294c12f90610dda42ea00fc003025200ec006834300021b2c00f86bf01322b545aa80db0a2e4a441b48a0507120224009843914a61bb40a2400d8006003421b8129099e4ac2006c139001a002c1ca8013099e02440b7837506aa17ac17085cb026a0094013833b000600041f0862301ce00a448391670f260744823814e80531b743c980ce804f000c0128001072a004c36084cf01220f8439a837502de0d542f582e10b9604d431183450c02039c51c83fd004e196431488a911fe4e94111402786ea05bc00084cf072a004c04883e100220d5430084f3077a030a012c011077a006c1ca80130002133c04883e106ea05bc1aa828705c216d43b286232be6136c0128601004e1d5c1fe82992a2e2a2c9838216804f136c132937d07fa041c051930702922a2c9fe807c804b0b6c26d816f027e49c412983fd28a62a2a006c00302b900060068331000622bc000400d801a0072010c0032c490036000833b0042002c3c9800c802f1424012400d800600343ac8ad5153e1ccc16280291712009c5cd8503005a005a018d27514a500b6001803115a9005e00180291712009c5cd8ad5153e0b14399800d00161ae43ac83d516aa453c00b8bb2804f000c0148b89153e00341c4800b005a009c1ea8b5509e626ac5d98405006a2c141b4841f1fd900d6001807f0dea1ea2013c00300522e2456a8a9f058a1ccc006800b0eb2009c018ca5304fa084c5d9402d800600a45c48a9f15aa003404581e704fa2c145298bb306d202e2014c00d005203540018029001a1b3c005802d00fe133cb1787a909121bd2016c0030a1e1d9454f8ad507122c141b4802d0b96072482989a10d9613cc4d581ed077a3f6a016c0030d720b9a014c003153e2b54006800b0d721d3c0168029006200d41738b04806b000c3a78cf107121d9c26d80a105560b740088065077a1d5c3d4821f18da02cc02880a3010d00c60018b9b002610ec3998ad507121d640488501031a12245d986150e964a941188899160a16bc0b0801b095500a60018a9f03ce2c140668210801b000c00586b90e9e00a4015809b153e28141b68031026a0dd4529800d0dc2095c01a8b9b005a0dc447c880d102a303413f9585002607c45d984b900f100d60018375001a0e540b784cf20a2004c048803916a900c6001809b153e281401582c50e6600a4005874f160a01540ad93690b9620dc40a802d20a62d548348a52805b000c5cd82210b9e12e4048402b8006016a014c0030016088c0058793001600a433780570ead00a60018b890e9a2a7c1628a0500162ecc0148b05026a294cac2821b1026451c45c823901920c4a014c00300162ecc25b8a9e804f000c27e84ff0122009602081948043002c0018bab0f2600060fa800106520cec00f4019a0a248441164001800600840bf81b3001600dc00081c5004a006413e81cf04360e2406681d1058a1d1c36e833f0202196437e830f27e22a9c8a3815d120a1d9c0f38785066e03dc2f58082804b000c00081b300420334005803703a205fc16281c50e8e1b741598257047e523c02c82150755000600181b30042033400581d102fe0b140e287470dba00940a782b304ae000c01b833d047e523c02c82150cde48cca9087570d2e1a8c2948639244248a400040258006002c01b80210712009402281db057e0f2463683b4804b02a40054021853a000c0e287950015007e001807a8013418c0cc4007800617ac09585ff00d1000e00580dd076e000a002c0c71069000e00f8009008e1d8c01b833d00060cc419d83bd006200148a995c7000e02bc17b8c490dfa3674191808f005a01d40468081022201cc272805d04ee08ec9d985ab032d001e0048037000a571c01485eb00060ef400f833b06620cf401280470ec652b4a2982290bca593c0d0819b0b96042427184e9004e14cc010962707da0bc40918a72800b00c40148009006e000c1de801f06760cc40238763000a03a400391e5260e02fc0d0819b0596027c27182ab0c15001e17b80ff0e0206bc7a940058062002401b802900d6000c1de801f06620cfc02391c3015e0bdc37e832307b203040718073000e37bc03b8035012e1f1440e80951e7e001493b8d9d005641f201ac009006e1d8c00f8105005201ac00183bd06760cc4023826f0a162724272802b84ba3122003c031001200dc00f91c3067e000c1de82f70dfa) (ReplayFast.packedGroup 5 0xaac16e955d26de2eca004c03700061e4c000800d0012000c3c9800100220ef48778a050fce006c1ba87670c46178c0538015153e008428381f70d6a3e0a00ac00300ae0212006c003000a0032003c003000a001c006c29b03c5001e0068091003200540018001002e071435f8007000a0884174800d01b6024200cc003002e28140018017038a0dac12d8001001a024400382c900320d1c831800b0006029c85982368033000c00383090199005e04d8003001a02440038017002a004c21d800101b6074439b8747073a0b2400281f90c26002c35b86dd0366097c5478289275a20dc2d2834e802f001c06d81d1073a0094000400d8006001c164800503f2000430987350a0200343a38847228620d4482801703661bac12f8571119a169c2d0800a802f026c006c00300022cbc28d80098676003a003c007027205fa003c003013604e456a4005800604e402d80030002001400c81f7000e003400e8091002e2e240df80091059005e001801d01220004002801903ee003412d801706860b8c0ce87370c261d3427f80d1133a071200ec00d0032096c00b8343000a0b8c0ce82c700021cdc28485d902e220d488640198006005c0e04005803a0cec0018019012204e400b8007001a00045338a9f151a07444e180051059006606d8018802f02ec0058037000e005c048801f0002001c00b80910e6a008c2f680290025008e0018001000e005c048802b00461a4c35b800d0c2603c411b833109fe0334111822507221d34013848480570f741f0960b0025008e0038017004600a693084d70115005e00180168047004c0488003000e00343af80010c2603c411b84ff058e00a40e287450046211c4309167009900a635b836918162f2434a88f8804f000c003800d0ebe000430981c5037e07443a284ff058e0384139401f8006001c00680010c2607140df81d10dba012a00cc003046d001e00384370662000c000800701220fec21b8549001a0d0c31186cb003e009c41b916710c600a400983fd07c2446c967865903e200ac2e5801900160ef41e382bd057e199c68484f92002053489f84e7019611ba00cc0030b96004c1c482910126060c3a9846f0016012400c402b8006001c0488027106e459c0008623001a0d0c21b801f0052004c88d92cf047a00bc0f8865907c2143c1fe91111216218c1c486cb0e6a414c096802d05224d1c01593070b8e17042b2856f02f605d4169814b00661fc4504402d812200041f083bd2196400c71a85ed023100ae1c480010522087c049865100164e442388b4c8053000c2ee83b50155009e015801f0712001c21b850f001a000431180270bba))) (q (ReplayFast.packedGroup 2 0xef400d82b311aa0aa410a80b1023243842dd845d21ce05447a6400d8006071409c817f0e8e06cc00883bd0ece003400281f9000243bc05d801303a24aac518809109fa140c12381bf05ba55740504009800604d409c8767001a001400086130e5e1e4c56a8a530012004c05d800f153e0b1401f8b890142) (q (ReplayFast.packedGroup 1 0x5fc0d9812b0dba4e94483890511764dac0e7800f001a053a007c003001204e40bf80010366071436e8135000a04ac9d2890711764dac0e788150022) (ReplayFast.packedGroup 0 0x58003000e05740018135027200140008009038a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36846 : (runProg 6 (evenMask 217) (s36846,get4 s36846 0) p36846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h92 h96 h100 h112 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36846 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,Z7771,(R u1 Z8 1)⟩,⟨Z897,(R (R Z5175 u48 48) u112 112),Z897,Z897⟩,⟨Z1773,Z6014,Z1773,Z1773⟩,⟨Z2438,Z6947,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z206 65),Z3718,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1100,Z5371,Z1100,Z1100⟩,⟨Z1961,Z6260,Z1961,Z1961⟩,⟨(R u53 Z2722 53),Z7114,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3881,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1325 92),(R (R Z5569 u48 48) u112 112),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u57 Z2089 57),Z6558,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2879 64),Z7284,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4654 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1535,(R (R Z5797 u48 48) u112 112),Z1535,Z1535⟩,⟨(R Z2264 u48 48),Z6798,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3211,Z7495,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z7815,(R u65 Z30 65)⟩,⟨Z941,(R Z5223 u87 87),Z941,Z941⟩,⟨Z1817,Z6077,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6978,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z258,Z3746,Z258,Z258⟩,⟨Z1135,Z5403,Z1135,Z1135⟩,⟨Z1982,Z6326,Z1982,Z1982⟩,⟨(R u117 Z2742 117),Z7178,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z482,(R Z4224 u87 87),Z482,Z482⟩,⟨Z1378,(R (R Z5673 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2149,Z6618,Z2149,Z2149⟩,⟨(R u121 Z2943 121),Z7353,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4694 u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1568,Z5837,Z1568,Z1568⟩,⟨Z2300,Z6853,Z2300,Z2300⟩,⟨Z3321,Z7554,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3603,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5281 u87 87) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1887 53),Z6129,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2622,Z7009,Z2622,Z2622⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5457 u48 48) u112 112),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2011,Z6402,Z2011,Z2011⟩,⟨(R u53 Z2759 53),Z7200,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z546,Z4364,Z546,Z546⟩,⟨(R u92 Z1444 92),Z5707,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R Z2185 u122 122),Z6682,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3003 57),Z7414,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z719 15),Z5077,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z5854,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2342,Z6904,Z2342,Z2342⟩,⟨Z3375,Z7649,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3674,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1039 53),(R Z5312 u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1933,Z6194,Z1933,Z1933⟩,⟨Z2670,Z7047,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z372 68),Z3840,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1282,Z5530,Z1282,Z1282⟩,⟨Z2030,Z6482,Z2030,Z2030⟩,⟨(R u53 Z2810 53),Z7253,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z599,(R (R Z4526 u48 48) u112 112),Z599,Z599⟩,⟨Z1498,Z5755,Z1498,Z1498⟩,⟨Z2217,Z6740,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7456,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z833,(R Z5134 u120 120),Z833,Z833⟩,⟨Z1729,Z5914,Z1729,Z1729⟩,⟨Z2391,Z6925,Z2391,Z2391⟩,⟨Z3462,Z7738,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,Z7783,(R u1 Z15 1)⟩,⟨Z908,Z5186,Z908,Z908⟩,⟨Z1788,Z6030,Z1788,Z1788⟩,⟨(R Z2448 u112 112),Z6956,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3725,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1113,(R Z5378 u120 120),Z1113,Z1113⟩,⟨Z1965,Z6284,Z1965,Z1965⟩,⟨(R u53 Z2727 53),Z7132,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z440,Z3885,Z440,Z440⟩,⟨Z1341,Z5576,Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z6570,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2917 57),Z7297,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4661 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5801 u48 48) u112 112),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2268 u48 48),Z6819,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7506,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7837,(R u65 Z34 65)⟩,⟨(R Z964 u87 87),(R Z5234 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1828 4),Z6082,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2581,Z6994,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z268 78),Z3775,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1153,(R Z5413 u120 120),Z1153,Z1153⟩,⟨Z1986,Z6340,Z1986,Z1986⟩,⟨(R u117 Z2747 117),Z7183,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4236 u87 87),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R Z5687 u48 48) u112 112),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2161,Z6634,Z2161,Z2161⟩,⟨(R u57 Z2948 57),Z7367,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4714 u120 120),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1572 15),(R (R Z5841 u48 48) u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2316,Z6871,Z2316,Z2316⟩,⟨Z3335,Z7576,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3632,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),Z6146,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2639,Z7014,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),(R (R Z5481 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2016,Z6422,Z2016,Z2016⟩,⟨(R u53 Z2763 53),Z7217,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4407 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,(R (R Z5725 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2189,Z6702,Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z7427,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z723 15),Z5090,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5859 u120 120),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2347,Z6909,Z2347,Z2347⟩,⟨Z3382,Z7658,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3683,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),Z5321,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1942,Z6206,Z1942,Z1942⟩,⟨Z2689,Z7070,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z379 68),Z3861,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1296,(R Z5538 u120 120),Z1296,Z1296⟩,⟨(R Z2052 u48 48),Z6534,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2820 53),Z7259,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4563 u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1507,(R Z5764 u120 120),Z1507,Z1507⟩,⟨Z2224,Z6755,Z2224,Z2224⟩,⟨(R u64 Z3170 64),Z7461,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u65 Z849 65),Z5142,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1737,Z5966,Z1737,Z1737⟩,⟨(R Z2395 u112 112),Z6929,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3470,Z7745,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,Z7788,(R u65 Z21 65)⟩,⟨Z915,(R Z5197 u87 87),Z915,Z915⟩,⟨Z1802,Z6046,Z1802,Z1802⟩,⟨(R (R Z2452 u79 79) u112 112),Z6962,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨Z225,Z3730,Z225,Z225⟩,⟨Z1123,(R (R Z5390 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1969,Z6302,Z1969,Z1969⟩,⟨(R u53 Z2732 53),Z7141,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4162 u48 48) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1364 u28 28),Z5585,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2123 121),Z6581,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z7302,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4666 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1544,(R (R Z5817 u48 48) u112 112),Z1544,Z1544⟩,⟨Z2284,Z6826,Z2284,Z2284⟩,⟨(R u64 Z3265 64),Z7525,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u87 87),(R Z5262 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1836 4),Z6094,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2599,Z6998,Z2599,Z2599⟩⟩,⟨⟨Z281,Z3782,Z281,Z281⟩,⟨Z1185,Z5419,Z1185,Z1185⟩,⟨Z2001,Z6361,Z2001,Z2001⟩,⟨(R u117 Z2751 117),Z7190,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z517,Z4272,Z517,Z517⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z5691 u48 48) u112 112),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2167,Z6654,Z2167,Z2167⟩,⟨(R u57 Z2952 57),Z7392,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4728,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1586 96),(R (R Z5845 u48 48) u112 112),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2321,Z6884,Z2321,Z2321⟩,⟨Z3351,Z7599,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3641,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),Z6162,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2660 u123 123),Z7025,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z351 4),Z3809,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),(R (R Z5491 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2022,Z6453,Z2022,Z2022⟩,⟨(R u117 Z2787 117),Z7234,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4416,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,(R (R Z5735 u48 48) u112 112),Z1474,Z1474⟩,⟨Z2197,Z6721,Z2197,Z2197⟩,⟨(R u64 Z3069 64),Z7444,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z730 15),Z5103,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u65 Z1689 65),(R Z5863 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2356,Z6913,Z2356,Z2356⟩,⟨Z3412,Z7674,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3690,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1082,Z5330,Z1082,Z1082⟩,⟨Z1947,Z6218,Z1947,Z1947⟩,⟨Z2696,Z7077,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z392 1),Z3873,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1311 u28 28),(R Z5555 u120 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2060,Z6542,Z2060,Z2060⟩,⟨(R u117 Z2844 117),Z7263,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4594 u48 48) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1527 96),(R (R Z5771 u48 48) u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2236 u123 123),Z6783,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u64 Z3174 64),Z7466,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z864,(R (R Z5150 u48 48) u112 112),Z864,Z864⟩,⟨Z1746,Z5982,Z1746,Z1746⟩,⟨(R u15 Z2414 15),Z6937,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3475,Z7752,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z7800,(R u65 Z26 65)⟩,⟨Z930,(R Z5208 u87 87),Z930,Z930⟩,⟨(R Z1813 u100 100),Z6061,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6974,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3737,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1127,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1127,Z1127⟩,⟨Z1974,Z6314,Z1974,Z1974⟩,⟨(R u117 Z2738 117),Z7167,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4208 u87 87),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u92 Z1370 92),Z5663,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2131,Z6602,Z2131,Z2131⟩,⟨(R u57 Z2929 57),Z7334,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4671 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1564,(R (R Z5821 u48 48) u112 112),Z1564,Z1564⟩,⟨(R (R Z2293 u100 100) u112 112),Z6845,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R u64 (R (R Z3287 u32 32) u48 48) 64),Z7535,(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3595,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R Z5267 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),Z6110,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2608 u122 122),Z7004,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3787,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1207 u32 32),(R (R Z5447 u48 48) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2007,Z6378,Z2007,Z2007⟩,⟨(R u53 Z2755 53),Z7196,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4343 u48 48) u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z5695,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2175,Z6674,Z2175,Z2175⟩,⟨(R u57 Z2956 57),Z7402,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1634 96),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2330,Z6895,Z2330,Z2330⟩,⟨Z3357,Z7619,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3647,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1030 53),(R Z5306 u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨Z2666,Z7038,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z365 68),Z3833,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1276 121),(R Z5505 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2026,Z6466,Z2026,Z2026⟩,⟨Z2806,Z7249,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z587 68),Z4509,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1487,Z5745,Z1487,Z1487⟩,⟨Z2210,Z6729,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7450,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5114,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1700 65),Z5867,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2381 78),Z6920,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3418,Z7685,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3707,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1090,Z5339,Z1090,Z1090⟩,⟨Z1952,Z6238,Z1952,Z1952⟩,⟨(R (R Z2715 u100 100) u120 120),Z7098,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3877,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1316 92),Z5565,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6550,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u64 Z2874 64),Z7269,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4640,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1531,(R Z5785 u120 120),Z1531,Z1531⟩,⟨(R Z2241 u123 123),Z6790,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7479,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z885,(R (R Z5165 u48 48) u112 112),Z885,Z885⟩,⟨(R Z1762 u100 100),Z5998,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2418,Z6941,Z2418,Z2418⟩,⟨Z3491,Z7760,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,Z7772,(R u1 Z9 1)⟩,⟨Z899,(R (R Z5176 u48 48) u112 112),Z899,Z899⟩,⟨Z1777,Z6018,Z1777,Z1777⟩,⟨Z2439,Z6949,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z207 65),Z3719,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1101,Z5374,Z1101,Z1101⟩,⟨Z1962,Z6262,Z1962,Z1962⟩,⟨(R u53 Z2724 53),Z7116,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3882,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1328 92),(R (R Z5570 u48 48) u112 112),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u57 Z2095 57),Z6560,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2882,Z7287,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4656 u48 48) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1536 78),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2265 u48 48),Z6800,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u64 Z3221 64),Z7502,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,Z7821,(R u65 Z31 65)⟩,⟨Z942,(R (R (R Z5228 u48 48) u87 87) u112 112),Z942,Z942⟩,⟨(R u4 Z1822 4),Z6078,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2560,Z6979,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z262 78),Z3749,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1137,Z5407,Z1137,Z1137⟩,⟨Z1983,Z6330,Z1983,Z1983⟩,⟨(R u117 Z2743 117),Z7179,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z485 78),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1379,(R Z5676 u120 120),Z1379,Z1379⟩,⟨Z2151,Z6622,Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z7359,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4700,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u15 Z1569 15),(R (R Z5838 u48 48) u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2302,Z6854,Z2302,Z2302⟩,⟨Z3323,Z7555,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5284 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),Z6134,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2623,Z7010,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z335 4),Z3799,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R (R Z5466 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2012,Z6409,Z2012,Z2012⟩,⟨(R u53 Z2760 53),Z7205,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4394 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,(R (R Z5710 u48 48) u112 112),Z1447,Z1447⟩,⟨(R Z2186 u122 122),Z6690,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3010 57),Z7424,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z5081 u48 48) u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 (R u92 Z1644 92) 96),Z5855,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z2344,Z6905,Z2344,Z2344⟩,⟨Z3376,Z7650,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z5315,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,Z6196,Z1935,Z1935⟩,⟨Z2671,Z7048,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z373 68),Z3841,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z5531,Z1288,Z1288⟩,⟨Z2033,Z6484,Z2033,Z2033⟩,⟨(R u53 Z2817 53),Z7254,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4527 u48 48) u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1499,(R Z5757 u120 120),Z1499,Z1499⟩,⟨Z2219,Z6742,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7457,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z5137,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z5954,Z1734,Z1734⟩,⟨(R u78 Z2392 78),Z6926,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3465,Z7739,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3530,Z7784,(R u1 Z17 1)⟩,⟨Z911,(R Z5189 u120 120),Z911,Z911⟩,⟨Z1789,Z6034,Z1789,Z1789⟩,⟨(R (R Z2449 u79 79) u112 112),Z6957,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3726,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1114,Z5380,Z1114,Z1114⟩,⟨Z1966,Z6286,Z1966,Z1966⟩,⟨(R u53 Z2728 53),Z7133,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z450,Z3886,Z450,Z450⟩,⟨Z1358,(R Z5577 u120 120),Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z6574,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2918 57),Z7298,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4662 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1541 96),Z5802,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2271,Z6820,Z2271,Z2271⟩,⟨(R (R Z3259 u123 123) u128 128),Z7509,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3577,Z7838,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z966 u87 87),(R (R (R Z5251 u48 48) u87 87) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1831 4),Z6085,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2582,Z6995,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z269 78),Z3776,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1154,(R Z5414 u120 120),Z1154,Z1154⟩,⟨Z1990,Z6342,Z1990,Z1990⟩,⟨(R u117 Z2748 117),Z7184,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4240 u87 87) u120 120),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u92 Z1424 92),(R (R Z5688 u48 48) u112 112),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2163,Z6642,Z2163,Z2163⟩,⟨(R u57 Z2949 57),Z7368,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4715 u120 120),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1573 15),(R (R Z5842 u48 48) u112 112),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2318,Z6872,Z2318,Z2318⟩,⟨Z3337,Z7588,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R (R (R Z5293 u48 48) u87 87) u112 112),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨(R u117 Z1907 117),Z6150,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2645,Z7020,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z345 4),Z3805,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),(R (R Z5488 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2018,Z6426,Z2018,Z2018⟩,⟨(R u117 Z2784 117),Z7228,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4408 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1471,(R (R Z5732 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2191,Z6716,Z2191,Z2191⟩,⟨(R u57 Z3014 57),Z7428,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z724 15),Z5092,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1659,Z5860,Z1659,Z1659⟩,⟨Z2348,Z6910,Z2348,Z2348⟩,⟨Z3384,Z7661,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R Z5323 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1943,Z6210,Z1943,Z1943⟩,⟨Z2690,Z7073,Z2690,Z2690⟩⟩,⟨⟨Z384,Z3862,Z384,Z384⟩,⟨Z1305,(R (R Z5544 u48 48) u112 112),Z1305,Z1305⟩,⟨Z2053,Z6537,Z2053,Z2053⟩,⟨(R u53 Z2821 53),Z7260,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4564 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1509,(R (R Z5768 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2226,Z6758,Z2226,Z2226⟩,⟨(R u64 Z3171 64),Z7462,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u65 Z851 65),Z5143,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,Z5970,Z1738,Z1738⟩,⟨Z2401,Z6930,Z2401,Z2401⟩,⟨Z3471,Z7746,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z7791,(R u65 Z23 65)⟩,⟨Z916,(R Z5198 u87 87),Z916,Z916⟩,⟨Z1803,Z6050,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6965,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z228,Z3732,Z228,Z228⟩,⟨Z1124,(R Z5393 u120 120),Z1124,Z1124⟩,⟨Z1971,Z6304,Z1971,Z1971⟩,⟨(R u53 Z2735 53),Z7142,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z465 u14 14),Z4172,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1367,Z5586,Z1367,Z1367⟩,⟨(R u121 Z2125 121),Z6582,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z7303,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4668 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1545 78),(R (R Z5818 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6827,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u64 Z3266 64),Z7527,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z5263 u87 87),Z970,Z970⟩,⟨(R u4 Z1837 4),Z6101,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,Z6999,Z2602,Z2602⟩⟩,⟨⟨(R u15 Z289 15),Z3783,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1186,(R (R Z5424 u48 48) u112 112),Z1186,Z1186⟩,⟨Z2002,Z6362,Z2002,Z2002⟩,⟨(R u117 Z2752 117),Z7192,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z529,Z4276,Z529,Z529⟩,⟨(R u92 Z1429 92),(R (R Z5692 u48 48) u112 112),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2169,Z6658,Z2169,Z2169⟩,⟨(R u57 Z2953 57),Z7395,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4731,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1592,(R (R Z5846 u48 48) u112 112),Z1592,Z1592⟩,⟨Z2322,Z6886,Z2322,Z2322⟩,⟨Z3352,Z7601,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨(R u117 Z1914 117),Z6164,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2661 u123 123),Z7031,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z352 4),Z3823,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),(R (R Z5492 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2023,Z6454,Z2023,Z2023⟩,⟨(R u117 Z2788 117),Z7235,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),(R (R Z4486 u48 48) u112 112),(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨Z1479,(R (R Z5736 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2198,Z6722,Z2198,Z2198⟩,⟨(R Z3076 u28 28),Z7447,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u15 Z731 15),Z5105,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u65 Z1692 65),(R Z5864 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2365,Z6914,Z2365,Z2365⟩,⟨Z3413,Z7675,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3691,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1084,(R (R Z5333 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1949,Z6226,Z1949,Z1949⟩,⟨Z2701,Z7078,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z398 1),Z3874,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1312 u28 28),(R (R Z5559 u48 48) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6545,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u117 Z2846 117),Z7266,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4596 u48 48) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1528 96),(R (R Z5772 u48 48) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2238 u123 123),Z6784,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3183,Z7472,Z3183,Z3183⟩⟩,⟨⟨Z877,Z5152,Z877,Z877⟩,⟨Z1755,Z5989,Z1755,Z1755⟩,⟨Z2415,Z6938,Z2415,Z2415⟩,⟨Z3477,Z7756,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,Z7805,(R u65 Z27 65)⟩,⟨Z935,(R Z5210 u87 87),Z935,Z935⟩,⟨(R Z1814 u100 100),Z6062,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6975,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z251,Z3738,Z251,Z251⟩,⟨Z1128,(R (R Z5400 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1975,Z6316,Z1975,Z1975⟩,⟨(R u117 Z2739 117),Z7170,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z476,(R Z4212 u87 87),Z476,Z476⟩,⟨(R u92 Z1372 92),(R (R Z5665 u48 48) u112 112),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2136,Z6606,Z2136,Z2136⟩,⟨(R u121 Z2939 121),Z7337,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4672 u48 48) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u15 Z1565 15),(R (R Z5822 u48 48) u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6848,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z7536,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨(R u4 Z982 4),(R (R (R Z5270 u48 48) u87 87) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z6114,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2610 u122 122),Z7005,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z329 u79 79),Z3789,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1208 u32 32),Z5448,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2008,Z6382,Z2008,Z2008⟩,⟨(R u53 Z2756 53),Z7197,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z543,(R (R Z4344 u48 48) u112 112),Z543,Z543⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z5698 u120 120),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2177,Z6677,Z2177,Z2177⟩,⟨(R u57 Z3000 57),Z7405,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5069 u87 87) u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1635 96),(R (R Z5850 u48 48) u112 112),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2332,Z6899,Z2332,Z2332⟩,⟨Z3359,Z7643,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3649,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R (R Z5307 u87 87) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1928,Z6182,Z1928,Z1928⟩,⟨Z2667,Z7041,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z366 68),Z3835,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),Z5508,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2027,Z6470,Z2027,Z2027⟩,⟨(R u53 Z2807 53),Z7250,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z4511,(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨Z1495,(R Z5748 u120 120),Z1495,Z1495⟩,⟨Z2212,Z6733,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7451,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5128,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1706,Z5868,Z1706,Z1706⟩,⟨Z2382,Z6922,Z2382,Z2382⟩,⟨Z3420,Z7735,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3710,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1091,(R (R Z5356 u48 48) u112 112),Z1091,Z1091⟩,⟨Z1954,Z6246,Z1954,Z1954⟩,⟨(R Z2716 u100 100),Z7111,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u65 Z422 65),Z3878,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1317 92),(R (R Z5566 u48 48) u112 112),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6553,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u64 Z2876 64),Z7272,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4644,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),Z5788,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2242,Z6791,Z2242,Z2242⟩,⟨(R (R Z3207 u122 122) u128 128),Z7483,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z887,(R (R Z5172 u48 48) u112 112),Z887,Z887⟩,⟨Z1763,Z6002,Z1763,Z1763⟩,⟨(R u15 Z2419 15),Z6942,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3493,Z7761,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z7777,(R u1 Z12 1)⟩,⟨Z901,(R (R Z5177 u48 48) u112 112),Z901,Z901⟩,⟨Z1782,Z6020,Z1782,Z1782⟩,⟨Z2441,Z6950,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z208 65),Z3721,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1107,(R (R Z5375 u48 48) u112 112),Z1107,Z1107⟩,⟨Z1963,Z6266,Z1963,Z1963⟩,⟨(R u53 Z2725 53),Z7128,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3883,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,(R (R Z5571 u48 48) u112 112),Z1331,Z1331⟩,⟨(R u57 Z2102 57),Z6561,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2914 57),Z7290,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z688 78),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5799 u48 48) u112 112),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2266,Z6803,Z2266,Z2266⟩,⟨Z3237,Z7503,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z7827,(R u65 Z32 65)⟩,⟨Z943,(R Z5229 u87 87),Z943,Z943⟩,⟨(R u4 Z1825 4),Z6079,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2573,Z6980,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z263 78),Z3756,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1146,(R Z5408 u120 120),Z1146,Z1146⟩,⟨Z1984,Z6334,Z1984,Z1984⟩,⟨(R u117 Z2744 117),Z7180,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z490,(R (R (R Z4228 u48 48) u87 87) u112 112),Z490,Z490⟩,⟨Z1384,(R (R Z5680 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2154,Z6624,Z2154,Z2154⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7364,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z704 78),Z4704,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u15 Z1570 15),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2308,Z6860,Z2308,Z2308⟩,⟨Z3325,Z7568,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨(R u117 Z1900 117),Z6138,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2634,Z7011,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z339 4),Z3800,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R (R Z5474 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2013,Z6414,Z2013,Z2013⟩,⟨(R u53 Z2761 53),Z7206,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4396 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1450,(R Z5713 u120 120),Z1450,Z1450⟩,⟨(R Z2187 u122 122),Z6692,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3011 57),Z7425,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5084 u120 120),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1646 96),Z5856,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2345,Z6907,Z2345,Z2345⟩,⟨Z3378,Z7654,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3677,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z5317,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6197,Z1937,Z1937⟩,⟨Z2677,Z7050,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z377 68),Z3854,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1293,(R (R Z5535 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2042,Z6486,Z2042,Z2042⟩,⟨(R u53 Z2818 53),Z7255,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z618,(R (R Z4528 u48 48) u112 112),Z618,Z618⟩,⟨Z1500,(R (R Z5761 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2220,Z6752,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7458,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z5138,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z5958,Z1735,Z1735⟩,⟨(R u78 Z2393 78),Z6927,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3467,Z7743,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z7785,(R u1 Z18 1)⟩,⟨Z913,Z5191,Z913,Z913⟩,⟨Z1790,Z6038,Z1790,Z1790⟩,⟨(R (R Z2450 u79 79) u112 112),Z6959,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3727,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1116,(R (R Z5383 u48 48) u112 112),Z1116,Z1116⟩,⟨Z1967,Z6294,Z1967,Z1967⟩,⟨(R u53 Z2729 53),Z7134,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z456,Z3891,Z456,Z456⟩,⟨Z1359,(R Z5582 u120 120),Z1359,Z1359⟩,⟨(R u121 Z2119 121),Z6577,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2920 57),Z7299,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4663 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5807 u120 120),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2272,Z6823,Z2272,Z2272⟩,⟨(R (R Z3260 u123 123) u128 128),Z7522,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3578,Z7840,(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,(R (R Z5254 u87 87) u120 120),Z967,Z967⟩,⟨(R u4 Z1833 4),Z6086,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2585,Z6996,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z274 78),Z3778,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1155,Z5416,Z1155,Z1155⟩,⟨Z1995,Z6350,Z1995,Z1995⟩,⟨(R u117 Z2749 117),Z7185,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4244 u87 87),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z2164,Z6646,Z2164,Z2164⟩,⟨(R u57 Z2950 57),Z7385,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4716 u120 120),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1580 96),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2319,Z6878,Z2319,Z2319⟩,⟨Z3339,Z7591,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3635,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),Z6154,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2649,Z7023,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z346 4),Z3806,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1251 57),(R (R Z5489 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2020,Z6430,Z2020,Z2020⟩,⟨(R u117 Z2785 117),Z7229,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4412,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,(R (R Z5733 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2195,Z6717,Z2195,Z2195⟩,⟨(R u57 Z3015 57),Z7431,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5095 u48 48) u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u1 Z1663 1),Z5861,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2353,Z6911,Z2353,Z2353⟩,⟨Z3385,Z7665,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3686,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1070 u87 87),Z5326,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1945,Z6213,Z1945,Z1945⟩,⟨Z2691,Z7074,Z2691,Z2691⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨Z1308,(R Z5547 u120 120),Z1308,Z1308⟩,⟨(R Z2055 u48 48),Z6538,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2822 53),Z7261,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4568,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1518,(R (R Z5769 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2228,Z6761,Z2228,Z2228⟩,⟨(R u64 Z3172 64),Z7463,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u65 Z854 65),Z5146,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z5974,Z1743,Z1743⟩,⟨Z2412,Z6934,Z2412,Z2412⟩,⟨Z3472,Z7748,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z7792,(R u65 Z24 65)⟩,⟨Z917,(R (R (R Z5201 u48 48) u87 87) u112 112),Z917,Z917⟩,⟨Z1805,Z6054,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6972,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z244,Z3733,Z244,Z244⟩,⟨Z1125,(R (R Z5397 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1972,Z6309,Z1972,Z1972⟩,⟨(R u53 Z2736 53),Z7160,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4182,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u92 Z1368 92),(R (R Z5656 u48 48) u112 112),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u121 Z2126 121),Z6592,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),Z7304,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4669 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1546 78),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6839,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨(R u64 Z3269 64),Z7528,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5264 u87 87) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z6102,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2605,Z7001,Z2605,Z2605⟩⟩,⟨⟨(R u15 Z301 15),Z3784,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1195,Z5425,Z1195,Z1195⟩,⟨Z2003,Z6370,Z2003,Z2003⟩,⟨Z2753,Z7193,Z2753,Z2753⟩⟩,⟨⟨Z535,(R (R Z4286 u48 48) u112 112),Z535,Z535⟩,⟨(R u92 Z1430 92),Z5693,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2171,Z6662,Z2171,Z2171⟩,⟨(R u57 Z2954 57),Z7399,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4732,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R (R Z5847 u48 48) u112 112) u120 120),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2323,Z6889,Z2323,Z2323⟩,⟨Z3353,Z7602,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,(R Z5302 u87 87),Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z6170,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2663 u123 123),Z7032,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u4 Z353 4),Z3829,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R (R Z5493 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2024,Z6458,Z2024,Z2024⟩,⟨(R u117 Z2789 117),Z7236,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4488 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,(R (R Z5737 u48 48) u112 112),Z1484,Z1484⟩,⟨Z2204,Z6725,Z2204,Z2204⟩,⟨(R u92 Z3098 92),Z7448,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z758,(R (R Z5108 u48 48) u112 112),Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5865 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6915,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3415,Z7682,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z175,Z3692,Z175,Z175⟩,⟨Z1087,Z5334,Z1087,Z1087⟩,⟨Z1950,Z6234,Z1950,Z1950⟩,⟨Z2707,Z7080,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z415 65),Z3875,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,(R Z5562 u120 120),Z1313,Z1313⟩,⟨(R (R Z2078 u100 100) u112 112),Z6546,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R Z2857 u87 87) u120 120),Z7267,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4622 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5773 u48 48) u112 112),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2239 u123 123),Z6787,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3204,Z7476,Z3204,Z3204⟩⟩,⟨⟨Z879,(R Z5153 u120 120),Z879,Z879⟩,⟨(R Z1760 u100 100),Z5990,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u15 Z2416 15),Z6939,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3488,Z7757,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,Z7806,(R u65 Z28 65)⟩,⟨Z938,(R (R (R Z5215 u48 48) u87 87) u112 112),Z938,Z938⟩,⟨(R Z1815 u100 100),Z6070,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6976,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3739,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1130,(R (R Z5401 u48 48) u112 112),Z1130,Z1130⟩,⟨Z1976,Z6318,Z1976,Z1976⟩,⟨(R u117 Z2740 117),Z7173,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4216 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u92 Z1373 92),(R Z5668 u120 120),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2145,Z6610,Z2145,Z2145⟩,⟨(R u121 Z2940 121),Z7340,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4674,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1566,Z5827,Z1566,Z1566⟩,⟨Z2295,Z6851,Z2295,Z2295⟩,⟨Z3317,Z7537,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3601,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5273 u87 87) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1883 53),Z6118,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2611 u122 122),Z7006,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3791,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u96 Z1219 96),Z5449,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2009,Z6386,Z2009,Z2009⟩,⟨(R u53 Z2757 53),Z7198,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4352,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5699,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2180,Z6678,Z2180,Z2180⟩,⟨(R u57 Z3001 57),Z7409,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z5072 u87 87),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R (R Z5851 u48 48) u112 112),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2334,Z6901,Z2334,Z2334⟩,⟨Z3372,Z7645,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3651,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1036 53),(R (R Z5308 u87 87) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1929,Z6186,Z1929,Z1929⟩,⟨Z2668,Z7043,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z367 68),Z3837,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R (R Z5525 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2028,Z6474,Z2028,Z2028⟩,⟨(R u53 Z2808 53),Z7251,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4516,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1496,(R Z5749 u120 120),Z1496,Z1496⟩,⟨Z2215,Z6736,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7453,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z811,(R (R Z5131 u48 48) u112 112),Z811,Z811⟩,⟨Z1712,(R Z5869 u120 120),Z1712,Z1712⟩,⟨(R u78 Z2383 78),Z6923,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3424,Z7736,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3712,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1093,(R (R Z5366 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1955,Z6253,Z1955,Z1955⟩,⟨(R (R Z2717 u100 100) u120 120),Z7112,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3879,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1319,(R (R Z5567 u48 48) u112 112),Z1319,Z1319⟩,⟨Z2083,Z6554,Z2083,Z2083⟩,⟨(R u64 Z2877 64),Z7280,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4650 u48 48) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1533,(R (R Z5789 u48 48) u112 112),Z1533,Z1533⟩,⟨Z2245,Z6794,Z2245,Z2245⟩,⟨(R Z3208 u128 128),Z7486,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z888,(R (R Z5173 u48 48) u112 112),Z888,Z888⟩,⟨(R Z1764 u100 100),Z6006,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u15 Z2420 15),Z6943,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3495,Z7763,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3506,Z7779,(R u1 Z13 1)⟩,⟨Z903,Z5182,Z903,Z903⟩,⟨Z1787,Z6022,Z1787,Z1787⟩,⟨Z2444,Z6953,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z212 65),Z3722,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1108,Z5376,Z1108,Z1108⟩,⟨Z1964,Z6278,Z1964,Z1964⟩,⟨(R u53 Z2726 53),Z7129,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z436,Z3884,Z436,Z436⟩,⟨(R Z1339 u122 122),(R Z5573 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2112 121),Z6562,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2916 57),Z7295,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1539 96),(R (R Z5800 u48 48) u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2267 u48 48),Z6809,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3257,Z7504,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3574,Z7830,(R u65 Z33 65)⟩,⟨Z958,(R (R Z5231 u87 87) u120 120),Z958,Z958⟩,⟨(R u4 Z1827 4),Z6081,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2576,Z6992,Z2576,Z2576⟩⟩,⟨⟨Z264,Z3763,Z264,Z264⟩,⟨Z1151,Z5411,Z1151,Z1151⟩,⟨Z1985,Z6338,Z1985,Z1985⟩,⟨(R u117 Z2745 117),Z7182,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z493,(R Z4232 u87 87),Z493,Z493⟩,⟨(R Z1393 u123 123),Z5686,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2157,Z6630,Z2157,Z2157⟩,⟨(R u57 Z2947 57),Z7365,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4713 u120 120),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1571,(R (R Z5840 u48 48) u112 112),Z1571,Z1571⟩,⟨Z2310,Z6870,Z2310,Z2310⟩,⟨Z3331,Z7569,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3629,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5288 u87 87) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z6142,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,Z7013,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),Z5479,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2014,Z6418,Z2014,Z2014⟩,⟨(R u53 Z2762 53),Z7209,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4405 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,(R (R Z5718 u48 48) u112 112),Z1469,Z1469⟩,⟨(R Z2188 u122 122),Z6694,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3012 57),Z7426,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z722 15),Z5087,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5858 u120 120),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2346,Z6908,Z2346,Z2346⟩,⟨Z3380,Z7656,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3682,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R (R Z5320 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,Z6202,Z1939,Z1939⟩,⟨Z2678,Z7051,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z378 68),Z3859,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1294,Z5536,Z1294,Z1294⟩,⟨Z2046,Z6533,Z2046,Z2046⟩,⟨(R u53 Z2819 53),Z7258,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z631 78),Z4548,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1505,Z5762,Z1505,Z1505⟩,⟨Z2222,Z6754,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7459,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5141 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,Z5962,Z1736,Z1736⟩,⟨(R u78 Z2394 78),Z6928,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3469,Z7744,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,Z7787,(R u65 Z20 65)⟩,⟨Z914,Z5192,Z914,Z914⟩,⟨Z1791,Z6042,Z1791,Z1791⟩,⟨(R (R Z2451 u79 79) u112 112),Z6961,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3729,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1120,(R Z5386 u120 120),Z1120,Z1120⟩,⟨Z1968,Z6298,Z1968,Z1968⟩,⟨(R u53 Z2731 53),Z7135,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4128,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1363 u28 28),(R Z5583 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2121 121),Z6578,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z7301,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4664 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1543 78),(R Z5813 u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2278,Z6825,Z2278,Z2278⟩,⟨(R Z3263 u123 123),Z7523,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3579,Z7843,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u87 87),(R (R (R Z5261 u48 48) u87 87) u112 112),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1834 4),Z6090,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2598,Z6997,Z2598,Z2598⟩⟩,⟨⟨Z277,Z3780,Z277,Z277⟩,⟨Z1182,Z5417,Z1182,Z1182⟩,⟨Z1998,Z6354,Z1998,Z1998⟩,⟨(R u117 Z2750 117),Z7186,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4248 u87 87),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R Z5690 u48 48) u112 112),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z2166,Z6648,Z2166,Z2166⟩,⟨(R u57 Z2951 57),Z7386,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4724,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1583 96),(R (R Z5844 u48 48) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2320,Z6881,Z2320,Z2320⟩,⟨Z3341,Z7598,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3639,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R (R (R Z5295 u48 48) u87 87) u112 112),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨(R u117 Z1911 117),Z6160,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2658,Z7024,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z347 4),Z3808,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1265 121),(R (R (R Z5490 u48 48) u112 112) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2021,Z6442,Z2021,Z2021⟩,⟨(R u117 Z2786 117),Z7232,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4414,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1473,Z1473⟩,⟨Z2196,Z6719,Z2196,Z2196⟩,⟨Z3052,Z7432,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z729 15),Z5101,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1680,Z5862,Z1680,Z1680⟩,⟨Z2354,Z6912,Z2354,Z2354⟩,⟨Z3388,Z7671,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3689,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,Z5329,Z1076,Z1076⟩,⟨Z1946,Z6214,Z1946,Z1946⟩,⟨Z2694,Z7076,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1310 u28 28),(R (R Z5552 u48 48) u112 112),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R Z2056 u48 48),Z6541,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2843 117),Z7262,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4580,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5770 u48 48) u112 112) u120 120),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2233,Z6781,Z2233,Z2233⟩,⟨(R u64 Z3173 64),Z7464,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z859,Z5148,Z859,Z859⟩,⟨Z1744,Z5978,Z1744,Z1744⟩,⟨Z2413,Z6936,Z2413,Z2413⟩,⟨Z3473,Z7751,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7797,(R u65 Z25 65)⟩,⟨Z922,(R (R Z5204 u87 87) u120 120),Z922,Z922⟩,⟨Z1808,Z6056,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6973,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3735,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1126,(R (R Z5398 u48 48) u112 112),Z1126,Z1126⟩,⟨Z1973,Z6310,Z1973,Z1973⟩,⟨(R u117 Z2737 117),Z7161,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4184,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u92 Z1369 92),(R Z5659 u120 120),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u121 Z2128 121),Z6594,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),Z7305,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4670 u48 48) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1553,(R (R Z5820 u48 48) u112 112),Z1553,Z1553⟩,⟨(R Z2292 u100 100),Z6842,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u64 Z3275 64),Z7531,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z5266 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨(R Z2607 u122 122),Z7003,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z304,Z3786,Z304,Z304⟩,⟨(R Z1203 u32 32),Z5430,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2004,Z6374,Z2004,Z2004⟩,⟨(R u53 Z2754 53),Z7194,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4342 u48 48) u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R Z5694 u120 120),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2173,Z6666,Z2173,Z2173⟩,⟨(R u57 Z2955 57),Z7401,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z5063 u87 87),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 (R u92 Z1633 92) 96),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2325,Z6892,Z2325,Z2325⟩,⟨Z3355,Z7603,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R (R Z5303 u87 87) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1919,Z6174,Z1919,Z1919⟩,⟨(R Z2665 u123 123),Z7034,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z361 68),Z3830,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),Z5502,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2025,Z6462,Z2025,Z2025⟩,⟨(R Z2805 u120 120),Z7248,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),Z4504,(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1485,Z5741,Z1485,Z1485⟩,⟨Z2207,Z6728,Z2207,Z2207⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7449,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5111 u120 120),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u65 Z1698 65),Z5866,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2379,Z6917,Z2379,Z2379⟩,⟨Z3417,Z7683,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3696,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,(R Z5336 u120 120),Z1088,Z1088⟩,⟨Z1951,Z6236,Z1951,Z1951⟩,⟨(R (R Z2713 u100 100) u120 120),Z7092,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3876,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1315 92),Z5564,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6549,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z2865,Z7268,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4624 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 Z1530 96),(R Z5783 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2240 u123 123),Z6788,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7477,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z882,(R (R Z5158 u48 48) u112 112),Z882,Z882⟩,⟨(R Z1761 u100 100),Z5994,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u15 Z2417 15),Z6940,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3489,Z7759,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3563,Z7812,(R u65 Z29 65)⟩,⟨Z940,(R Z5221 u87 87),Z940,Z940⟩,⟨(R Z1816 u100 100),Z6074,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6977,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z256 78),Z3741,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1134,(R (R Z5402 u48 48) u112 112),Z1134,Z1134⟩,⟨Z1977,Z6322,Z1977,Z1977⟩,⟨(R u117 Z2741 117),Z7176,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4220 u87 87),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u92 Z1375 92),Z5671,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2147,Z6614,Z2147,Z2147⟩,⟨(R u121 Z2942 121),Z7341,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4676,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u15 Z1567 15),(R Z5833 u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2299,Z6852,Z2299,Z2299⟩,⟨Z3319,Z7544,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3602,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6122,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2613,Z7007,Z2613,Z2613⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3792,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u96 Z1222 96),(R Z5450 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2010,Z6394,Z2010,Z2010⟩,⟨(R u53 Z2758 53),Z7199,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4356 u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z5704 u120 120),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R Z2183 u122 122),Z6680,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3002 57),Z7413,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z718 15),Z5076,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R (R Z5852 u48 48) u112 112),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2336,Z6902,Z2336,Z2336⟩,⟨Z3373,Z7646,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3671,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R (R Z5309 u87 87) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1931,Z6193,Z1931,Z1931⟩,⟨Z2669,Z7044,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z371 68),Z3839,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z5528 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2029,Z6478,Z2029,Z2029⟩,⟨(R u53 Z2809 53),Z7252,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z4524,(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨Z1497,(R (R Z5754 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2216,Z6739,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7455,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z5133,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,(R Z5871 u120 120),Z1720,Z1720⟩,⟨(R u78 Z2384 78),Z6924,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3430,Z7737,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3713,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1098,(R Z5369 u120 120),Z1098,Z1098⟩,⟨Z1957,Z6254,Z1957,Z1957⟩,⟨(R (R Z2718 u100 100) u120 120),Z7113,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3880,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z6557,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z7281,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4652 u48 48) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1534 78),(R (R Z5796 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2263 u48 48),Z6797,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R Z3209 u122 122),Z7492,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z895,(R (R (R Z5174 u48 48) u112 112) u120 120),Z895,Z895⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨(R u15 Z2421 15),Z6944,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3498,Z7764,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36846 ok36846)
