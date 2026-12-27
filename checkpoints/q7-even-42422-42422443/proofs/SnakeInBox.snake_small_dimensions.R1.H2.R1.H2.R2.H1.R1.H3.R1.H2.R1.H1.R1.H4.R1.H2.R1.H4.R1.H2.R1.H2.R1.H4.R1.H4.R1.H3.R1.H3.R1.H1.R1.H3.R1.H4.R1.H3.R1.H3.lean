import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s13883 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 792710506539778060) (lf 155659) (lf 155659)) (lf 15369576645) (lf 3260681) (lf 117653516058652)) (node (node (lf 14026940559) (lf 140750643232836) (lf 14026940559) (lf 14026940559)) (lf 135254427492502) (lf 3457383) (lf 1135001672419491884)) (node (lf 127005338427555) (lf 8389533805) (lf 1135001673023848492) (lf 9150666023434607001652)) (node (lf 1466531) (lf 17114800375) (lf 1117010364258517078) (lf 1080990361923141708))) (node (node (node (lf 188423) (lf 140747018567694) (lf 188423) (lf 188423)) (lf 5973286981) (lf 3195173) (lf 126450682937372)) (node (node (lf 2214797335) (lf 1153049061109858372) (lf 2214797335) (lf 2214797335)) (lf 14564335777) (lf 3424633) (lf 8855247898978539700270)) (node (lf 15637815465) (lf 8523735119) (lf 1144009971924451374) (lf 126450682937402)) (node (lf 12819308695) (lf 141303956185273) (lf 1144052852743716988) (lf 1144040757645852750))) (node (node (node (lf 1384581) (lf 103364831182880) (lf 1384581) (lf 1384581)) (lf 44535523106831) (lf 3227961) (lf 1080990361923141660)) (node (lf 51129505521677) (lf 134155788124324) (lf 3539327) (lf 1135002771931004974)) (node (lf 96768634421388) (lf 811091) (lf 131950321729594) (lf 1117024657037197370)) (node (lf 11511308765289616048152) (lf 1711436586065690716) (lf 95661806960668) (lf 9372081014206750490710))) (node (node (node (lf 9961448974183116652550) (lf 1153025970023153712) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 14497120404) (lf 3260743) (lf 9150368781461153497132)) (node (lf 11208532131) (lf 136904835916005) (lf 136348502523932) (lf 9298122879135705120814)) (node (lf 62125695688749) (lf 16712114405) (lf 131950321729612) (lf 1135024762163740736)) (node (lf 69823350956079) (lf 140754603131070) (lf 1080962874132037660) (lf 936838890701586468)))) (node (node (node (node (lf 1335429) (lf 140750105968652) (lf 1335429) (lf 1335429)) (lf 56630151028807) (lf 3244303) (lf 136347495432220)) (node (node (lf 1543675923) (lf 140750777450566) (lf 1543675923) (lf 1543675923)) (lf 66526426882121) (lf 3285391) (lf 8855464070661142249516)) (node (lf 2751782949) (lf 7315693645) (lf 95666571788334) (lf 131948912050234)) (node (lf 11363716797751741530132) (lf 17114783975) (lf 1117018060839911524) (lf 1117024657037197388))) (node (node (node (lf 1237127) (lf 1153018271562596372) (lf 1237127) (lf 1237127)) (lf 14027399367) (lf 3326251) (lf 139646433083420)) (node (node (lf 3825410069) (lf 1153049061915164752) (lf 3825410069) (lf 3825410069)) (lf 17181638816) (lf 3219847) (lf 95662746583086)) (node (lf 3959791659) (lf 13577312605488510992464) (lf 963869285229969460) (lf 139646433083450)) (node (lf 16577454231) (lf 9445854497302812360888) (lf 94562295316508) (lf 1135043453861691470))) (node (node (node (lf 1646737) (lf 1153018272636338212) (lf 1646737) (lf 1646737)) (lf 12322920481182758518798) (lf 3391803) (lf 1117024657037197340)) (node (lf 1237135) (lf 108203214782563847118798886) (lf 98964972404764) (lf 1035923578652557358)) (node (lf 26941189316623) (lf 2023669) (lf 138547525812282) (lf 1144050653250650170)) (node (lf 11585104751532957909034) (lf 140754468896956) (lf 1026916379263352860) (lf 9150666050922397696102))) (node (node (node (lf 1140973581) (lf 8560226095687728234544) (lf 1140973581) (lf 1140973581)) (lf 1761367) (lf 3244369) (lf 1026915279751823404)) (node (lf 55528894341157) (lf 9150634525732254580904) (lf 138547525812252) (lf 9371981913024715604014)) (node (lf 91882494649641645491159056) (lf 2072821) (lf 139647037456460) (lf 1117024657037197376)) (node (lf 2089151) (lf 17249067257) (lf 4295442460) (lf 936849884207251512)))) (node (node (node (node (lf 172037) (lf 1153049057351761932) (lf 172037) (lf 172037)) (lf 117661167575174) (lf 3162391) (lf 117653516156956)) (node (node (lf 98966248267908) (lf 17181409372) (lf 98966248267908) (lf 98966248267908)) (lf 16711885015) (lf 3457393) (lf 9150666019036560490540)) (node (lf 7046766629) (lf 7315497005) (lf 963865986695086126) (lf 5235114042)) (node (lf 103916265447573) (lf 2023655) (lf 1117024657909678192) (lf 1144052852273938508))) (node (node (node (lf 335889) (lf 1153018271696814102) (lf 335889) (lf 335889)) (lf 14564270277) (lf 3522861) (lf 1117010363385823260)) (node (lf 10268893333) (lf 1876069) (lf 3441021) (lf 1135002771930955822)) (node (lf 90067113590792198824411146) (lf 140753663492272) (lf 1135006071070359604) (lf 1135024762163740730)) (node (lf 1107989974287270038) (lf 9445854496202495295672) (lf 1026915279751708700) (lf 9150621006130030886998))) (node (node (node (lf 1006739467) (lf 1153018272770555942) (lf 1006739467) (lf 1006739467)) (lf 62127843434513) (lf 3350935) (lf 1144050653250650140)) (node (lf 1318945) (lf 135255433986214) (lf 9060335644) (lf 963865983540903982)) (node (lf 91277957943850287122169870) (lf 2007157) (lf 8926117952) (lf 117653516173376)) (node (lf 139100905971885) (lf 69826975227999) (lf 1135002771930857500) (lf 9372081023002843512934))) (node (node (node (lf 2214731789) (lf 140749300285488) (lf 2214731789) (lf 2214731789)) (lf 48934106488855) (lf 3195229) (lf 1144008871808286764)) (node (lf 125905692565667) (lf 893027) (lf 139647037456412) (lf 9372080992216517935150)) (node (lf 1080961229026295952) (lf 2007221) (lf 136348368306254) (lf 131948912164940)) (node (lf 35737953509409) (lf 17249050865) (lf 125351036928028) (lf 7305550241306580729868)))) (node (node (node (node (lf 1220741) (lf 140750105985038) (lf 1220741) (lf 1220741)) (lf 4899528773) (lf 3211553) (lf 138546787221532)) (node (node (lf 1252047977019793414) (lf 7674737355146901635140) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 68725718491165) (lf 3424627) (lf 810743594331045934)) (node (lf 11342766245) (lf 7584210991) (lf 1116988374025961518) (lf 136347495530554)) (node (lf 9002839869819446395028) (lf 13872496543863466164280) (lf 1144046255673950320) (lf 1080989262411497550))) (node (node (node (lf 1384583) (lf 140750106050582) (lf 1384583) (lf 1384583)) (lf 51132727140365) (lf 3391797) (lf 1080989262411497500)) (node (lf 14563877013) (lf 134155989721284) (lf 3383707) (lf 963865983540789294)) (node (lf 11068532859376786292748) (lf 958515) (lf 9060319290) (lf 1080990361923141690)) (node (lf 1515577) (lf 2072701) (lf 1135001672419213340) (lf 9298239994716249522262))) (node (node (node (lf 81000833945388945089052676) (lf 7674674293757002055728) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 131955422724240) (lf 3547567) (lf 7895990184446622285868)) (node (lf 1297071879269613584) (lf 66528037642343) (lf 126452897726492) (lf 1135002771931119662)) (node (lf 855780697969049742) (lf 8389566565) (lf 139646903238720) (lf 139646433083456)) (node (lf 138551150149804) (lf 14093884496544902398014) (lf 98961147199516) (lf 9372081032898448162936))) (node (node (node (lf 5436088337) (lf 1153029269094957112) (lf 5436088337) (lf 5436088337)) (lf 103367511432038939215151126) (lf 3457381) (lf 1144008871808434220)) (node (lf 1368103) (lf 909355) (lf 94566926106668) (lf 1144013269854847028)) (node (lf 3959840803) (lf 8121147479) (lf 139646903238734) (lf 1117010363385823308)) (node (lf 1441187618644951072) (lf 3547567) (lf 138546787074076) (lf 846764700271378444))))) (node (node (node (node (node (lf 548875) (lf 1153018271025725452) (lf 548875) (lf 548875)) (lf 125357748953220) (lf 3293449) (lf 125351036977180)) (node (node (lf 10805715085) (lf 972886383780364358) (lf 10805715085) (lf 10805715085)) (lf 1108004270018969750) (lf 3359083) (lf 1144008871808450604)) (node (lf 15503515811) (lf 7584194637) (lf 1144008872278605868) (lf 5235015738)) (node (lf 1482805) (lf 16712130791) (lf 1135024762768031830) (lf 1117019159478976588))) (node (node (node (lf 319495) (lf 846764700808249364) (lf 319495) (lf 319495)) (lf 5973352521) (lf 3309861) (lf 131948912164892)) (node (node (lf 3825410071) (lf 140750776664134) (lf 3825410071) (lf 3825410071)) (lf 17248755873) (lf 3449251) (lf 9297969756748374245422)) (node (lf 15637881001) (lf 8523735087) (lf 98964972503092) (lf 131948912164922)) (node (lf 16577454265) (lf 141303956054201) (lf 1144052852877934716) (lf 1117024657037197390))) (node (node (node (lf 1646725) (lf 140750106132512) (lf 1646725) (lf 1646725)) (lf 52232238784527) (lf 3277113) (lf 1117019159478976540)) (node (lf 51129237020685) (lf 1892455) (lf 95666437472263) (lf 1144009971319963694)) (node (lf 1433647) (lf 811059) (lf 131950455947322) (lf 1135039055815114810)) (node (lf 11511308769138242289688) (lf 14020088513050675347548) (lf 95662612267036) (lf 9298240002412830916708))) (node (node (node (lf 9961593089371192508422) (lf 7674728336952530599984) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 16376332436) (lf 3457357) (lf 9297942734051098345516)) (node (lf 97867676287139) (lf 136905372803303) (lf 138546786828293) (lf 9371909855430677545006)) (node (lf 62126769446959) (lf 2040053) (lf 136348368306252) (lf 1144031961552699456)) (node (lf 69823216705583) (lf 140754603131070) (lf 1116991671687872540) (lf 936839988602601510)))) (node (node (node (node (lf 10872733828) (lf 7674737324360576057356) (lf 10872733828) (lf 10872733828)) (lf 56630687899719) (lf 3260687) (lf 138546787123228)) (node (node (lf 1220629) (lf 140751448539216) (lf 1220629) (lf 1220629)) (lf 66526426882073) (lf 3375473) (lf 9150611975841031946284)) (node (lf 3288670247) (lf 7315693613) (lf 95666437619758) (lf 136347495432250)) (node (lf 11363716796102272647188) (lf 17114783959) (lf 1135032459349426276) (lf 1135039055815114828))) (node (node (node (lf 1368199) (lf 103364025876500) (lf 1368199) (lf 1368199)) (lf 14564270279) (lf 3375405) (lf 1026938369496236060)) (node (node (lf 3825475609) (lf 17180639324) (lf 3825475609) (lf 3825475609)) (lf 17181573280) (lf 3375485) (lf 963865983540740142)) (node (lf 3020251147) (lf 13577312605488510992432) (lf 1026919680013271092) (lf 1035945568885194810)) (node (lf 16577257623) (lf 9445854497302812229816) (lf 94563100622876) (lf 1144050653250650190))) (node (node (node (lf 1646745) (lf 1153022670682914852) (lf 1646745) (lf 1646745)) (lf 12322920488879407095822) (lf 3440955) (lf 1135039055815114780)) (node (lf 1564823) (lf 108203214782563297027211302) (lf 98965106622492) (lf 1080959575597350958)) (node (lf 34637904994319) (lf 2007219) (lf 139646903238714) (lf 1144052852273938490)) (node (lf 1414197357364863026) (lf 140754468896956) (lf 1035923578652311580) (lf 9298240003512342544486))) (node (node (node (lf 2214731791) (lf 1153035865627951152) (lf 2214731791) (lf 2214731791)) (lf 48934106587207) (lf 3424599) (lf 1035922479140782124)) (node (lf 88253503491431971867082756) (lf 9150666052579047833768) (lf 139646432673797) (lf 9150666020136072118318)) (node (lf 132503030849709) (lf 16980549813) (lf 125353251864654) (lf 1144046255204073536)) (node (lf 35738356228145) (lf 17249067249) (lf 5100748828) (lf 936853182742134846)))) (node (node (node (node (lf 303109) (lf 7674584203072756809742) (lf 303109) (lf 303109)) (lf 126457260597382) (lf 3211543) (lf 125351037075484)) (node (node (lf 1237015) (lf 17181409374) (lf 1237015) (lf 1237015)) (lf 16711885015) (lf 3482023) (lf 9298239971626505338924)) (node (lf 3825606697) (lf 7584211047) (lf 1026916381478387758) (lf 117653516156986)) (node (lf 101716973625493) (lf 2023639) (lf 1117024658043895920) (lf 1080981565829988430))) (node (node (node (lf 79791760605869320014184452) (lf 891816090379272214) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 15638012101) (lf 3457327) (lf 1135024762163740700)) (node (lf 14563877015) (lf 57731139018789) (lf 3473789) (lf 1144009971319914542)) (node (lf 1417261) (lf 974965) (lf 1144013270325116980) (lf 1144031961552699450)) (node (lf 1107986675349635222) (lf 1024123) (lf 1035922479140667420) (lf 9298194958719975735382))) (node (node (node (lf 2885804043) (lf 140750106181670) (lf 2885804043) (lf 2885804043)) (lf 12396576851988690042896) (lf 3375425) (lf 1144052852273938460)) (node (lf 10625612834976674545680) (lf 1908841) (lf 117656804573212) (lf 1035923578652573742)) (node (lf 97318524477583) (lf 8389599349) (lf 117656670355520) (lf 126450682937408)) (node (lf 12685050028) (lf 69826975096895) (lf 1144009971319816220) (lf 9298276037806919712880))) (node (node (node (lf 3288473613) (lf 1153049059767681072) (lf 3288473613) (lf 3288473613)) (lf 52232641470535) (lf 3342685) (lf 1026915279751872556)) (node (lf 125906229436579) (lf 1007725) (lf 783720902088310828) (lf 1035926877187293236)) (node (lf 1080961228892078224) (lf 2023543) (lf 138547391594574) (lf 136347495546956)) (node (lf 1441187619047669808) (lf 17249018097) (lf 126450682773532) (lf 7674485122781442850828)))) (node (node (node (node (lf 1351813) (lf 7305793436785970806798) (lf 1351813) (lf 1351813)) (lf 5436416071) (lf 3244321) (lf 139646433067036)) (node (node (lf 14429659287) (lf 891820484667686980) (lf 14429659287) (lf 14429659287)) (lf 191323345494044) (lf 3252619) (lf 810743595673223214)) (node (lf 12416524455) (lf 8523735143) (lf 1135002772535476270) (lf 138546787221562)) (node (lf 9002857884217955877012) (lf 13872496543863466033208) (lf 1144046255808168048) (lf 1080990361923141710))) (node (node (node (lf 1646727) (lf 140747555438614) (lf 1646727) (lf 1646727)) (lf 51132458639373) (lf 3424565) (lf 1117018059967332380)) (node (lf 14564139161) (lf 134155989721252) (lf 3408255) (lf 1035923578652459054)) (node (lf 11068532857727317475340) (lf 974947) (lf 125353251864634) (lf 1117019159478976570)) (node (lf 66524816023605) (lf 14020088513050675347548) (lf 1144008871808172060) (lf 9372026971011221946454))) (node (node (node (lf 94567664820356) (lf 1153022671488221232) (lf 94567664820356) (lf 94567664820356)) (lf 14564237461) (lf 3227973) (lf 8412499018511429255212)) (node (lf 1319057) (lf 66528037642341) (lf 131948911755269) (lf 1144009971320078382)) (node (lf 104465350049934) (lf 8389566517) (lf 8926117964) (lf 1035945568885194816)) (node (lf 1564735) (lf 14093884496544365527102) (lf 98961281417244) (lf 936826794463068174))) (node (node (node (lf 5436219409) (lf 140749837140024) (lf 5436219409) (lf 5436219409)) (lf 135804250415255) (lf 3359079) (lf 1026915279751987244)) (node (lf 10846892702916925472774) (lf 811051) (lf 963864887183458348) (lf 1144013269854945332)) (node (lf 3959840787) (lf 8523800679) (lf 139646433083399) (lf 1135024762163740748)) (node (lf 1613893) (lf 3383707) (lf 139646432919580) (lf 846766899294666764))))) (node (node (node (node (node (lf 286739) (lf 1153022669072302092) (lf 286739) (lf 286739)) (lf 1630279) (lf 3195149) (lf 126450682822684)) (node (node (lf 14026940557) (lf 108864268369990) (lf 14026940557) (lf 14026940557)) (lf 135254360244374) (lf 3391851) (lf 8412679162496524402732)) (node (lf 15503581351) (lf 7584194605) (lf 810743599364210734) (lf 117653516058682)) (node (lf 31339638464533) (lf 16712130775) (lf 1144031961552699397) (lf 1135033558256894028))) (node (node (node (lf 581639) (lf 846773496901402644) (lf 581639) (lf 581639)) (lf 7047094345) (lf 3162407) (lf 136347495546908)) (node (node (lf 5972893719) (lf 140750776680518) (lf 5972893719) (lf 5972893719)) (lf 17181638864) (lf 3473785) (lf 95661807058990)) (node (lf 3154485291) (lf 7449731119) (lf 98964972601396) (lf 136347495546938)) (node (lf 12416508055) (lf 136904835801273) (lf 783720896249823260) (lf 1135039055815114830))) (node (node (node (lf 1253521) (lf 1153025968949411872) (lf 1253521) (lf 1253521)) (lf 52232104501263) (lf 3309881) (lf 1135033558256893980)) (node (lf 1319063) (lf 57731273252903) (lf 94567060045852) (lf 95662746730542)) (node (lf 26941189349415) (lf 679987) (lf 136348368306234) (lf 1144046255204073530)) (node (lf 16711622837) (lf 141304224719037) (lf 95662746484764) (lf 9372026978707803340900))) (node (node (node (lf 95667176464518) (lf 1153029268558086192) (lf 95667176464518) (lf 95667176464518)) (lf 134154915709076) (lf 3457359) (lf 9371729710346070769708)) (node (lf 1351717) (lf 132506789404841) (lf 138547391594524) (lf 9150620984139798331438)) (node (lf 62126769446957) (lf 16712114357) (lf 138547391594572) (lf 1135033558256894016)) (node (lf 1564847) (lf 17114775742) (lf 1135006070465789980) (lf 936845486160740400)))) (node (node (node (node (lf 1089541) (lf 936825694615896076) (lf 1089541) (lf 1089541)) (lf 56630687948871) (lf 3178773) (lf 139646432968732)) (node (node (lf 83417800140907063963435012) (lf 118759873036376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1549287205854838808) (lf 3408241) (lf 9298185928430976794668)) (node (lf 3825541159) (lf 8389501005) (lf 95666437718062) (lf 138546787123258)) (node (lf 11363716797751741415444) (lf 2089207) (lf 1144039658604183652) (lf 1144046255204073548))) (node (node (node (lf 1630343) (lf 140750106034196) (lf 1630343) (lf 1630343)) (lf 15638012103) (lf 3391789) (lf 1035945568885194780)) (node (lf 5972959257) (lf 827491) (lf 3391869) (lf 1080959575597203502)) (node (lf 3959808043) (lf 13577312605488510795824) (lf 1080962875541815348) (lf 1080981565829988410)) (node (lf 855785096216887446) (lf 9187586568371679461560) (lf 94563234840604) (lf 1144052852273938510))) (node (node (node (lf 1646761) (lf 7674701308757696561188) (lf 1646761) (lf 1646761)) (lf 1712209) (lf 3473723) (lf 1144046255204073500)) (node (lf 1564815) (lf 135255501365446) (lf 9060171804) (lf 1116988373153185838)) (node (lf 34637770743823) (lf 2023603) (lf 139647037456442) (lf 117653516156992)) (node (lf 1414197357364863018) (lf 16980541628) (lf 1080959575597105180) (lf 9372026979807314968678))) (node (node (node (lf 3288473615) (lf 1153040263674527792) (lf 3288473615) (lf 3288473615)) (lf 52232775721031) (lf 3178841) (lf 1080958476085575724)) (node (lf 88255274414891845003001860) (lf 9150666052578913616040) (lf 139646903238684) (lf 9372026949020989390894)) (node (lf 1080961229026328744) (lf 2007269) (lf 131950321729614) (lf 1144050653250650176)) (node (lf 35738356228129) (lf 141304224751857) (lf 5234966556) (lf 114355853836368)))) (node (node (node (node (lf 565253) (lf 7674593210272011567118) (lf 565253) (lf 565253)) (lf 1035945575462789254) (lf 3277079) (lf 126450682920988)) (node (node (lf 1252013892092182534) (lf 891817186132803646) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 1777865) (lf 3539313) (lf 9372026947921477763116)) (node (lf 7046832169) (lf 8523751535) (lf 1035923580733145134) (lf 126450682921018)) (node (lf 103915996881045) (lf 2039929) (lf 1135039056419192944) (lf 1135024762163740750))) (node (node (node (lf 1187975) (lf 972880883672088598) (lf 1187975) (lf 1187975)) (lf 15638077641) (lf 3309873) (lf 1144031961552699420)) (node (lf 10805780629) (lf 107598678076773038304280612) (lf 3539325) (lf 95662612414510)) (node (lf 11068262641749675245580) (lf 958563) (lf 8926003258) (lf 1035953265466703930)) (node (lf 1107989974287171734) (lf 1040507) (lf 1080958476085461020) (lf 9371981935014948159574))) (node (node (node (lf 42334217707533) (lf 891803991993270310) (lf 42334217707533) (lf 42334217707533)) (lf 16174948553) (lf 3408193) (lf 783720897055146028)) (node (lf 1297054836503805968) (lf 62129454243941) (lf 125353386082332) (lf 1080959575597367342)) (node (lf 104465417232550) (lf 8121131109) (lf 125353251864640) (lf 136347495546944)) (node (lf 16912982196) (lf 14093884496544902529118) (lf 98959939239964) (lf 9372063014101892137072))) (node (node (node (lf 5435957261) (lf 140750106329144) (lf 5435957261) (lf 5435957261)) (lf 52232641372183) (lf 3318163) (lf 1144008871808335916)) (node (lf 125906229502117) (lf 892971) (lf 94566925942828) (lf 1080962874132086836)) (node (lf 1466419) (lf 8523817079) (lf 138547525812302) (lf 139646433083468)) (node (lf 1441187619047669792) (lf 1157564759124410608) (lf 131948912001052) (lf 639588119208902668)))) (node (node (node (node (lf 1613957) (lf 7674728318260832927758) (lf 1613957) (lf 1613957)) (lf 5973286983) (lf 3277089) (lf 117653516173340)) (node (node (lf 1761431) (lf 936856480941473860) (lf 1761431) (lf 1761431)) (lf 69825364418639) (lf 3375481) (lf 7896017207143898185774)) (node (lf 15637749927) (lf 7449927759) (lf 1135002772669693998) (lf 139646433067066)) (node (lf 12819308723) (lf 141303956299961) (lf 1135043454465704056) (lf 1117019159478976590))) (node (node (node (lf 1187973) (lf 1153018272367902752) (lf 1187973) (lf 1187973)) (lf 12249124497688531337228) (lf 3178809) (lf 1135032458745249820)) (node (lf 18143888187405) (lf 127558718357668) (lf 3441023) (lf 1080959575597252654)) (node (lf 11068532859376786243596) (lf 974931) (lf 126450682773509) (lf 1135033558256894010)) (node (lf 66524816023593) (lf 1711436586065756268) (lf 810743593928343580) (lf 9298276023513268551766))) (node (node (node (lf 9664831620) (lf 972880885416919088) (lf 9664831620) (lf 9664831620)) (lf 16443449493) (lf 3260741) (lf 8486285994806401679404)) (node (lf 1335331) (lf 66527500738633) (lf 131948911755271) (lf 8855401021365870575662)) (node (lf 1450033) (lf 7852564533) (lf 117656670355532) (lf 1080981565829988416)) (node (lf 35738356244527) (lf 115457101795695841518534718) (lf 963869282075574300) (lf 936830092997951508))) (node (node (node (lf 9731956877) (lf 1153049060304551992) (lf 9731956877) (lf 9731956877)) (lf 135254427492550) (lf 3408231) (lf 1080958476085739564)) (node (lf 15503532199) (lf 13355992209000642658346) (lf 1026915281966759980) (lf 1135006070466002996)) (node (lf 1482931) (lf 8523800663) (lf 1026938371710943318) (lf 1144031961552699468)) (node (lf 55530505183301) (lf 3178761) (lf 5100797980) (lf 738667310877016076))))) (node (node (node (node (node (lf 548883) (lf 103363489005580) (lf 548883) (lf 548883)) (lf 47834058006599) (lf 3162383) (lf 131948912050204)) (node (node (lf 14027202705) (lf 108864268386374) (lf 14027202705) (lf 14027202705)) (lf 1777753) (lf 3457387) (lf 8486529189186280128556)) (node (lf 8486285992611741450374) (lf 8389501029) (lf 95666437570606) (lf 126450682822714)) (node (lf 11363716797751741530148) (lf 2040055) (lf 1144031961552699399) (lf 1144040757645852748))) (node (node (node (lf 1171591) (lf 7674638249566820237332) (lf 1171591) (lf 1171591)) (lf 13490512069) (lf 3309863) (lf 138546787237916)) (node (node (lf 2214797333) (lf 114355518275664) (lf 2214797333) (lf 2214797333)) (lf 14497218720) (lf 3187075) (lf 95662612365358)) (node (lf 3020251171) (lf 1974385) (lf 98964972617780) (lf 138546787237946)) (node (lf 16577405079) (lf 9445854497302812360920) (lf 94561892663324) (lf 1144046255204073550))) (node (node (node (lf 1384593) (lf 87967239208992) (lf 1384593) (lf 1384593)) (lf 12322920488879407095878) (lf 3359035) (lf 1144040757645852700)) (node (lf 1319055) (lf 108203214782563847118798918) (lf 95666571690012) (lf 963865983540887598)) (node (lf 26941189349391) (lf 111830139851395718072385586) (lf 138547391594554) (lf 1135043453861691450)) (node (lf 1116994424494424216) (lf 17181942004) (lf 963865983540641820) (lf 9372081021903331885156))) (node (node (node (lf 1187857) (lf 1153030368069730352) (lf 1187857) (lf 1187857)) (lf 16376168596) (lf 3178833) (lf 94563100737580)) (node (lf 55528894308389) (lf 136905372803301) (lf 138546786828295) (lf 9298194936729743179822)) (node (lf 91882494582086001678942224) (lf 16980549861) (lf 139646903238732) (lf 1144040757645852736)) (node (lf 17114325167) (lf 17249067261) (lf 1144013269854748700) (lf 96763667791920)))) (node (node (node (node (lf 106501) (lf 8560226075896518934540) (lf 106501) (lf 106501)) (lf 98530627489893313900199942) (lf 3195157) (lf 5235114012)) (node (node (lf 10182728842672787832836) (lf 140751985410136) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1777879) (lf 3441009) (lf 9371972904725949218860)) (node (lf 3825541157) (lf 8389500973) (lf 95666437734446) (lf 139646432968762)) (node (lf 101716973740181) (lf 16577781975) (lf 1144039658738401380) (lf 1144050653250650188))) (node (node (node (lf 204817) (lf 846773497035620374) (lf 204817) (lf 204817)) (lf 14027399365) (lf 3457325) (lf 1080981565829988380)) (node (lf 5973155865) (lf 843875) (lf 3416479) (lf 1116988373153038382)) (node (lf 3959775267) (lf 141303419314353) (lf 1116991672560844852) (lf 1117010363385823290)) (node (lf 1107989974287270054) (lf 9445854497302006923448) (lf 963864884028997660) (lf 8855473100950141190230))) (node (node (node (lf 7379454317793767374980) (lf 7674737337554715590692) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 62127843434573) (lf 3522875) (lf 1135043453861691420)) (node (lf 104464343285902) (lf 135255501365414) (lf 9060220956) (lf 1144009971320061998)) (node (lf 34637770711055) (lf 16510779570) (lf 8926101568) (lf 139646433067072)) (node (lf 1414197357163462698) (lf 2089087) (lf 1116988373152940060) (lf 9298276032309361573990))) (node (node (node (lf 5435957263) (lf 140749300269104) (lf 5435957263) (lf 5435957263)) (lf 52232775720983) (lf 3277145) (lf 1135001672419328044)) (node (lf 99517413499043) (lf 909421) (lf 139646432673799) (lf 9372062977818008420398)) (node (lf 1080961229026328720) (lf 16443547829) (lf 131950455947342) (lf 1144052852273938496)) (node (lf 35738356162593) (lf 17249050873) (lf 117653516009500) (lf 140751447810128)))) (node (node (node (node (lf 1155205) (lf 1153018271159943182) (lf 1155205) (lf 1155205)) (lf 126458200121478) (lf 3178785) (lf 136347495530524)) (node (node (lf 10256777027746147745798) (lf 140750239809598) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 2040025) (lf 3359091) (lf 9372080991117006307372)) (node (lf 7046897705) (lf 7584211023) (lf 1080959577006932014) (lf 131948912148538)) (node (lf 9002857885867424759972) (lf 13872496543863466164312) (lf 1135039056553410672) (lf 1144031961552699470))) (node (node (node (lf 1253511) (lf 103364160110614) (lf 1253511) (lf 1253511)) (lf 44535388872717) (lf 3375413) (lf 1035953265466703900)) (node (lf 12416393365) (lf 107598678076771388835266596) (lf 3359103) (lf 95662746632238)) (node (lf 11068532859376786292772) (lf 958547) (lf 8926101562) (lf 1135032458745249850)) (node (lf 1107989973884518550) (lf 1007675) (lf 1116987273641295900) (lf 9150666042126304673878))) (node (node (node (lf 42334217805837) (lf 936839988267057190) (lf 42334217805837) (lf 42334217805837)) (lf 16174948497) (lf 3522881) (lf 783720898397323308)) (node (lf 1297071879269613592) (lf 66527500755045) (lf 126450682527751) (lf 1116988373153202222)) (node (lf 96768768655502) (lf 8121131061) (lf 138547391594560) (lf 138546787237952)) (node (lf 16912982188) (lf 14093884496544902529086) (lf 98960341893148) (lf 9372081028500401651824))) (node (node (node (lf 3288604689) (lf 1153025970560024632) (lf 3288604689) (lf 3288604689)) (lf 103367511432038939215151174) (lf 3424613) (lf 1026915279751970860)) (node (lf 8412490009117514285188) (lf 909411) (lf 94566926090284) (lf 1144013269854797876)) (node (lf 3959857203) (lf 8121147495) (lf 139646433083397) (lf 1080981565829988428)) (node (lf 1441187619047604256) (lf 3416479) (lf 136347495383068) (lf 846758103201513484)))) (node (node (node (node (lf 122887) (lf 882783598598979598) (lf 122887) (lf 122887)) (lf 5436416069) (lf 3178789) (lf 125351037091868)) (node (node (lf 1677910037) (lf 8560226106682844512324) (lf 1677910037) (lf 1677910037)) (lf 17248755921) (lf 3408249) (lf 8486313017503677579310)) (node (lf 11879653541) (lf 7449927727) (lf 1144009971790233646) (lf 117653516173370)) (node (lf 12819308711) (lf 141303956283577) (lf 1144050653720461432) (lf 1135033558256894030))) (node (node (node (lf 1253509) (lf 1153022670414479392) (lf 1253509) (lf 1253509)) (lf 52232238784583) (lf 3211577) (lf 1144039658134208540)) (node (lf 51129505521685) (lf 1099005867796758692) (lf 3473791) (lf 1116988373153087534)) (node (lf 103915728511141) (lf 974899) (lf 126450682773511) (lf 1144040757645852730)) (node (lf 11511056563710483300376) (lf 1711436586065756252) (lf 95661404307484) (lf 9372062999808240975958))) (node (node (node (lf 11543879812) (lf 140750106263600) (lf 11543879812) (lf 11543879812)) (lf 16376332484) (lf 3162439) (lf 8855220876281263800364)) (node (lf 2617548835) (lf 132506789404901) (lf 131950455947292) (lf 9150548926545760272430)) (node (lf 35737416622125) (lf 16980582645) (lf 125353251864652) (lf 1117010363385823296)) (node (lf 69823350956091) (lf 17181958390) (lf 1035926877187244060) (lf 936838889090973732))) (node (node (node (lf 11879456911) (lf 140750240579646) (lf 11879456911) (lf 11879456911)) (lf 118761685827734) (lf 3424615) (lf 1116987273641574444)) (node (lf 11745419427) (lf 7584194661) (lf 1026915282100977708) (lf 1144013269854961716)) (node (lf 12148170915) (lf 7986798679) (lf 1080981567239487574) (lf 1144039658134208588)) (node (lf 11953832472922519257092) (lf 3227913) (lf 5235015708) (lf 7674638245168773726220))))))
set_option maxRecDepth 524288 in
private def p13883 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x172c10685d3053a09dc08c418f8b8a0d441a985cf052e098c1ad85bd031e06441a78385073a0e0c2e382110b960834444419387e60b9c15d8193075d247648e81f292d30e344ab4967825207224b2c1290b49258e1f388de92c30e1413e494b86020f0224ac94b097910c62188494885304040aa4167806610a40b343e383d20f8a4afc34904c5257622981f492b70c04472c35b07790dae1c688e4869b0e4408282ce836b0dac1e641ad836a0d340d649598112023a010c08f081e00824abc17d069d25561c98280883f100c20f40118022103c04b43d79166232c1eb445588aa114c46088b307ad254e1db895105fa113425f83d692a30cec1a1894f91da253646181c8929711c41cc4949867e07224a3c39105a12516191812d088d108e211803287770d4c1dd4943844e08524a0c387124124fe008840f881e104a49ec32307b90e9e1af83a6927704140db4939861a0f02499c387126524de074835d05690f261b583c889070e34241493586ee0d1a499c1c5075524c607a82ba92330e3c16744a1864a1282484c2d3057523ee131826106da080a47ac0f505810f7e1c483de91b30c3c1de48d385a6081416648cf91ce0ef2463c3bd1222072a462c18f012122ee1fb849e91730d5416b8398897305dc0e54169806610a40b444b786da0ae2257c367057109de1bf84bf097a1204235847504ee0b4c14383ae89530c341e144a7876604b447d44a386be0ea2090c12105d5128609282fc89370ecc46742f387662312178c2f305e1124e1d988b889230dfc4844489855e24c223dc393118d11de1db88ba8043008446c4475855e246222bc3b708ad0b1e1d984b6839b02dc469408d876e0732008c011011907fe15782c681db004c07640eb802603aa04cc01503fd01660078058812f008404b409580420262030c0210129007e00f806080c7007c03140fb804603ea047c011011d083e012820e87b30ed41ec42c9855e0b22216c4af0859118625c847a88bb122422e440b8912102a22dc48908c1116624d845a8863116421842fd89260bf2239c493092111c625184a08877128c21d4451894611da21ac45108e510a623a8434884f11d4213442388ea108a212c4a908e1100e2538424826310a40984033880600ca1fec3fd006507261db81c883970edc0e541cf876e073a1e1c3b307850f061d983c0916b0ecc45a43dd876a0f7215ac2ad0569046619088f481c3046407048d580322352083c02b020d084e0168212842300b41084215805a085210bc02d042d017e00b805e80bb005c02e409180320242032c02700c9080e00e8202917f0ecc45f493186360b2246ec10511b924be1c2836305220eaa1d8c38505010ebe1d78349076124b61ac892b825a078c19184478766111a494c359060e0ef61d983bc885f124c21749278032007413343bf87660efa45dc12d117523761718383059d111e1de88dd088d11962498464924b07840ef85069247006400e891b86c6246a47fc3b311fe0ef2490c363069d247e0bb818690fb005c00d816b028106661b28198833b06741a741998032006c0be81c50331212e43e884b056621e248ec8cb08a511e6249847892370a5c132491986360b1a1ffc49b07fe00ca48bc46d0823129c208440f8952103a46cc089012d101646c840484af095c027449986ba0d1e2518499068d10e62578438880f129c203491589521012489c09d0365163e2c6858f009d028e05180af04f112de18783c088d7128c235444f88b2113a240c4930901111e25b844707af0ed41eb833f0391244646584aa921f0cac0ae8154921b07a445648e3855e238a485c37b06360f52484c20d058d241e1f888de8803100401949058382106c220c49b0881111623a844492070a3c14044ad871a0f7a243c31507a90bf624382fc87170e2c1ef43f787ee12b21edc24f06590a161da83da82df07dc25684af08a905b61c98284808f05bc023816c92030e4c04e81b687770ed41dd88ff91ce23f61da837b06360f5a165c2af0595120e0f383e087f70fec24182fc91f70f0c47cc2fd095612e424148f788fe12f247ac37d053a0f52231c49308c523ce25684af091923c6459848a91df0c54476c3b507ad23ae0b2832c91d30d9c15d48e791ba12da472c3e707c511fe251847e890b121417e48e3841a0b2a470c393013a0a121eac3b507a9237e1b483c691bb12e42554433892610ca0e1c1c30066110c200c4890801236e20788d98952106246bc07101a522be00c817d012103de1c888ae81c3038407b411b8056046c02748d5816e0242469c1930121016e00b805a884312a4210445f894e117a468c3670791233e17883c3092f12ac1fd8447092e072417d834685e30bc417a834703921264251844a919b0a5c15448cb8972111a45ec311117923261da81e3064604b41ed88c303990ade156835d06160ada463c09d0501115e09481cc87f30fe422b48c587820bd40e448bf86b60c3c1de4449876a22fc1fd84ab117211241fb84bb07b20f6c19982ef077922e60e583391171230e25d88c1895e112245fc3b5088e12dc0e5833f07b122f602b813a917705dc0e442b781d20ada45cc1cd05ea0ef245bc407094e119a242c4af090922d61a9830d07790e6e1ab81bb073522ce25c84b691630da41e648af820a0b42456c38d07c9198609681290cc1) (ReplayFast.packedGroup 6 0xc8438a830d07aa12ec1fb85f305320f024f8c37507a90146147847a803f014400f487786be0f1a0b5c2a7016b02d4048415783de21da0a0c2d311d1030e0b5814102ad02f605e80c293cb0df44f849a986f6279249bc18113510c2e1858936940b1b84373820d0db10b361c482cc94070b7c15e401181120042500c12d03910f6e18183da922f0c54194423d814a245a0fdc32903f608f24ffc303134d0a561318267052a080a4fec30d05f927ee1db8129060a0bf24b2c35512c927e623882fa846308c413349f786aa0c2415a49f582d605524f9c2d9092127c6190829d07b927be19183210db127b614e85ec91a70afc46740d986020f0a06bc32911a6091a017c0d7005e03620a0c07d028127ae09683fa936b0edc09489b4890f0dd424349e9918624c24a7c1e3064604b44a743fb864a0fea4f3c321061e25422e4c8b3119617224dfc2af137d279618d82ca92f70abc4bd49e38302002a224c1df089110ae094831502ca06d4215882a93bf0c444ef49e1916610aa0cdc01b0032066a4efc32112a527760f089da91d70c1447549db864623b24d8c1e5136127661c882ce93af0c5418088ce85f7112c25e85c885ef0bec17b493f8112027c49f417382c605ca4eac16313a924760dd891c93ab0c6419649d381fe05524e8c2df069924d6157893492270e4c489415f824a057c415490f83ca243a22ec45d069d273e17d834303910ec614983b086cb0e1c1b281c507590ae6112841c83f70b4c0fd82b8939b0e0c16644a7861a0c9425349cb805600b416847c386261f0a4e4c0f911590b2618982d906ee0b2249fc93f00c1271e16c8377073126b60c089ac9277079449d49c583ba270e096808c93830abc18e82fc937f0c741fd49bd862e269a4ddc379073126e608281ae82470d3409180f6936f10c419649a7849e0ca2456c17f134d038e08080e29083079c456482b80ae0c4409c48079056201c05e8840936b0c4417e40c3818621021edc31707b51f0e16c832a84671f0c16b87ca82e70c64195411f936a08cc34a40e181c205540ad811f02e526d60b2815f0dd924ee1c8893a936700a401380ce8467058c332413f860a04e2090c13f05760b04119812082e701fc0b9422d925e0fec2454123824608b417640ef82fa03bc4d649b1820a0e441a681af05a606e41cc49af85b6263a4d6c0ff01c526ae49484ab119622cc1ac8307118e023419f82f911d9263e18c898e9353040c07149a781de038a4d2c495126125ee096831f076e25ea21bc0e912ce10dc2d2490f869a0414169890e879312ac17c83c893470a4c23d49a181ee0d34108c22d04210ebe1d7832a8ff7015c3fd48cf919e23b212bc25504ad2666472891108ed259e0bb89668133088404c48db814e236a4cac3011331263e1808994930b02844c2495186ea263a0c9c36503250e06190838085ef0bdc4a84491863a1242244c37b091111d61bd8474839b00640e648f587120f921b7c36f11e9267e1138210933b089c10940e18036038248ec16307f916961ab85a487fb077448e89888793232c0e442ef83a20f2215fc2ef05ea253a111c22300f60ff2026c36d057d0126026804902e1266e1b082ba88bb05fc005409988ba026245cc1bb125222ec45c499982ca23644cbc8f3065926560b1832a9327101c2088063000201824c8c0f101c5263e1a9896a81d702240754959813e256206fc0df01f526061148210883b100420e80d488bb117414644698176263a041c08300b9013e091804e81d7027c4c080ea80d30144034806288cf08ac108407d80fa01720d1c1a303391166129846908ce116420380990006018a4c7c123038d263600080588323064446a498b86d20f2a4c4c1dd08ed261e1a983bc836b077c09483d6827b07440da4135826a0bd409e4985821e07b40df49838212037c076426585220d8c1324981881e023a46dc0d511b6023a4bfc315049e0e024bec09f01d702240304005800a03aa20ac415012d25ee17e844d039d25e6025804d038d245e04b8917051918de16c82db0c6d25de1f883c6816302c40484437919610da264c4c90996013a4bac22f04050b5631d864905aa190a4b9c5f305aa17c24b8c8c1039525be1b383cc92630c541ba88ec88df0dbc498445d88ba11ba05cc0b901211246157849088c31184255496d896611cc194496b919e0f524b2c2db072d065e1b8819692c317441aec36906b9172647682f903910d7613b85cf11be0f9c1f885d30b8217341e6835d0b7d0ebe1cc8471091d0d7618a8375031e077c47684bd097610ec460835d05a60b6c2e482bb01ca16941d785bc9267059409b45a58376247a1aec4bd08e212fc239818f125e0e642d281bb06b924be182816506550ebe1d781d112c90ebe0ef83ab03920c140bb85a506bb07442de427787de237a0c7c351031e17241ac835506ba17442e785bd052e0fbc499418f8b86063c2e88277120e173213bc18f0ba209dc46f43ab862a0e760ef895284ef0ce4199835107ce0fbc2e985c10b9e0c541ab85bd079a07442df85a503be04a44a7418f86a20d4c1ad85cf0b7a0a5c131825f0b8a08040c985cd062e093c0c7827707d2174c1ce85cb07060b841d6439d8b8a0b0c109838112c2171a1c0c20d02320a7425f8465048d09de1a985cf052e0cdc1a883af125e0eac17085c70702)) (q (ReplayFast.packedGroup 6 0x4dc039891f031607f408b80a90226070a0cdc1990772066a0ccc4f9003a0dbc27b830d01b213ec283853b0a6a0c8c0f08359119e0dd40cc854489f700741b784f7061a036427d8555125a142a27dc01d06de13dc18680d9124a06bc4d5851289f313dc18684f909f613944a284e509f60c8c27c84f7061a233c1ba89230a8913961ac835b09c913ee27c80d90582144c49484ab1166099447683210a1d099606c8019003a0dd41be851904ca144227cc0d909f2078c0ef850a89f3036428381e10a6913de06c87410a1a149427b81e10a9d13de160855f060e036428689990a6d06be09681ae89db0d4c1ad852e89cb0b042954361803600745014311862a0caa176c865046e200a0ecc315125d05ae00d801d06c104ee2c7857c81b3248c0b5892701b213b41b687690b1603a41b8813309ee005c00d84e503b21fea06cc0d90276249c1b8835109ee05ac1888375003200741de84b1095611c445982610e6a0a1c176839b0a52046429342ed8aa204642a941e783be259a0b5c2c10ed204ec27b80d9079e0024020804309f221f41fa82ed09f615442b5816b03ce15ca27dc375007a010c12c85030e6a13f427d857d05b615fa27ec58b05b6165227dc29d124e0d44190830d12d513e61ba850109fa0d4c27c87350642156c27d413b803200742ae813b0b1115762ae87690b39157627b830901b20d6439a858106fa15c4190855b853a25aa27bc56309ee0b042af44f781b20dd42b38287051e156c24e84ab12ca158443e890709ee159445f87410a49156e2ae80d9116604642ad4567803200741304503802e007440888a1046e22a2276c37106d214c206cc8410ace1da442084ed1246006400e80d902770db413340d98b3e16841a985990a06036425984730606163409d85788a0716642cf803d0032005c00e80410086099c1b6858d05da15e412c82db049e227c11d880e89db21042b38841058213b42c642c1803600741b682c089db21043b485a10a06006400e826706e214cc07484ed002e006c14c80570ff9126615684988ed30da44934741803200741b8826686c30d84160419b83ae066a27ec307061e13f213fc2d904fd1cfe1f688768b1f163c14e856a8e770e4c39cc37112ad1cd600c801d051e09820cdc37102fa066a1d3c3ef074d0d3e015802702b5089e113820285ff09741a741e785b609fa091c12306d217e2091c3630bee17a409181e706e217541ba81bb06a222e4494801f096212ac23888b307322774169834d0b7d048e2fd85e906920f8c09181e786da17c2091c5f506e217540dd83950bf60d4415882db05fe0da42fc8987096612c42398471131e271c2df801f03ce048a395c72b113a090444d472b848a090c44c4011813e0042380c30706b223fa375c0c101420352348c07901a9058619588f3059d047e08f81610ed5140e43e850288bf117c107464986260c5c3d041618d86058433a4593852e0fd22c8c6510c7e0b5c32343a785260e9a231c6470ca20b6432643ff921623dc4d44343861e261a170c2e113350cfe186835305b225b425442e3864227c213fc30106a6118c4c3422985c627320b5c56f0ada002a022c28f008a098c130836d067d011614780b1012205ac13f804504510cfe14782030096089c04883ff04c506061c98181069d07be0f7887e845308a412c41af86460b420c3c3430faa1d040c381df0ed1061e2c8859300161d044f183430faa061c4e186eb03ca06bc07f89010f92085c3d187b7041a0a7444a41af83ca040c48089a0830f19243a083430faa1134225844f085e10ec26088fd0f920e4408181af0372061c48087b702321e8a0c3c8fd0f9224dc072810303ca1bac09689db0e560ccc19f8691030e22b438041af835e032c0d9472b926e039445e87888687258c3e98789061a164c2c8838d07ca0d0c0ed870106b60ef425588cb09721d02390c303063205844db882a891323f447b8488893710ec17d445d86fe1c821a1c37108b90d060818946845b0c14116433b855a0c1c47c8928866b0d0419a833b0686126a223c1df05a3111c168833912990b464768333088d0b3e18083bc850b077c142421185a208441674721863a238a38ac90906551c1e1b8896887bb0c8c0f083dc867b0d1419e83370793077c15fc2bf11a60f241de43e187d60f82379c2d7092104ee18b813a863f0c7c0ff466b876e27aa29fc8650566212229ec34d003d129e16b8474892b077c4674463862a0dd425984b1095611cc23888b306560e640f5893082770b6c4d34073827601cc09b413980f601d409c440986420c8c35443ff869209f21ecc37d0c610a1614283d905f225221f1c3eb07c508d618a828480db01b425440878532129a024c049010e0962091c12304690f064e28911130d08d61a583491371008e0128023135106fe2008443037d081e1ba8495090d07ee18b83190db505a62598473131d04560b183da822705a40898115073101b647989d4809f08d4027401f8e420f0400f89630e7d007e38380510e560f044838739062e0a741be8119097e11cc25e84710e2a11941278247040e092c1ed806d06060ca408a846306d214fc29e85f313aa19ac09e88df0de60fbc39d82db07361cd414581fb07fe102400f473d83760d5c1cc45f382ca0f6a1e0c73d0782243439f43c18e420144395837d053a) (q (ReplayFast.packedGroup 6 0xa7408c84bf09020fbc1f8868b0d1200640058669052a074c4f988c9032a1a1c071865a84830a642d8423186f211fc238893503fe09ac1cb422b86aa114423882b5073203940dc8196842b0494390420f862a04a41ce41fd8252111a0fdc177093107c6118826283d7077c47688c30971070e101836d04c506be09489fb089a02320cfc08b04c503f60f1893c802703f417289d8801f003c00981650269066e173846e833308bc12c403f86c60a5c01f88cc830b077c47684bb11820fdc1df833905e505c624888f70231002600489e282d7002412b411b8012046a005c009001505a622e88f713c901a61218253116e01a20aec0710dd504261d9833a8037093c00d40df8212037a0abc31503f505361d989fc82970c14499414986ea2692001c09f011209d40018414828f210c0f68874828b0fdc460817711ca0bd40e4410786fa0f2206cc8af05fd035e14c84a880e700b40148291070a0a0a036c17d1281013e004804e8007102c22d80630006083a021c00f00ea00ca020c39107260d244a182150456097a01fc0b504c500f61b18262803b0c5c2398465049e035a00dc317048d0066004834b001605fc0e983cc802f005c42281eb107d005e0f8815680131d04004400d871a0f8a004c01705a6002400d801d00e600240ae85610a9e03642868163002e00f40208171001a006c00e82db0a7e0fa42b1401782ba00242b080090a9e005c004806d0ed215940b4895a802f036428680098012154400b80d90012143c0ae856d06321da42b9830d001a01b400d801d12b6058c259847306560b4c1f48571135e01342b5401782ba036401e8017003a010400c803f02e20bb201fc00902ba15b406c803f0a1d0066004815d0ada03642878019007f058c2a84019807a057406c804102e2057401e804304b221aa004c00d001207a447a400981b2057400c8517049e0c5c3b4851b061a01b41ad803d008609640328017001200740208107042614540cc803f028e09144068857047605120a3c0d902ba006428b824f062e1da428d830d00da0d6c01e804304b201940a38815028b0f0c162896c807f1da406c851b061a0d6c00b801b1016213c11d83c3067e12cc28c847302d60ca41598512803300fc00c81db028a00f4021815d04b2003406c8065002e007447a8213033208dc3fa823f0fe105160ed800d01b200240208043048609040a788f5020e084c42a40198032051201fc15d0ed200642ca830d00da0d6c01e804304b2036403281490fb6051c01f4149803205743b48595061a01b41d9803d008609640a2814b029a05241fd84ab11c905260ae80d9007a01040b887e4828b05743b48595061a01b44cc8540807f12a4255866b0a81006601e804302ba096400680d900ca006c127814500321f7c3f08813007e07a4426403f8606052c0a683db07f6122a00cc15d007e1da406c803d003201040b8855702c6209a01fc06d02ba1da406c803d0082061401f81710aae058c42c403f829205743b480d9007e00f402081710aae071c0b1816b10d6162c1d082b310d105260ae876901b200f400e804102e2155c0b18862828b0c0c03683b306b605141de4147802e007440e823b0fe505161278303064a00f4021815d04b2003406c806500da002402084b309561194239832d06520b4c0a382490fb608141fd82cd028a041c40a4147849e0c0c00c801b0296051c0a483fb0fc61fac3ee87df033e06143f4400d801a15640ae85990ed2168406c851f00da256c2598473131e0b4c00d801d033601342c6419b801a036428f87690b42256c2598473131e006400e82db1236167a036c527007a0364032815d0a5a14142918163008205c40068533008601b440b83df10e20914109886680db1da4298800d0a660fa4276852702ba14b406c85050a46058c01e804102e21da42988301002e0074021852504b2093c43187ff047601b20aec15d001a14cc1c6815d001a0f8c299415d9246057400681af0b1a0d840cd81c2835f1da400685a10ab2036428f89290956232c4c4854a82bb248c0ae81af03fa0b042aa41fd84ca010402182b105d214d41c481fc84cb14d41c681c30aaa07f618380d90a1626640ed83e48387006c00e82bc835f248c06c8041007e071c0ae81af0a320b042c489290956232c4c48544835f010402181c3056206bc0e181bb003600741f5884a8387006c00e81c3057a06ec00b801d07d621e4402855f047621ea0e1c04100860b040d7c2e907120f8a0cdc04100860b04174415d92461da42ce85570376036428d854707d6066c198815d07f9066e49187690b3a155c06c851b0a8e262422583eb05a6066c1c58582833711c41ab81bb13750666395881d103e08fc40d40e982ee253a006c00d0ed203a4491859c81d300342a3837501d2062e0f1813b825a276c089c4bb11820232074c0d9001a1da428d40a983c606ba006c00d124d01ce026855e801b0db41b1800d003200741308735050e03a42558073116602a2074c351059d02a62c081190ae101ce25588b3096211c400683cf007e00f4020804306ea121c4b2813a801b0b040cc819b09ca13dc186800d125613d429d82ad06460c341da812511f20ef2006c4f7061a0ed406c800d0986141427985130a0e099445f80e9055a04a40bb84b309620d1c23c842f087611c419e82b70616) (ReplayFast.packedGroup 6 0x38e07187970ec61efc0ee835302161df2071c1e301c6113c260810905ca1de2084c37513b502461f98160810f0424043819301221b6c36782991156040c10882171145024609781030299021e0c9809102a6040c04341938212058614b82a5007a0bd401f819312e904261f981030212053409786ef0a421ba4106800b042e1b3c06bc29901ae22d2097c29d089204ba0a6c6db0dae1adc369835303be23fc18686c482130fcc0488153010f021c0ee8153064a04b44e28109089a113c240814d096a0d0c45a87870ad21dfc33c845d0016002403d40878ece1db41578353010e1d3a0a9c29d119102460a987ab0eb202443ba4153825a0df419181e313b60f5c25d84ab1182124a097c6c30d7e1adc35a8321053a0bca085c29902a503ee4e481d48037243400d40d7910a06642594091861a0f0203dc0f9132100ce4f98461059d006e081801b00f61eec3e087330b0a161c3cb87b504a600cc04887be80670abc1d9830106a60b641bb82cf02c212cc258848108e611c416481ff0652271c1cb810b04120944057803305fa109c096812f01f501ee00d810300f61ecc39887b901221ef416c87b90f2a1dec181824f122e122c45988fd03be1d8203dc01b0206024403d872d0e3e007c397825306020d4c16c81ed01ae1c4a03dc07b0f5e061c1bd83530f260c843bb830d092a1d7203dc253037e01ea0f6c4ab1166242c259847309020dec0ff823f122d06fe1bd820303be1d443af81bf0e9901ee18087b106ea0d4c24a875a8037040c00d807b0fa21eb43eb831d01221f6416c89f308fe123c3eb89ff0f2106660ea81d709020cc4456407b8206006c03d80910f4e1f3410682170f1a0a641fa88a280f701ec394801f01221d241a989f308fa0fdc06b871c80f7024403d8199041a085c0f683f51146222414c81d503ae15a417f41ed86020ecc0f684b3059e0ce41a9897b0ddd07b624089c113e604b437741bf8532093c0f6419980f6085c3c3829907ea0b8203dc30104a60ecc3d0857b0aee1eac1bf835305b205841de84b309621204239847104620b240ff8329138e0e5c0bb8179021a082c03d828b044606fc201816301f5036e14b88cd05ea0a9406d81988467221c441826f1065055607989ac8037040c00d815501221d0c0c387a50f960834157829d0642165c08c817107fe12fc11980f900161e2c0048991136a1a4a0aac01b020602440aa8727003e0c2c3a341558206006c0488155053a0c1c10683f5042e2292183c155053a1f3c24384bb11820fd43b281df112e079437383470f0905561be85750f521e7c16c875703be24c424484bf097a03e4239847103b21cf434086fd115a002a032c0ff02aa01940ad401b8122040c183801b0e46061c08c835309760fdc06b87168037007c195829d023208340b884bf05b2119400d87188657007c1be832b0e490c1e1a88187060e0c8414e8951061a085c1b08780860f0d4c3cd82af06360c1c3cc856f076a002c3b88009061a22d405484b30daa0bf407f8129132219f21a8c25306020d4414e811912a212ec1fb894b0532085c3c18361841a0fd4452435186020df41a8832b0eaa077c10143518f3a0d443a94091870e0a5c490803d00da002401b809086a30d4c24a434f919607744e7866a868f093c18181dd13aa273c335848a82070e444e583910206002a170c8a31156084613a824510760324410420386020c5447788cf09760ce44b840f581ea0b820a6c6ef0f1e04b419282990299067e14e89508207040c10840b980960a5410180b904bd06260cf8188867f0d3c005433b911e20e41378892803b0c0c00e433585a605c2185c2d902e109961598264860f0df44948307096612c44b5848108e20c2a198c0f908b90c2e16b830b094d0cae1808353062a0b3c4b584b309621204238832a865b078c4f480e286570b6423a830b84da0e5a0a9c335010d03f60f180fd08ed053619a814c81830f744f0815e80ff2024060889080cb01fc064815300c908be130822f11f507be0f7885e8183030442141ad820a06b20fdc3b703f50bfe077800a85eb0d8c12f41fd861e07f2179c30d12a10bb638889e70ccd0ba61ba81df02ee27e41cd42e5861a02a216ac1dd14010b4616881df03c61af2168c70903c21ab207ec8c301f9025e20b8419082224544c68096859b01ac06a420f8606083a162c3a508d10b061c283a6857b0d9c38a41ed86260cfa00bc01703da218215bc8ef11e20c42037c06f00f6205a15ac2b306d20752159c3c703a90a4618083030c310a0e1808997059d09ae2fe8267849e17fa0f6c83d03da216a132c35f0795096629f887282a7054c0d640bf869a095a05ec0bd100e02fc06087f6817b1fe405e882284af0c9c31b82d4817702ec2064253862a1922124c36d057509061c3824082c30c041a981608437267c133410f881e256205dc41112f900160878985087a10fc2088421000a0182001c21b047e000a040c3710722255a027c12905a1009e04080270176013a083c17706b6041a0f8c0a303ea028405682788097012c04881f0848f00a401581ac80330064339424186e207141d440e3825a078c046401989fe038c1b480190d0a060400540e3921a1a3c346867b064219dc120866909fe06141b983750012248434540198032258c347401991be22c433d836909fe)))) (q (q (ReplayFast.packedGroup 6 0x32c40b883100d60b3420b841110e2264c04a824504d209bc433846710d9001606d80d1002e0014438809d095a026a002c0db01a2005c09785d710c2216c0558831127e20a442f81951092261400284410266106c06988d700ce016c401412f90be060c15a41218e76006a08fc17109a5044e1828165085e11cc089411d83be046e174828702ee0bec21d835703760622081c35306ea275a078c01b0c21038e1c889ca811b038c2e080f10ba6040c04685ca820725842df81df031e23fc18685c2811b03c42e9835d04d2020404640f192c2063c0f484ad071a23d41f083e90b8a172c2e680330b9d038e02885c680a70da402983c680c3038c31a83790ca1014e08183e705460a7c4838297051e0a1c23380530c0e183430084cf04d617fc005834107021812029c3b900a6018431a84f10ca2193430d862900160c0c1a084630c8e04744de40618772038c07081df03d623b425e84bb098211ac46083f908ae072c1a2817b01e2018414e85db027a16b2078c5dd01bb04f42d7406183e209e403084130822109420b829b108e1a4445340538bea17ec26685ef0bd617b40788315076a002c1818119049e037425f84bb114e1fb42328473090a0a6c12585f3022a014c21a81308227052c07282bc82070a3c00d40c191b205940b74021814a0224010409b8206183202fc23300be0302009c255072609f414082130136004a085c301122d004e009816a8207180414e85fe81e327b42f740e386ea0f62070c3150642188a046c5bf0b8216f42e381070ba101d6191808c800b02840024069847201d4034404f861e013a06dc0510035035e05883b081832234138883681730dd40dd817703be17244ae4087807200dc0e3824680f70ad44c5406582520edc4df405f84da09d441a404b836e06c44bc811a8037006c4b1804a80af09040e9404b8096006c48380570e4609dc483872d0e8a0df414e832107aa12f423889070e2e1c243a281870e5a0df42a188b10016017c0e9866d0182044c356405f920e0da409e86f501721cf4078814080af006c025827700ae044c0434057916209dc03d890700ca036c0e8804700be035c35986a50d4e195414e816500ae200206bc0e10e3a035c33840e181c2019206dc06511620da40e980db0171019639987050d561c4c032816313ba23c41ed40db81b61acc35285090d5e1a6414e800b06ae06ec0788141040d036e18b80db06f2038438e870f0a9a1bdc181816300160d5c0dd80f102820eba070c0db023212fc24089f301c5036e3a487190e160464181824f097e11cc4ea407b920e1ca403d83ef01b502f6182816503b21f0c169853c80f71c943818907116201ec35480bd03a2038205ec7030e4a22c403d80bd0d5101ee388871f06fa078403d80e38206007a025c01b12c6012a070c1e501c60384085410986d20fbc132404b8036012c0898108823b123c23f89f282270da4458811301c60a52089c195021707944d6833e82130da4084804b07de021e4838369010e22c2084c2b31315038e0f28155067d02f64838369010f074c05c89a103ca04844e9833e8097012c48388df07de061c04387a70ed6166c37687bb0f1a27140058103001211343e6842f09021bcc22e815f0f8a03e44c88694810f0b441ba82f702761b5436e86cb0d7a0c8408c81eb097e1a844da813d0cbd012e13b8157120e22c4043804b03a6047c05e86db0d9e19941ed8129086220aa05ec0bd01c62714226842f08e6057c1ed868281c71d6433a80d7849e085205ec6790e9e02040ee8787055e06ba025c90706d204f405c804b017a148400580f111d2040c00482eb023a264205ec0d701c60c0c084824f017a1be4081817712f61d9a084c759123a1bfa071c6fb123a1d3a06bc7ab0f1e1db41278303017b0d3c24589d4810f055c05e813d010e038c363865908561ae2043c1570212021c06b810b049e04641c084bf08e6040c32e85f30d75042e35b820f0cad035e04080d6810f021c33086bf06060eaa084c32d02a60234182867e817b02f407186df0d3a1ae407dc37503d5038e196808d06061de205ec10306fa02f419680d701c6093c1c086bb03d61a7a071c6b703d61a6a06bc6c506161b2205ec0870606023436b897f0dc9023609681e312a5021e3b981530d9901ee0b1830305b20ada032c37506fa1cba00dc90d00360194043807b0e961cc439386b10e1a0df414e81e107ba12fc24080910e8e1c6c060866f0e4e152439881030016007c00481690de603e44c8873680f7021c05e86f10ede1eb409681dd064a1e443d685a30f820edc081800b0fa2023400482af089a26d417e84810d2e0c2422e807b0f8d02f604880bd0dc21ef43b0812d03c60dd408989dc817b024405e81190976230425f848106fa27bc08181530a3a1b0450286e70016077c0f5845705961a8c4e48662817b1ea43ca86d90eae0de44ee84bb11822712043c065010e02440818217003e02f438287330d561c4c39781e1061a0a641dd40bd817a1ca42a6871d0e92083406b800a817b0dfc05e8299061a10240718939095622cc08c89dd0d51038e385819f0e0502f638c87110a720a74106800b110e0bb407d83fe810f021c032c1e5067e079403280ff135a27d40ad81cd03ae017c06380bc810f021c04880e30dc61b4436f832106ea1ae40c282990d8d) (q (ReplayFast.packedGroup 6 0x12fc2178473026e04a405e405582660c9c1e7839507ea009416c82d30092040c029c34d0c8901261a68094803f0c140b28311091622cc2438375091e11c439e847f0baa020400f8475040a17b414e88e1001900de2f8820f0c2500d601b83e70bf60f9c1f783f1009216ec328864d0c1a014c31f803512dd014e16d82ad02520edc0dd85e70102191c189822c806b0f9c1f783f10c1a19440dd85e7006a193201bc3e707de0fc4306864d009216ec0b2830500c2015401b805280c30dcc0308739008901561f783e70ca20fc4326860d06ae0d542f3863f006a25ba024c3690ca21934306813d009100de01b80810bcd00de32885fb0c9a18340c1817700ee00dc39e83af093e0be446081ce80a7194432684630c8e0c4c1d740498bce06ec1ab80530bf601dc0bb80490c8e271c24f84390311012602289a0806f0b4c1a68462806b0f9c1f883ef03a216ec30d873b00c200d40408462806b17ec39d8183006e123c01a848c806f0c144de8628806b11c423f863502520c140b284ef09d60ac4460842d026e04fc02a8035067205e41cc8397037a02bc144842301d900d616a808d006a0b244d08646802f01e415c400d802e18d401b800d0c5d00de00b80370c6202e43004037802e032c31a4017800618bc2f780170c6603c401b862b06b217bc03385af11b212ac46588b3096204a4024808d061a000c317860103ae077c0fe88ff03ce0a140e4862d0bba0f440ba88dd069a18c4169822a80cf03c4024808d006e18ac1ac830d000618bc2f7860103be23fc494862d096623741a6810508f218c416980c301ca27da024c30d015217ba01bc30d0bde019c001862f0bde0124300830d03be07f42d789d10c5a0dec47f803706a617740cd86308093000c317831b13a218b2001c049011a0294319832700061872052c049011a17bc18080a8809301242ee85ef014a18c405681090c6502b630081df02ee0c041ad88c6814b17bc05680490bba180403dc35703be06ec0a44049814a180200bc61d002e180407880dd03be04a44ef40178bba005c31883ed00f5005e1b480170c01000e066862f00060fbc300863103c224c425f8473022a03c2001c1430c5e18040b1800301e2012418183db049e1fbc245866b0bdd03364b1863481970fa425640b98c6a17bc05c88410c6902e6046891d0e0e1772056c2d305b20d3431640a5814a18cc2f781df02fa040c4a08630814b17bc300813d0b5e083c07840338ca2194c31486350c9a00cc0408646809b1cec147804c80b72554058805a81371cf445d88b4813324a425588cb1389009619381650049025600f81df0c09024e0138609131217da043c93111fa190a03bc60d0ba617ec328891d0bcd01ce14982a6805b0c54016403986aa0dd40ef8177037602e4174843701d2172401c80ad08a6127407381f30e7a01dc16e81668097027449d403b81ca1692019c353006500e60bb81df0936247a01bc35b061a233a014c2d3069a0232009c0290025002601480088017002c014c0db005100d64c1841f01bd00b60da848b03b100a6014802d012613a41af83ef079500b6266804b005a07a4278402d89c2012c01581e5098d00ae1ba818a8053133c025809309d213340f481e509e2023401484e106ea03a44ee84cb097607444608011098900a602581e5011a07a427884cd099e024c2748037006a00b40158029007200ec1c3808709be0fb411484d906f601cc26980950366128c0ba817d05a60b9c16a84c909aa113422580fd090207ec139831e812b012c1c3809309d20d7c0ce4087899a012c0f2808d025a07a42788323099e076c016802b0052058c22a81f3037206cc0ba894f06fa05b4269404b812613a413b804b09be133c266809509e2077c01684e11262021c47084bf0102134c24084d113e61362025c09309d200dc01a80290e7e25dc1a4834b06e2012a04ac09306d613a2049c09301a2134407184d9099a2434278837b099e0c84015808f03be131438088ed09aa12ec260814507f2132c0fa846f02fa06e41698913023d024e48684f11366038c0f284d9099a02341bd818a811f0c840fe406f861e019e054808c80b7257c131826104fa0db4113404d854a0aa405a822e804f036c2f14025808e000a00bc375023900561ba811a8023077c22b4007804a005410c841c800b036c0474003800a000c062883080070014003886b00222194063881700de005c4148871054a000c433828f133d005e0088865000e096c152401190e2001c4358011043e031c40b806f04861162008c237002d001e150887110da21bc052826f00222194110823d000e026411d80178106200a008c011012626744c0838f1205004643882a110da09bc0528867043a031c40b823d051a0914003845f08d9001641e80db000a019c06882ab002220a412e8191039a096c04a81a301a2033c0f78027009a0964301401181b60014438801100b6025441840118116019c002801701b60dc404d80951062004413a821b10cd026e1b88269002220c413d8956812b06840d280c9012a218200bc183000a036c00b886100b620c40d280c9012b214440b8159029e0232033c0d10551016e00288d500b5005e002818311aa20a406d81a11062043c0c18005034220c446a801680b720a406d80ea802f25f44144005800a216c05580db019a) (ReplayFast.packedGroup 6 0xc842ec830d053a00840188951004d00c61f9803e804300842f0402f804217841f5801e8043000c2ec401f856a000200ec6190006192a003c0810c8100161478954800300140008839000e02ec4164005800220e4003882d0112027c0024007800e007c445801d00020a8419d801b0019007e12682a5000e020c40488931122096c440821f00d2031c40c401d800e0074147801f0169007612d800112a9001e154828f0552119c154825b1102210c00e8893000220e44448275000e2244000883910860284404807f02ba08ec04b40078556021402e4001804200cc0628843003a00c40d481ab034e21fc4298875028e0434055802f000220b412d8881000e01044444031818a210c00e80b3006600f406a80370003105c20380330062031442188db0002018c0648818807b02cc0628843014e00de06c882c806700cc00d401d80e200744044033818a0a3c1544031813a224c06488190486091444589811111008606282a8803f0dc412f401d80d601f440c40038052243400e801f062e008418180030ca6193c3058011097e11cc1948115011a0b4c16c8052800700c400e80030066009c0118608806700c4001801d003e008439d863107020204321400380661cec0188037003e000c1714037809612ea019c031064e007c18b830312a20a74022800c806300744868029064e007c18b802106060fd43068031137a12341fb804d12b600cc2f340318ca20d4c4ca85bb064e0b4c16d84630c7e11bc02385e6803b00a4486801d052e0bd414b80510c6a267c01e806d03aa02c402f401d934600a400f8021000600c43198119070212fc32283830039000e00f829d000500c600f8021070e000c14b8363023212fc239810b05a60eb4490803d016e2312014c369004b009413b80290062258c3284031801e00442db84bb027a230401385f702ee077c0e54029804a007c18b8021060600c401b801100ea12fc046847306520b4c16c8029027a03ec1a685de8053004425f8473001e00a42d94031804a007c0108031006f00d41e34031862e0c0c00884bf08e60454194808d05a60b6429e40258042007c13b89630c1a009414e8601005b060400540258c12183418182e3097e0094239891705a60b641a68604804b023403a85e8803f00c43138025006e18a400f80370062189c2ff8629027a00b42ed40378062258c3134031860600dc31285ff008618a402483190061012601b862500aa0b6c024861e80ab008401b862506060ca4246804b87ee22d2024c5ff004200dc3128353132a16b418182d305b211bc31085db008f256c25984730051010e1a9831506ea12542f64037921a18a42ff802300da176a018c841011900861278021121a18a2011c95b11ce0042010c021049e189c011802584ee1892011c24f0c4e008c2ed80250bfe00b61ba8011097a10ec238873d05a60b6c30f8367057603942d285ec804b00d446f4023849e189c01180350c520bbc2d6826b09060092011c24f0046189a00fc5ad003e17fa011c13d0b5a007c1354021849e0084133895b0bb60204036862104fe1892010c24f09560fdc45980230bfd005e313845d0c890046010802307ee0c54008801711da0ccc167401780460fdc008895b03be1cec2ea4011805a023400b81df0bda17e400884a50bd600242398303012a26f416c82d3058217da00bc02d011a027400b81e5069a012c0d6817d058a11ea016c1e1005a008c46089310e76268c049402d93ba0df40064023893e008400881df12621234011801680530ca44ea802880470c544d186170c4a0c0c08a890f0119004601181e1011a002400883d30e7611ec4d185d5050e0e6c2fb40098012012a011c93100a9008618a800d06fa046402388ec802f268c0434011846a242c04a400f801e12ec00b400f8022012418a81fd001e018200bc315002207f4033400f80220fdc46c8337085a003c49482c712b62304016804906fa0b4c00f830502ca0c5425f84bd09821204239846b07f223ac01081e1011a008c00b803103f2028c14e80368063004418a84bf08e623ac12683b9064e0f3c06882a70b260aaa00bc0170062044408b8137026a07e4095823900b210143484017844a005c0fc81c1087e110c22284210802010c09c8135024e03b2011c023069a135a010c1f303ee045c05589050d210046010800300e612ec4608057003e04cc01280110bee0fbc2fc4057805a0b4c00f8133069a004416985f70bf225cc1f7805711a101ce1be801f062a23b40ef85f704ee17e2033c04900c304642f640498042000a01bc0110bd9008601084bb1182007c00880548043008401b804783be17b201bc021005a0b4c00f8165062a23b431283330582189c14180c101a209340394021803e04cc18a8327076a00dc046804703c20084024844d0e76024a010c03702660c9c023802d05a60594160829306ca0082024c125060a0594219847302a223ac12187e7094100861498269013a075c417885d01ae008441240379346007c18a80370c9e07f42fb4037805a0b4c1a68257095e2674470402d860a0594188848b116600dc024802d003e01564d185f6809304640014037805a17b200fc037005a007a01bc05505b60dd418a8049011a277409284bf022600da024c2d3072a02fc02a82d905a60dd41828165062a23a4072804911da))) (q (ReplayFast.packedGroup 5 0x210400dc90d005a023400b801b0076026431f401b811a00b4015802d011a02a4186861680330cd43214017921a00b40098019008a0e5400b81df0079005e0098019008a0e5400b802d007a03840274019802e004c01683f3000a077c027808f00de0c6c0f2862100160404214832f1232268200bc02d00ba004c00b85bb067a00cc1f985b706a60dd40208175005e12c425584711166006c47e808d136216ca00bc5bb008a16d4008802309760084005801707ee05fc0cb892901e60062017c01307e616dc45a85aa803f01b400f402d805a00bc04885f4805f000c017402d8bda24342fd85eb00ae0c842fb8375061a0d4c091896b005a0a74006401b825a078c19183d6800b186c022801b000a18d200dc2690c52010c18680450ca21834005801b00d60f04255808d03ca268407f864713ea01942dd406381021644031406b8ca2010c1a189290b76019c31f403b80ce18d401386510c1a00ec16981830ca21834021806b0136186a035c65106ee191c16f8069808a007a01dc0430c3622d4258843b007617ea033c0430ca20d4c306837900ce00840dd861b116a026c25882d3087611c412484b7073603941008287031a022c0e140678ca2010c237861b05a622d4259848100c7020431484910c8d00ee23782490076008201ec6510c360fcc01e401b803617ea017c0db0bd5005e0e2802e801f003c00b401d801e0072030c00f0521017e00784e2808b003c022405d801e075a02dc00f0c9d016600785b880af003c2fc4055801e182a029c00f0c89013600786268097003c30c4049801e192a023c00f09cd010e0078652807f003c31e4039801e0752017c39f074600ba01ac60f0006188a009c00f0025005600a8186805300e416d807a80130dec0048642804b000c2fe400f91be003c01a40158006185a007c3f107de003c0c380db0052185a007c8b1002a0fc409e800f004a04842da4025802a04f41e2800f007e00942d5403f824200561e2803f008e077c0e980150085011e06d83f10bea036c1e280250bd500c61ba804711d9003e018800f07e2012439d801b0be901260188081001e0fc402481210c81012601f81df11fa011e25d88c108ad00c6007803f07e204cc06d81d3006213742fa84db12de00e431c400f807e036c007403f807e036c01485fc806b014400d8034807f0fc401f4045921a0fd2021c13d006101061a983b705e2125c4c3403f81b6181a01ec0030c9900de39d800c806716a40ef85a68027075c0004005851e00140628013054d00c606d8020805f235413140278e76008601085e50bb2000c48385e0804300842ee828f00b5008601785e70bb6) (q (ReplayFast.packedGroup 4 0x15445a85fc8007000401286068003243401680010006014400680050086016c0038053001202344e880f7008a01a44cf836f002500261ba81df0646277401884bf0976016423988c11312008423782d305be01240308172800f00b4000800300a20034002804303be016c18d88fd09762304004808d0062262402c802108de0b4c00340098002010c01681df000623f425f848106360abc1618051001a016c0f2804d001e27cc07c804913ea01644da804a800b010c02d803f000a014c16b800782e20132002c05b00be010c023803f005202040104003803e00041f9801c800300141ca80070012001c00280010006058432640038002001c001861a80031c1c01c8005000e00041ca8009921a00f2003c005005a00240038021020e268c00640078016001400b802d0022001c31c80f508de0054320400783be1c040034011802212ec1fb89290016000c00280170c2603d42378615002b0b4c0b88036801700d4004c091000b006c0168009000a0dd40ef833d008205dc010801701de002a002c005000200e439d8005002a000401c8017001a019c03584b30902018a00ac4830035001648680048013005400b801b005a008c32881df0c4a0064006802702ee0d6c00482be8033077c08389e5004212ec1fb89290c7611bc16f80188047) (ReplayFast.packedGroup 0 0x1b60144006800301222434000860d0bfe046425d83f70c12)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13883 : (runProg 6 (evenMask 217) (s13883,get4 s13883 0) p13883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h64 h78 h79 h91 h96 h106 h109 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u112 (R u109 (R u106 Z2375 106) 109) 112)
  have u111 := (R u112 (R u109 (R u79 Z2431 79) 109) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u101 := (R (R (R (R u109 (R Z2342 u105 105) 109) u110 110) u111 111) u125 125)
  have u77 := (R (R (R (R u109 (R Z2344 u105 105) 109) u110 110) u111 111) u125 125)
  have u118 := (R u117 (R u101 Z2740 101) 117)
  have u119 := (R u117 (R u101 Z2744 101) 117)
  have u113 := (R u117 (R u101 Z2747 101) 117)
  have u85 := (R u117 (R u101 Z2751 101) 117)
  have u69 := (R u101 (R u77 (R u65 Z219 65) 77) 101)
  have u13 := (R u77 Z599 77)
  have u73 := (R u109 (R u79 (R u77 Z638 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z641 77) 79) 109)
  have u37 := (R u101 Z1871 101)
  have u102 := (R u117 (R u109 (R u101 Z1905 101) 109) 117)
  have u103 := (R u117 (R u109 (R u101 Z1911 101) 109) 117)
  have u97 := (R u117 (R u109 (R u101 Z1914 101) 109) 117)
  have good : Claims4 f s13883 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6826 u111 111),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u106 Z1752 106),Z3355,(R (R Z4829 u78 78) u96 96)⟩,⟨⟨(R u68 Z367 68),(R (R Z7747 u30 30) u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z2238 u105 105) u111 111),Z3789,(R Z5146 u103 103)⟩,⟨Z956,(R u53 Z2755 53),Z4182,Z5412⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u121 Z3026 121),Z4610,(R Z5698 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z7033 u64 64) u110 110),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u4 Z1833 4),Z3489,(R (R Z4854 u78 78) u103 103)⟩,⟨⟨(R u4 Z551 4),(R Z7817 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u112 Z2498 112),Z3860,Z5204⟩,⟨(R u68 Z1015 68),(R u53 Z2820 53),Z4252,(R (R Z5537 u93 93) u103 103)⟩,⟨(R u91 Z1373 91),Z3096,Z4730,(R Z5746 u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7449 u30 30) u110 110),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1984,Z3583,(R Z4894 u78 78)⟩,⟨Z667,(R (R Z2611 u113 113) u118 118),Z3886,(R Z5245 u96 96)⟩,⟨(R (R Z1125 u85 85) u118 118),(R u57 Z2926 57),(R Z4406 u93 93),(R Z5581 u93 93)⟩,⟨(R Z1418 u27 27),(R (R Z3182 u30 30) u64 64),(R (R Z4771 u78 78) u96 96),Z5816⟩⟩,⟨⟨⟨(R Z302 u15 15),(R Z7659 u64 64),(R Z302 u15 15),(R Z302 u15 15)⟩,(R (R u106 (R Z2184 u105 105) 106) u110 110),Z3647,Z5070⟩,⟨(R u65 Z840 65),Z2694,(R Z4040 u78 78),Z5283⟩,⟨Z1186,(R u121 Z2974 121),(R Z4498 u102 102),(R Z5623 u96 96)⟩,⟨Z1562,(R (R Z3259 u119 119) u125 125),(R Z4795 u78 78),Z6379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6847 u30 30) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1771,Z3385,(R (R Z4835 u78 78) u96 96)⟩,⟨⟨(R u1 Z389 1),(R (R Z7753 u30 30) u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,Z2250,Z3823,Z5179⟩,⟨(R u4 Z973 4),(R u53 Z2759 53),(R Z4200 u93 93),(R (R Z5517 u93 93) u96 96)⟩,⟨(R Z1311 u30 30),(R u121 Z3036 121),Z4682,(R Z5702 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z7117 u64 64),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u68 Z1851 68),Z3525,(R (R Z4858 u78 78) u103 103)⟩,⟨⟨(R u4 Z560 4),(R Z7842 u64 64),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u112 (R (R Z2503 u110 110) u111 111) 112),Z3868,(R (R Z5224 u93 93) u103 103)⟩,⟨(R u53 Z1032 53),(R Z2880 u64 64),Z4278,(R (R Z5541 u93 93) u103 103)⟩,⟨(R u91 Z1386 91),Z3100,(R (R Z4755 u78 78) u96 96),(R Z5750 u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7511 u64 64),(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z2000 u37 37),Z3591,(R Z4898 u78 78)⟩,⟨(R u79 (R u77 Z742 77) 79),Z2635,(R Z3986 u78 78),(R Z5253 u102 102)⟩,⟨Z1135,(R u121 Z2930 121),(R Z4416 u93 93),(R Z5585 u93 93)⟩,⟨(R Z1469 u30 30),(R (R Z3206 u118 118) u125 125),(R Z4778 u78 78),Z5863⟩⟩,⟨⟨⟨(R u4 Z335 4),Z7676,(R u4 Z335 4),(R u4 Z335 4)⟩,Z2189,Z3691,(R Z5109 u93 93)⟩,⟨Z882,Z2716,(R Z4044 u78 78),Z5306⟩,⟨Z1207,(R u121 (R u106 Z2978 106) 121),(R Z4512 u102 102),(R Z5647 u96 96)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R u112 Z3296 112),(R (R (R Z4813 u78 78) u93 93) u96 96),Z6509⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z6883 u64 64),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R Z1813 u97 97) u103 103),Z3422,(R (R Z4840 u78 78) u102 102)⟩,⟨⟨(R (R Z487 u73 73) u78 78),(R (R (R Z7765 u30 30) u64 64) u110 110),(R (R Z487 u73 73) u78 78),(R (R Z487 u73 73) u78 78)⟩,(R u106 Z2271 106),Z3829,Z5187⟩,⟨(R u4 Z986 4),(R u53 Z2763 53),Z4218,(R (R (R Z5521 u93 93) u102 102) u103 103)⟩,⟨Z1326,(R u121 (R u91 Z3040 91) 121),Z4710,(R Z5707 u102 102)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z7237 u64 64),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u68 Z1859 68),Z3534,(R Z4873 u78 78)⟩,⟨(R u68 Z574 68),Z2560,Z3876,(R Z5233 u93 93)⟩,⟨Z1044,(R (R Z2907 u118 118) u119 119),Z4306,(R Z5557 u93 93)⟩,⟨(R u91 Z1390 91),Z3104,(R Z4762 u78 78),Z5808⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7577 u64 64),(R u1 Z176 1),(R u1 Z176 1)⟩,Z2040,Z3613,(R Z4902 u78 78)⟩,⟨Z758,(R (R Z2665 u113 113) u119 119),(R (R Z4008 u78 78) u103 103),(R Z5259 u103 103)⟩,⟨Z1153,Z2946,(R (R Z4426 u96 96) u103 103),(R (R Z5599 u96 96) u103 103)⟩,⟨Z1544,Z3228,(R Z4782 u78 78),Z5868⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z7686 u64 64) u111 111),(R u4 Z345 4),(R u4 Z345 4)⟩,Z2198,Z3743,(R Z5114 u93 93)⟩,⟨Z897,(R u53 Z2722 53),(R Z4048 u78 78),Z5312⟩,⟨(R Z1233 u96 96),(R u121 (R u106 Z2982 106) 121),(R Z4542 u103 103),(R (R Z5659 u102 102) u103 103)⟩,⟨Z1623,(R u112 Z3304 112),(R (R Z4820 u78 78) u93 93),Z6724⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7000 u30 30) u64 64),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u4 Z1822 4),Z3470,(R (R Z4847 u78 78) u102 102)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z7797,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,Z2368,Z3837,(R Z5194 u93 93)⟩,⟨(R u68 Z999 68),(R u53 Z2810 53),Z4242,(R (R Z5529 u93 93) u102 102)⟩,⟨Z1338,(R Z3074 u64 64),Z4718,(R Z5739 u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z7256 u30 30) u64 64),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1939,Z3564,(R Z4890 u78 78)⟩,⟨(R u68 Z587 68),(R (R Z2607 u113 113) u118 118),Z3881,(R Z5238 u96 96)⟩,⟨(R Z1100 u30 30),(R u57 Z2918 57),(R (R Z4376 u93 93) u102 102),(R Z5577 u93 93)⟩,⟨Z1394,Z3158,(R Z4766 u78 78),Z5812⟩⟩,⟨⟨⟨Z250,Z7637,Z250,Z250⟩,(R (R Z2079 u102 102) u103 103),Z3620,Z5064⟩,⟨(R (R Z782 u15 15) u48 48),Z2671,(R Z4032 u78 78),(R Z5266 u103 103)⟩,⟨(R Z1180 u119 119),(R u57 Z2951 57),(R Z4466 u96 96),(R (R Z5607 u96 96) u103 103)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z3234 u64 64),(R (R Z4787 u78 78) u102 102),Z5872⟩⟩,⟨⟨⟨(R u4 Z352 4),(R Z7711 u64 64),(R u4 Z352 4),(R u4 Z352 4)⟩,Z2212,Z3780,(R Z5137 u102 102)⟩,⟨Z917,(R u53 Z2729 53),(R Z4146 u103 103),(R Z5351 u96 96)⟩,⟨(R u57 Z1253 57),(R u57 Z3002 57),(R Z4550 u103 103),(R Z5677 u102 102)⟩,⟨(R (R Z1632 u30 30) u64 64),Z3339,(R (R Z4824 u78 78) u93 93),(R Z6783 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6828 u64 64),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1761 u97 97) u102 102),Z3357,(R (R Z4832 u78 78) u96 96)⟩,⟨⟨(R u68 Z371 68),(R Z7749 u30 30),(R u68 Z371 68),(R u68 Z371 68)⟩,(R Z2239 u105 105),Z3801,(R Z5147 u103 103)⟩,⟨(R u91 Z958 91),(R u53 Z2756 53),Z4186,(R (R (R Z5510 u93 93) u96 96) u103 103)⟩,⟨Z1288,(R u121 Z3027 121),Z4614,(R Z5699 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7072 u30 30),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u4 Z1836 4),Z3495,(R (R Z4855 u78 78) u103 103)⟩,⟨⟨(R u4 Z554 4),(R (R Z7829 u64 64) u110 110),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u112 Z2499 112),Z3861,Z5206⟩,⟨(R u68 Z1016 68),(R u53 Z2821 53),(R Z4262 u96 96),(R (R Z5538 u93 93) u103 103)⟩,⟨(R u91 Z1374 91),Z3097,Z4732,(R Z5747 u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7452 u30 30) u64 64),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1986,Z3585,(R Z4895 u78 78)⟩,⟨Z670,Z2613,Z3907,(R Z5246 u96 96)⟩,⟨Z1129,(R u57 Z2927 57),(R Z4408 u93 93),(R Z5582 u93 93)⟩,⟨(R Z1419 u27 27),(R Z3183 u30 30),(R (R Z4772 u78 78) u102 102),Z5858⟩⟩,⟨⟨⟨(R Z303 u15 15),Z7661,(R Z303 u15 15),(R Z303 u15 15)⟩,(R (R u106 (R Z2185 u105 105) 106) u110 110),Z3675,Z5071⟩,⟨(R (R Z859 u85 85) u113 113),Z2697,(R Z4041 u78 78),Z5284⟩,⟨Z1191,(R u121 (R u106 Z2975 106) 121),(R Z4502 u102 102),(R Z5624 u96 96)⟩,⟨Z1568,(R (R Z3260 u111 111) u125 125),(R Z4796 u78 78),Z6425⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z6863,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1773,Z3386,(R (R Z4836 u78 78) u96 96)⟩,⟨⟨Z440,(R (R Z7758 u30 30) u64 64),Z440,Z440⟩,Z2252,Z3826,Z5180⟩,⟨(R u4 Z976 4),(R u53 Z2760 53),(R Z4202 u96 96),(R (R Z5518 u93 93) u96 96)⟩,⟨(R Z1313 u30 30),(R u121 Z3037 121),Z4686,(R Z5703 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7133 u30 30) u110 110),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u68 Z1853 68),Z3527,(R Z4870 u78 78)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z7850 u64 64) u110 110) u111 111),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u112 (R (R Z2504 u110 110) u111 111) 112),Z3873,(R Z5226 u93 93)⟩,⟨(R u53 Z1033 53),(R Z2881 u64 64),Z4290,(R Z5554 u93 93)⟩,⟨(R u91 Z1387 91),Z3101,(R (R Z4756 u78 78) u102 102),(R Z5751 u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7521 u64 64),(R u68 Z172 68),(R u68 Z172 68)⟩,(R Z2001 u37 37),Z3593,(R Z4899 u78 78)⟩,⟨(R u79 (R u77 Z743 77) 79),Z2639,(R Z3988 u78 78),(R Z5254 u102 102)⟩,⟨Z1137,(R u121 Z2934 121),(R Z4418 u93 93),(R Z5586 u93 93)⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z3207 u110 110) u125 125),(R Z4779 u78 78),Z5864⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z7677 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,Z2191,Z3719,(R Z5110 u93 93)⟩,⟨Z885,Z2717,(R Z4045 u78 78),Z5307⟩,⟨Z1212,(R u121 Z2979 121),(R Z4530 u103 103),(R Z5649 u96 96)⟩,⟨Z1611,(R u112 Z3298 112),(R (R (R Z4814 u78 78) u93 93) u102 102),Z6577⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6953,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R Z1814 u97 97) u103 103),Z3424,(R (R Z4843 u78 78) u102 102)⟩,⟨⟨Z493,(R (R (R Z7767 u30 30) u64 64) u111 111),Z493,Z493⟩,(R u112 Z2274 112),Z3830,Z5188⟩,⟨(R u4 Z987 4),(R u53 Z2807 53),Z4230,(R (R Z5523 u93 93) u102 102)⟩,⟨Z1328,(R u121 (R u91 Z3041 91) 121),Z4712,(R Z5721 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7250 u30 30),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u68 Z1860 68),Z3540,(R Z4874 u78 78)⟩,⟨(R u68 Z581 68),Z2576,Z3877,(R Z5234 u93 93)⟩,⟨Z1076,(R u57 Z2914 57),Z4310,(R Z5558 u93 93)⟩,⟨(R u91 Z1391 91),(R u57 (R u53 Z3110 53) 57),(R Z4763 u78 78),Z5809⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z7596 u30 30) u64 64),(R u1 Z187 1),(R u1 Z187 1)⟩,(R Z2052 u48 48),Z3614,(R Z4903 u78 78)⟩,⟨(R Z779 u15 15),Z2666,(R Z4016 u78 78),(R Z5263 u103 103)⟩,⟨Z1161,(R u57 Z2947 57),(R Z4434 u96 96),(R (R Z5603 u96 96) u103 103)⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),Z3230,(R Z4783 u78 78),Z5869⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z7687 u64 64),(R u4 Z346 4),(R u4 Z346 4)⟩,Z2200,Z3749,(R Z5121 u96 96)⟩,⟨Z899,(R u53 Z2723 53),Z4122,(R Z5335 u93 93)⟩,⟨(R Z1234 u96 96),Z2999,(R Z4546 u103 103),(R (R Z5660 u102 102) u103 103)⟩,⟨(R (R Z1628 u30 30) u64 64),(R u112 Z3307 112),(R (R Z4821 u78 78) u93 93),Z6725⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z7009,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u4 Z1825 4),Z3471,(R (R Z4848 u78 78) u102 102)⟩,⟨⟨(R u91 Z529 91),(R Z7800 u111 111),(R u91 Z529 91),(R u91 Z529 91)⟩,(R (R (R Z2371 u42 42) u45 45) u48 48),Z3854,(R Z5197 u103 103)⟩,⟨(R u68 Z1004 68),(R u53 Z2817 53),Z4246,(R (R Z5530 u93 93) u102 102)⟩,⟨Z1339,(R Z3075 u64 64),Z4720,(R Z5743 u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z7289 u64 64) u110 110),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1942,Z3566,(R Z4891 u78 78)⟩,⟨(R u68 Z592 68),(R (R Z2608 u113 113) u118 118),Z3882,(R Z5242 u96 96)⟩,⟨(R Z1101 u30 30),(R u57 Z2920 57),(R Z4398 u93 93),(R Z5578 u93 93)⟩,⟨Z1407,(R Z3179 u64 64),(R Z4767 u78 78),Z5813⟩⟩,⟨⟨⟨(R (R Z275 u69 69) u78 78),(R Z7642 u64 64),(R (R Z275 u69 69) u78 78),(R (R Z275 u69 69) u78 78)⟩,(R u106 Z2177 106),Z3635,Z5067⟩,⟨(R u112 (R u79 Z793 79) 112),Z2677,(R Z4033 u78 78),(R Z5267 u103 103)⟩,⟨(R (R Z1181 u85 85) u119 119),(R u57 Z2953 57),(R (R Z4470 u102 102) u103 103),(R Z5620 u96 96)⟩,⟨Z1553,(R Z3235 u64 64),(R (R Z4788 u78 78) u103 103),Z6077⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R Z7729 u64 64) u110 110),(R u4 Z353 4),(R u4 Z353 4)⟩,Z2225,Z3784,(R Z5142 u103 103)⟩,⟨(R Z938 u27 27),(R u53 Z2732 53),Z4154,(R Z5362 u102 102)⟩,⟨(R u57 Z1254 57),(R u57 Z3010 57),(R Z4551 u103 103),(R Z5678 u102 102)⟩,⟨Z1712,Z3341,(R (R Z4825 u78 78) u93 93),(R Z6796 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6838 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1765,Z3373,(R (R Z4833 u78 78) u96 96)⟩,⟨⟨(R u68 Z373 68),(R (R Z7750 u30 30) u110 110),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z2241 u105 105) u111 111),Z3803,Z5159⟩,⟨(R u91 Z961 91),(R u53 Z2757 53),Z4190,(R (R Z5512 u93 93) u96 96)⟩,⟨Z1302,(R u121 Z3028 121),Z4617,(R Z5700 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7108 u30 30),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u4 Z1837 4),Z3498,(R (R Z4856 u78 78) u103 103)⟩,⟨⟨(R u4 Z555 4),(R (R Z7831 u64 64) u111 111),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u112 (R (R Z2501 u110 110) u111 111) 112),Z3862,(R (R Z5222 u93 93) u96 96)⟩,⟨(R u53 Z1027 53),(R u53 Z2822 53),(R Z4266 u102 102),(R (R Z5539 u93 93) u103 103)⟩,⟨(R u91 Z1375 91),Z3098,(R Z4751 u78 78),(R Z5748 u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z7460 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1995,Z3586,(R Z4896 u78 78)⟩,⟨(R u79 (R u77 Z732 77) 79),Z2623,(R Z3980 u78 78),(R (R Z5247 u102 102) u103 103)⟩,⟨Z1130,(R u57 Z2928 57),(R Z4410 u93 93),(R Z5583 u93 93)⟩,⟨(R u91 Z1424 91),Z3197,(R (R Z4773 u78 78) u103 103),Z5859⟩⟩,⟨⟨⟨(R (R Z330 u69 69) u103 103),(R Z7666 u64 64),(R (R Z330 u69 69) u103 103),(R (R Z330 u69 69) u103 103)⟩,(R u106 (R Z2186 u105 105) 106),Z3684,Z5072⟩,⟨Z864,Z2699,(R Z4042 u78 78),Z5304⟩,⟨Z1197,(R u121 Z2976 121),(R Z4506 u102 102),(R Z5645 u96 96)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R (R Z3263 u111 111) u119 119) u125 125),(R Z4797 u78 78),Z6469⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6871 u111 111),Z35,Z35⟩,Z1782,Z3412,(R (R Z4837 u78 78) u96 96)⟩,⟨⟨Z461,(R (R Z7760 u30 30) u111 111),Z461,Z461⟩,(R (R Z2264 u42 42) u48 48),Z3827,Z5181⟩,⟨(R u4 Z978 4),(R u53 Z2761 53),(R Z4206 u102 102),(R (R Z5519 u93 93) u96 96)⟩,⟨(R Z1314 u30 30),(R u121 (R u91 Z3038 91) 121),Z4690,(R Z5704 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7136 u30 30) u64 64),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u68 Z1854 68),Z3528,(R Z4871 u78 78)⟩,⟨(R u4 Z564 4),(R u57 (R u53 Z2512 53) 57),Z3874,(R Z5231 u93 93)⟩,⟨(R u53 Z1038 53),(R Z2883 u64 64),Z4298,(R Z5555 u93 93)⟩,⟨(R u91 Z1388 91),Z3102,(R (R Z4757 u78 78) u103 103),(R Z5752 u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7533,(R u68 Z173 68),(R u68 Z173 68)⟩,Z2030,Z3594,(R Z4900 u78 78)⟩,⟨(R u79 (R u77 Z745 77) 79),(R (R Z2660 u113 113) u119 119),(R (R Z3996 u78 78) u93 93),(R Z5255 u102 102)⟩,⟨Z1143,(R u121 Z2938 121),(R Z4420 u93 93),(R (R Z5589 u96 96) u102 102)⟩,⟨(R (R Z1471 u13 13) u30 30),(R (R (R Z3209 u110 110) u118 118) u125 125),(R Z4780 u78 78),Z5865⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z7681 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,Z2194,Z3725,(R Z5111 u93 93)⟩,⟨Z888,Z2718,(R Z4046 u78 78),Z5309⟩,⟨(R Z1230 u96 96),(R u121 (R u106 Z2980 106) 121),(R Z4538 u103 103),(R Z5651 u96 96)⟩,⟨Z1612,Z3301,(R (R (R Z4815 u78 78) u93 93) u103 103),(R Z6661 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6965,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R Z1816 u103 103),Z3427,(R (R Z4844 u78 78) u102 102)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z7779 u111 111),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,(R u112 (R u106 Z2279 106) 112),Z3832,Z5189⟩,⟨(R u4 Z989 4),(R u53 Z2808 53),Z4234,(R (R Z5527 u93 93) u102 102)⟩,⟨Z1331,Z3052,Z4714,(R Z5723 u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7252 u30 30),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u68 Z1863 68),Z3550,(R Z4875 u78 78)⟩,⟨(R u68 Z583 68),Z2582,Z3879,(R (R Z5235 u96 96) u102 102)⟩,⟨(R Z1097 u30 30),(R u57 Z2916 57),(R (R Z4370 u93 93) u96 96),(R Z5572 u93 93)⟩,⟨(R u91 Z1392 91),(R u57 (R u53 Z3116 53) 57),(R Z4764 u78 78),Z5810⟩⟩,⟨⟨⟨Z244,(R Z7615 u111 111),Z244,Z244⟩,(R u112 Z2073 112),Z3615,(R Z5059 u93 93)⟩,⟨(R (R Z780 u15 15) u48 48),Z2667,(R Z4028 u78 78),(R Z5264 u103 103)⟩,⟨(R (R Z1177 u85 85) u119 119),(R u57 Z2948 57),(R Z4446 u96 96),(R (R Z5605 u96 96) u103 103)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R Z3232 u64 64),(R (R Z4785 u78 78) u93 93),Z5870⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z7696 u30 30) u64 64),(R u4 Z347 4),(R u4 Z347 4)⟩,Z2207,Z3756,(R Z5126 u96 96)⟩,⟨Z908,(R u53 Z2725 53),(R Z4134 u93 93),(R Z5336 u93 93)⟩,⟨Z1235,(R u57 Z3000 57),(R Z4548 u103 103),(R (R Z5662 u102 102) u103 103)⟩,⟨(R (R Z1629 u30 30) u64 64),(R Z3312 u96 96),(R (R Z4822 u78 78) u93 93),(R Z6728 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z7010,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u4 Z1827 4),Z3472,(R (R Z4850 u78 78) u103 103)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z7805 u111 111),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,Z2418,Z3858,Z5199⟩,⟨(R u68 Z1006 68),(R u53 Z2818 53),Z4248,(R (R Z5531 u93 93) u102 102)⟩,⟨(R u91 Z1368 91),Z3085,Z4722,(R Z5744 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z7433 u64 64),(R u68 Z164 68),(R u68 Z164 68)⟩,(R Z1947 u37 37),Z3581,(R Z4892 u78 78)⟩,⟨Z663,(R (R Z2609 u113 113) u118 118),Z3883,(R Z5243 u96 96)⟩,⟨(R Z1102 u30 30),(R u57 Z2921 57),(R Z4401 u93 93),(R Z5579 u93 93)⟩,⟨Z1412,(R (R Z3180 u30 30) u64 64),(R Z4768 u78 78),Z5814⟩⟩,⟨⟨⟨(R (R (R Z276 u69 69) u78 78) u102 102),(R Z7647 u30 30),(R (R (R Z276 u69 69) u78 78) u102 102),(R (R (R Z276 u69 69) u78 78) u102 102)⟩,(R u106 Z2178 106),Z3637,Z5068⟩,⟨Z811,Z2680,(R Z4035 u78 78),Z5281⟩,⟨Z1182,(R u57 Z2955 57),(R Z4478 u102 102),(R Z5621 u96 96)⟩,⟨Z1555,Z3237,(R Z4790 u78 78),Z6145⟩⟩,⟨⟨⟨(R u68 Z361 68),(R Z7732 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R Z2236 u105 105) u111 111),Z3786,(R Z5144 u103 103)⟩,⟨(R u91 Z952 91),(R u53 (R Z2736 u37 37) 53),Z4166,(R Z5371 u103 103)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u57 Z3011 57),Z4598,(R Z5679 u102 102)⟩,⟨Z1724,Z3351,(R (R (R Z4826 u78 78) u96 96) u102 102),(R Z6802 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6844 u30 30) u110 110),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1770,Z3382,(R (R Z4834 u78 78) u96 96)⟩,⟨⟨(R u68 Z379 68),(R (R Z7751 u30 30) u111 111),(R u68 Z379 68),(R u68 Z379 68)⟩,Z2242,Z3806,Z5178⟩,⟨Z966,(R u53 Z2758 53),(R Z4198 u93 93),(R (R Z5516 u93 93) u96 96)⟩,⟨(R Z1310 u30 30),(R u121 (R u91 Z3029 91) 121),Z4619,(R Z5701 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z7112,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u68 Z1848 68),Z3505,(R (R Z4857 u78 78) u103 103)⟩,⟨⟨(R u4 Z557 4),(R (R Z7837 u110 110) u111 111),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u112 (R (R Z2502 u110 110) u111 111) 112),Z3866,(R (R Z5223 u93 93) u102 102)⟩,⟨(R u53 Z1030 53),Z2859,(R Z4270 u103 103),(R (R Z5540 u93 93) u103 103)⟩,⟨(R u91 Z1377 91),Z3099,(R (R Z4754 u78 78) u93 93),(R Z5749 u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7483 u110 110) u111 111),(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1998 u37 37),Z3589,(R Z4897 u78 78)⟩,⟨(R u79 (R u77 Z733 77) 79),Z2634,(R Z3984 u78 78),(R Z5249 u102 102)⟩,⟨Z1132,(R u57 Z2929 57),(R Z4414 u93 93),(R Z5584 u93 93)⟩,⟨(R Z1446 u96 96),(R (R (R Z3205 u110 110) u118 118) u125 125),(R Z4775 u78 78),Z5862⟩⟩,⟨⟨⟨Z334,(R Z7672 u64 64),Z334,Z334⟩,(R (R u106 (R Z2187 u105 105) 106) u110 110),Z3689,(R (R Z5103 u93 93) u102 102)⟩,⟨Z879,Z2703,(R Z4043 u78 78),Z5305⟩,⟨Z1205,(R u121 Z2977 121),(R Z4510 u102 102),(R Z5646 u96 96)⟩,⟨(R u91 Z1597 91),(R u112 Z3293 112),(R Z4798 u78 78),(R Z6481 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6872,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1787,Z3413,(R (R (R Z4838 u78 78) u102 102) u103 103)⟩,⟨⟨(R Z462 u42 42),(R (R Z7762 u30 30) u64 64),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u112 (R u106 Z2269 106) 112),Z3828,Z5182⟩,⟨(R u4 Z984 4),(R u53 Z2762 53),(R Z4210 u103 103),(R (R Z5520 u93 93) u96 96)⟩,⟨Z1317,(R u121 Z3039 121),Z4692,(R Z5706 u102 102)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z7228 u30 30),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u68 Z1857 68),Z3531,(R Z4872 u78 78)⟩,⟨(R u4 Z566 4),(R u57 (R u53 Z2518 53) 57),Z3875,(R Z5232 u93 93)⟩,⟨(R u53 Z1041 53),Z2903,Z4302,(R Z5556 u93 93)⟩,⟨(R u91 Z1389 91),Z3103,(R Z4759 u78 78),Z5807⟩⟩,⟨⟨⟨(R u68 Z174 68),Z7546,(R u68 Z174 68),(R u68 Z174 68)⟩,Z2033,Z3596,(R Z4901 u78 78)⟩,⟨(R (R u79 Z756 79) u111 111),(R (R Z2661 u113 113) u119 119),(R (R Z4000 u78 78) u96 96),(R Z5257 u102 102)⟩,⟨Z1146,(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125),(R (R Z4422 u96 96) u102 102),(R (R Z5597 u96 96) u102 102)⟩,⟨(R (R Z1472 u13 13) u30 30),Z3211,(R Z4781 u78 78),Z5866⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z7684 u64 64) u110 110),(R u4 Z341 4),(R u4 Z341 4)⟩,Z2196,Z3729,(R Z5113 u93 93)⟩,⟨Z895,(R u53 Z2721 53),(R Z4047 u78 78),Z5311⟩,⟨(R Z1232 u96 96),(R u121 Z2981 121),(R Z4540 u103 103),(R Z5652 u96 96)⟩,⟨Z1614,(R u112 Z3302 112),(R (R Z4817 u78 78) u93 93),(R Z6669 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6981 u64 64),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R Z1817 u97 97) u103 103),Z3469,(R (R Z4846 u78 78) u102 102)⟩,⟨⟨(R Z515 u15 15),(R (R Z7795 u64 64) u111 111),(R Z515 u15 15),(R Z515 u15 15)⟩,(R u112 (R u106 Z2280 106) 112),Z3833,Z5192⟩,⟨(R u4 Z990 4),(R u53 Z2809 53),Z4238,(R (R Z5528 u93 93) u102 102)⟩,⟨Z1336,(R Z3073 u64 64),Z4716,(R Z5724 u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7254 u30 30) u111 111),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1937,Z3563,(R Z4889 u78 78)⟩,⟨(R u68 Z586 68),Z2585,Z3880,(R (R Z5236 u96 96) u103 103)⟩,⟨(R Z1098 u30 30),(R u57 Z2917 57),(R (R Z4374 u93 93) u102 102),(R Z5575 u93 93)⟩,⟨(R u91 Z1393 91),(R u57 (R u53 Z3123 53) 57),(R Z4765 u78 78),Z5811⟩⟩,⟨⟨⟨Z248,(R Z7620 u111 111),Z248,Z248⟩,(R u112 Z2076 112),Z3619,(R Z5062 u103 103)⟩,⟨(R (R Z781 u15 15) u48 48),Z2668,(R Z4031 u78 78),(R Z5265 u103 103)⟩,⟨(R (R Z1178 u85 85) u119 119),(R u57 Z2950 57),(R Z4462 u96 96),(R (R Z5606 u96 96) u103 103)⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),(R Z3233 u64 64),(R (R Z4786 u78 78) u96 96),Z5871⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z7704 u64 64),(R u4 Z351 4),(R u4 Z351 4)⟩,Z2210,Z3778,(R Z5132 u102 102)⟩,⟨Z913,(R u53 Z2726 53),(R Z4142 u102 102),(R Z5339 u93 93)⟩,⟨(R u57 Z1242 57),(R u57 Z3001 57),(R Z4549 u103 103),(R Z5676 u102 102)⟩,⟨(R (R Z1630 u30 30) u64 64),Z3331,(R (R Z4823 u78 78) u93 93),(R Z6738 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7013 u111 111),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u4 Z1831 4),Z3488,(R (R Z4853 u78 78) u103 103)⟩,⟨⟨(R u4 Z548 4),Z7806,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u112 Z2497 112),Z3859,Z5203⟩,⟨(R u68 Z1008 68),(R u53 Z2819 53),Z4250,(R (R Z5533 u93 93) u103 103)⟩,⟨(R u91 Z1372 91),Z3091,Z4726,(R Z5745 u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z7443 u64 64),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1982,Z3582,(R Z4893 u78 78)⟩,⟨Z665,(R Z2610 u113 113),Z3884,(R Z5244 u96 96)⟩,⟨Z1113,(R u57 Z2922 57),(R Z4403 u93 93),(R Z5580 u93 93)⟩,⟨(R Z1415 u27 27),(R (R Z3181 u30 30) u64 64),(R (R Z4770 u78 78) u93 93),Z5815⟩⟩,⟨⟨⟨(R (R (R Z279 u69 69) u78 78) u102 102),(R (R Z7651 u30 30) u64 64),(R (R (R Z279 u69 69) u78 78) u102 102),(R (R (R Z279 u69 69) u78 78) u102 102)⟩,(R (R u106 (R Z2183 u105 105) 106) u110 110),Z3642,Z5069⟩,⟨(R u1 Z814 1),Z2693,(R Z4036 u78 78),Z5282⟩,⟨Z1184,(R u121 Z2973 121),(R Z4490 u102 102),(R Z5622 u96 96)⟩,⟨Z1557,(R (R (R Z3258 u111 111) u119 119) u125 125),(R Z4794 u78 78),Z6377⟩⟩,⟨⟨⟨(R u68 Z366 68),(R (R Z7740 u30 30) u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,(R (R Z2237 u105 105) u111 111),Z3787,(R Z5145 u103 103)⟩,⟨(R u91 Z954 91),(R u53 Z2754 53),Z4168,(R Z5372 u103 103)⟩,⟨(R u121 Z1270 121),(R u57 Z3013 57),Z4606,(R Z5697 u102 102)⟩,⟨(R Z1734 u42 42),Z3353,(R (R (R Z4827 u78 78) u96 96) u103 103),Z6823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13883 ok13883)
