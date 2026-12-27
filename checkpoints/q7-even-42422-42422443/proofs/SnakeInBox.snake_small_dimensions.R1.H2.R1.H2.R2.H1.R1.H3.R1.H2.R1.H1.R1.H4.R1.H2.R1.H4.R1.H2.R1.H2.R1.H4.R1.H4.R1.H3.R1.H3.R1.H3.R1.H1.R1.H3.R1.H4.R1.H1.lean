import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s33962 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114718399) (lf 8559982887014198624278) (lf 155653)) (node (lf 10625756950164750401552) (lf 13825515598) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 68723570745373) (lf 1144014369366868022) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555767885) (lf 1022425976996937748) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 1138699) (lf 3195173) (lf 8117423164328507850784) (lf 1138699)) (node (lf 15637749925) (lf 1135006070465789980) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 138552827412566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859779) (lf 1022424878693253158) (lf 1859779) (lf 1859779))) (node (node (lf 1812127763) (lf 3408207) (lf 1812127763) (lf 1812127763)) (node (lf 7010555477762724118670) (lf 9371729710346070769708) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1958095) (lf 9372062995410194464846) (lf 1958095) (lf 1958095)) (node (lf 1663147) (lf 7231790286609372577804) (lf 1663147) (lf 1663147))) (node (node (lf 50031738724379) (lf 3473789) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 100067638165556) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384979) (lf 1144037459111051360) (lf 14564384979) (lf 14564384979)) (node (lf 8121131061) (lf 8559964868217642598414) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1335431) (lf 3260675) (lf 8117396137233185439766) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 16644087928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1432179320012849198) (lf 9371873833230728282170) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 139103322218709) (lf 1022424877619511318) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 24740957921293) (lf 3522863) (lf 6936768496512700645414) (lf 24740957921293)) (node (lf 12550758563) (lf 16643981340) (lf 12550758563) (lf 12550758563)) (node (lf 1646789) (lf 15301738596) (lf 1646789) (lf 1646789)) (node (lf 108203214782563297027211302) (lf 846777891659677752) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 83417800140907063963435012) (lf 3227993) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318457409704) (lf 138550008840236) (lf 97318457409704) (lf 97318457409704)) (node (lf 5839167571) (lf 9298167936022699835476) (lf 5839167571) (lf 5839167571)) (node (lf 16980484301) (lf 7010456379322219577356) (lf 16980484301) (lf 16980484301))) (node (node (lf 51129505521691) (lf 1089564) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653868811560468630) (lf 7896134304032744914996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 124807724097604) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 6493947549655459119124) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1613957) (lf 3260685) (lf 6936768489915630878746) (lf 1613957)) (node (lf 56628003266595) (lf 1117009264746889300) (lf 56628003266595) (lf 56628003266595)) (node (lf 13356277955) (lf 119860458373196) (lf 13356277955) (lf 13356277955)) (node (lf 2089185) (lf 1022425977399590938) (lf 2089185) (lf 2089185))) (node (node (lf 9961448974183116652550) (lf 3227961) (lf 8560280145480326545468) (lf 9961448974183116652550)) (node (lf 103915728511147) (lf 1026937269984591900) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 8265096220299510841420) (lf 13893198019) (lf 13893198019)) (node (lf 108807751488355205353373736) (lf 1130524465366270012) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 84023517546404981246148614) (lf 3408231) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 100067235512366) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 9298140915524447191126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911023) (lf 6936768482219049484300) (lf 16040911023) (lf 16040911023))) (node (node (lf 51131384569869) (lf 136348368306204) (lf 51131384569869) (lf 51131384569869)) (node (lf 833265998702641304) (lf 9371972909123995729972) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 136903762026697) (lf 972854493581082636) (lf 136903762026697) (lf 136903762026697)) (node (lf 8120901689) (lf 8560009907512451268628) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 79791760605869320014184452) (lf 3277079) (lf 6936768493214165762080) (lf 79791760605869320014184452)) (node (lf 2751782949) (lf 139647037456496) (lf 2751782949) (lf 2751782949)) (node (lf 125908377215173) (lf 139651802185806) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510288929) (lf 1130524463487221792) (lf 6510288929) (lf 6510288929))) (node (node (lf 3288604689) (lf 3195205) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 123152819290140) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 9371954907919625748556) (lf 14832738501) (lf 14832738501)) (node (lf 909387) (lf 1044959922616074328) (lf 909387) (lf 909387))) (node (node (lf 5972893717) (lf 3359091) (lf 5972893717) (lf 5972893717)) (node (lf 103915996995733) (lf 9371864819434403758126) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510599237829) (lf 9298167939321234718810) (lf 121510599237829) (lf 121510599237829)) (node (lf 811059) (lf 8117450174931155845132) (lf 811059) (lf 811059))) (node (node (lf 12819062927) (lf 1008901982968873006) (lf 12819062927) (lf 12819062927)) (node (lf 103916399583387) (lf 12214730806) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853203) (lf 1022438071222370318) (lf 14832853203) (lf 14832853203)) (node (lf 2072827) (lf 7969822183543728963604) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 155659) (lf 8523849825) (lf 7231844335302459260950) (lf 155659)) (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 117660227125306) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555702301) (lf 1130524462681915412) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 5033271307) (lf 3162407) (lf 8560181050895361425440) (lf 5033271307)) (node (lf 1400875) (lf 1135007169977434140) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 1044959919260631078) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715618958) (lf 9150422824656682041388) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101190349) (lf 9150548947436481200212) (lf 15101190349) (lf 15101190349)) (node (lf 8389533805) (lf 5903633720499123699724) (lf 8389533805) (lf 8389533805))) (node (node (lf 10404369013426366930962) (lf 3383707) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 105015777091763) (lf 112162266251316) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441649815) (lf 9371981942711529554020) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 8560009904213916385294) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1335443) (lf 3514795) (lf 6493974574551758274586) (lf 1335443)) (node (lf 125905692565667) (lf 17046741118) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551866551) (lf 9150548933142830039098) (lf 140200551866551) (lf 140200551866551)) (node (lf 1135030266232520916) (lf 1130524462816133142) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 81000833945388945089052676) (lf 3260721) (lf 7010609521500759752752) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 963882476215304220) (lf 26941055131661) (lf 26941055131661)) (node (lf 1908937) (lf 15435956326) (lf 1908937) (lf 1908937)) (node (lf 9076843046387410583718) (lf 1022425979412856888) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980840616371656237060) (lf 3391835) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466419) (lf 9371873825534146887724) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 9150611997831264501844) (lf 6107619411) (lf 6107619411)) (node (lf 7584211047) (lf 8559982881516640485388) (lf 7584211047) (lf 7584211047))) (node (node (lf 33537051025421) (lf 112159246352412) (lf 33537051025421) (lf 33537051025421)) (node (lf 66524279136309) (lf 8412670159695316156468) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584173128) (lf 1022401787203895308) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16712130775) (lf 7231817312605183361044) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 319495) (lf 3244303) (lf 7010591495007622332442) (lf 319495)) (node (lf 88859811120682653817520134) (lf 1008926172358901850) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161633475) (lf 13691125836) (lf 14161633475) (lf 14161633475)) (node (lf 17114554575) (lf 1044959918455324698) (lf 17114554575) (lf 17114554575))) (node (node (lf 9961593105863866925062) (lf 3391803) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318390243469) (lf 1135023662652096540) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 9150539935839179931724) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899593) (lf 1022435875420307518) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12282159251) (lf 3539303) (lf 12282159251) (lf 12282159251)) (node (lf 33538930286629) (lf 112161863598126) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 9298167937122211463254) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712428351662) (lf 8117360102938608271372) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805797015) (lf 810742499852582956) (lf 10805797015) (lf 10805797015)) (node (lf 1116994424494424216) (lf 1116991671688364084) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9150593986187843240136) (lf 1130531059214909452) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 136905775456441) (lf 8117306064141126238228) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1646727) (lf 3195163) (lf 8117360113933724549152) (lf 1646727)) (node (lf 3288670245) (lf 11677319196) (lf 3288670245) (lf 3288670245)) (node (lf 8412670170696942895236) (lf 125358553464916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843417) (lf 1022418281489170468) (lf 1843417) (lf 1843417))) (node (node (lf 1187983) (lf 3162439) (lf 1187983) (lf 1187983)) (node (lf 34637904994319) (lf 125351842578460) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480269) (lf 8043744299713359953998) (lf 15906480269) (lf 15906480269)) (node (lf 614443) (lf 6493893502061884063756) (lf 614443) (lf 614443))) (node (node (lf 10268893333) (lf 3506547) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 9371900848231422787630) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573217476) (lf 9298185953719744233562) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023635) (lf 5903624714399380570126) (lf 2023635) (lf 2023635))) (node (node (lf 1237135) (lf 918833288956182580) (lf 1237135) (lf 1237135)) (node (lf 9224218816401005428890) (lf 8265069186607118663734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 1022405086275698708) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 8117414150532183326740) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548883) (lf 8389599345) (lf 8560009908611962896406) (lf 548883)) (node (lf 8338730055520019054755) (lf 15301910628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150198956) (lf 126456320278586) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725718556701) (lf 1022405086409916438) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 11476770955) (lf 3309863) (lf 6789194542823244169252) (lf 11476770955)) (node (lf 3959808043) (lf 13825064988) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 139652607492186) (lf 5973286981) (lf 5973286981)) (node (lf 1062977070778040516) (lf 1022420481317765168) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 12013723795) (lf 3539285) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 116559775957036) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101173905) (lf 8412697198885266473044) (lf 15101173905) (lf 15101173905)) (node (lf 7315693645) (lf 7969669056758351577100) (lf 7315693645) (lf 7315693645))) (node (node (lf 12550627467) (lf 3506559) (lf 12550627467) (lf 12550627467)) (node (lf 135802505339063) (lf 119858847760436) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430036119) (lf 9372063007504822370404) (lf 14430036119) (lf 14430036119)) (node (lf 8523817079) (lf 6124994653782087483412) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1089541) (lf 3211529) (lf 7305631313796454940698) (lf 1089541)) (node (lf 125906229469349) (lf 1026932874152804428) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 9371927876426256826426) (lf 12819292335) (lf 12819292335)) (node (lf 15101288655) (lf 1130491477735243802) (lf 15101288655) (lf 15101288655))) (node (node (lf 112711552835723) (lf 3473717) (lf 8560145030894435418160) (lf 112711552835723)) (node (lf 33538393350157) (lf 1035940071326973980) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 16643981424) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 1022438074040942648) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 810731505810817156) (lf 3539291) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959873587) (lf 981879284283686956) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 9150621005030519259220) (lf 14698586323) (lf 14698586323)) (node (lf 8523735143) (lf 6936696424625011425292) (lf 8523735143) (lf 8523735143))) (node (node (lf 33537319477269) (lf 123154228576284) (lf 33537319477269) (lf 33537319477269)) (node (lf 11511308765289750265880) (lf 9371909858729212428340) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 1022413881831981068) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 8559982885914686996500) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1368199) (lf 3195157) (lf 7969849208440028119066) (lf 1368199)) (node (lf 127005875298467) (lf 1035951068658057312) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042086981) (lf 116562057658446) (lf 55531042086981) (lf 55531042086981)) (node (lf 1761487) (lf 1022418281220735008) (lf 1761487) (lf 1761487))) (node (node (lf 13892968591) (lf 3522875) (lf 13892968591) (lf 13892968591)) (node (lf 130304812884133) (lf 1035945568885194780) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124496039062568972) (lf 8265123241897275113548) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1049465172316979368) (lf 1022425980218163268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026202252887867526) (lf 3457387) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568025198314593337380) (lf 119858445107246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 9150621006130030886998) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510992432) (lf 7010609501709550452748) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805764239) (lf 954857687928700972) (lf 10805764239) (lf 10805764239)) (node (lf 94905178124558541550665754) (lf 8264979114614571089974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187708924056) (lf 1022407284896333838) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905708339384) (lf 6936768486617095995412) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1646725) (lf 3490077) (lf 8117396142730743578656) (lf 1646725)) (node (lf 7046832169) (lf 12080021532) (lf 7046832169) (lf 7046832169)) (node (lf 56629748359235) (lf 138552693194836) (lf 56629748359235) (lf 56629748359235)) (node (lf 15101304993) (lf 1022425978070679588) (lf 15101304993) (lf 15101304993))) (node (node (lf 11879587985) (lf 3342663) (lf 11879587985) (lf 11879587985)) (node (lf 91277957943850287122169870) (lf 1117019159478976540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 43435743043599) (lf 9150566958536455831630) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941707) (lf 5682263784414951669772) (lf 1941707) (lf 1941707))) (node (node (lf 10805780629) (lf 3449251) (lf 10805780629) (lf 10805780629)) (node (lf 828761849185206420) (lf 981880383795314734) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 990910679573102740) (lf 1026943867859796064) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056371) (lf 7969660050658608447502) (lf 2056371) (lf 2056371))) (node (node (lf 1318945) (lf 1026919680013271092) (lf 1318945) (lf 1318945)) (node (lf 33539064504349) (lf 9150548930943806783542) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057755) (lf 1022413882368851988) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 8560172037099036901396) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1204357) (lf 1729451534465302624) (lf 6936768487716607623190) (lf 1204357)) (node (lf 55528894275619) (lf 917509) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576148527) (lf 139650460008506) (lf 34638576148527) (lf 34638576148527)) (node (lf 121510733455565) (lf 1022413882503069718) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 13624369291) (lf 3506477) (lf 8117396144929766834212) (lf 13624369291)) (node (lf 11611234443) (lf 15033171996) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 136354475212896) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1022435874480783408) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3473751) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795094032) (lf 125355869110316) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123159128408208) (lf 9371927890719907987540) (lf 123159128408208) (lf 123159128408208)) (node (lf 7315497005) (lf 6125012663782550487052) (lf 7315497005) (lf 7315497005))) (node (node (lf 981886983751221386) (lf 94566925828124) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076653869361651925158) (lf 136351522422836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 9372063008604333998182) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 8117243013746342936596) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 565253) (lf 3326217) (lf 7969732114849716273178) (lf 565253)) (node (lf 8412526037914533249156) (lf 1117004866834595916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019321196298414) (lf 9372062984415078187066) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17114603735) (lf 1022418280818081818) (lf 17114603735) (lf 17114603735))) (node (node (lf 918828891447050372) (lf 3473719) (lf 7231979464182001549372) (lf 918828891447050372)) (node (lf 90673421238059478307651620) (lf 1008919572671741980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 139654620758136) (lf 13893214411) (lf 13893214411)) (node (lf 66527500754985) (lf 1022424880169648188) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 954862087250813060) (lf 3375461) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170899) (lf 1144008871808729132) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 9298276022413756923988) (lf 14430134467) (lf 14430134467)) (node (lf 8523735087) (lf 8560009903114404757516) (lf 8523735087) (lf 8523735087))) (node (node (lf 51131384602653) (lf 125353386082332) (lf 51131384602653) (lf 51131384602653)) (node (lf 136901614297257) (lf 1008905280094470196) (lf 136901614297257) (lf 136901614297257)) (node (lf 136904298930391) (lf 1022424876948422668) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147497) (lf 6936696429023057936404) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 335889) (lf 3326229) (lf 6494001599448057430048) (lf 335889)) (node (lf 8486322021408760414342) (lf 1117018059967332357) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943860034904068) (lf 125358150811726) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1843297) (lf 1022424878290599968) (lf 1843297) (lf 1843297))) (node (node (lf 2214731791) (lf 3350935) (lf 2214731791) (lf 2214731791)) (node (lf 8707655931444491223180) (lf 119854284357660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832738507) (lf 8412724216084984234060) (lf 14832738507) (lf 14832738507)) (node (lf 893027) (lf 1022435875957178438) (lf 893027) (lf 893027))) (node (node (lf 3825410071) (lf 3375473) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447603) (lf 136351119769646) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311307530437) (lf 9372062999808240975958) (lf 119311307530437) (lf 119311307530437)) (node (lf 974947) (lf 8560136003903971360780) (lf 974947) (lf 974947))) (node (node (lf 1319055) (lf 1116987274514333740) (lf 1319055) (lf 1319055)) (node (lf 105016045559987) (lf 117659958689846) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696388745191374874) (lf 1022420479036063758) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1024123) (lf 7969786154746709934100) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384601) (lf 3244321) (lf 7969840204539308245024) (lf 1384601)) (node (lf 12416524455) (lf 1026919677798285340) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 125358687682646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875))) (node (node (lf 1543675923) (lf 3457357) (lf 1543675923) (lf 1543675923)) (node (lf 97318524477583) (lf 139646433361948) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695947) (lf 9371954909019137376334) (lf 1695947) (lf 1695947)) (node (lf 1958091) (lf 6493920523659648335884) (lf 1958091) (lf 1958091))) (node (node (lf 14563942553) (lf 3375485) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930791) (lf 9371954891426951331886) (lf 34638441930791) (lf 34638441930791)) (node (lf 47834326425623) (lf 9298194964217533874272) (lf 47834326425623) (lf 47834326425623)) (node (lf 1126035161941164210) (lf 6051207674188580175886) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10625756950164750401552) (lf 12483338298) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 68723570860061) (lf 9371954895824997842998) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294557) (lf 846758100450377748) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548160517701820) (lf 6493947550754970746902) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 286725) (lf 1148555360443678910) (lf 6125039690877872898070) (lf 286725)) (node (lf 123156108083344) (lf 14228168788) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399665325) (lf 112162668904506) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057749) (lf 972858890016981012) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1006739467) (lf 3227941) (lf 8117450185926272122912) (lf 1006739467)) (node (lf 12416589993) (lf 837769590141796380) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 139652339056726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859747) (lf 1022425978204897318) (lf 1859747) (lf 1859747))) (node (node (lf 3422740499) (lf 3440975) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 98967589650476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695887) (lf 8043744303011894837332) (lf 1695887) (lf 1695887)) (node (lf 9224444023323630321834) (lf 7969660049559096819724) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 50031738707979) (lf 3506557) (lf 50031738707979) (lf 50031738707979)) (node (lf 65424633159703) (lf 7822239241346715402292) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384967) (lf 9372081019704308629600) (lf 14564384967) (lf 14564384967)) (node (lf 8389566565) (lf 5903651735997144842254) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1204363) (lf 3326211) (lf 8117423158830949711894) (lf 1204363)) (node (lf 88255274414894044227608580) (lf 16912523388) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1432213954964701238) (lf 8265096210403906191418) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 139103322218701) (lf 1022425977131155478) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 42333143965709) (lf 3178801) (lf 8117396146029278461990) (lf 42333143965709)) (node (lf 12550758539) (lf 16912449564) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 136354743648356) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777063) (lf 1022420481854636088) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 83418980732527781374738436) (lf 3277145) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318457409680) (lf 139649520484396) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 9371954912317672259668) (lf 6107603027) (lf 6107603027)) (node (lf 16980484269) (lf 7305604284502109274124) (lf 16980484269) (lf 16980484269))) (node (node (lf 15944730714125) (lf 229383) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515577) (lf 8265069185507607035956) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 1022395190134030348) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 6789095454835348815892) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3326221) (lf 7010555466210603302938) (lf 1105927)) (node (lf 56628540203047) (lf 1026938371845161046) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 123158993305676) (lf 14161584323) (lf 14161584323)) (node (lf 14698602703) (lf 1022435873004388378) (lf 14698602703) (lf 14698602703))) (node (node (lf 9961593089371192508422) (lf 3277113) (lf 8117459209618201296958) (lf 9961593089371192508422)) (node (lf 103915460059301) (lf 1035944469373550620) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698537163) (lf 8412670172889455689804) (lf 14698537163) (lf 14698537163)) (node (lf 136904835916005) (lf 1044959920737026108) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10256777044238889312262) (lf 3424615) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12550824083) (lf 8264961095818015064110) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 9371927891819419615318) (lf 1744981) (lf 1744981)) (node (lf 17114718415) (lf 7010555458514021908492) (lf 17114718415) (lf 17114718415))) (node (node (lf 85837127663781805736280084) (lf 136347495137287) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1116994424628740264) (lf 1035926877858742324) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136903762026649) (lf 990868890479984652) (lf 136903762026649) (lf 136903762026649)) (node (lf 66527500640313) (lf 6493992585651732906004) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1187975) (lf 3293463) (lf 7010555469509138186272) (lf 1187975)) (node (lf 3288670247) (lf 810742494416699420) (lf 3288670247) (lf 3288670247)) (node (lf 125908377247941) (lf 117661971955796) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305049) (lf 1044959918857977888) (lf 15101305049) (lf 15101305049))) (node (node (lf 9731956877) (lf 3260741) (lf 9731956877) (lf 9731956877)) (node (lf 26941189349391) (lf 1117015860944044060) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758931085) (lf 1144026463994773580) (lf 13758931085) (lf 13758931085)) (node (lf 909355) (lf 1044959922884509788) (lf 909355) (lf 909355))) (node (node (lf 3825475609) (lf 3391859) (lf 3825475609) (lf 3825475609)) (node (lf 99517816152213) (lf 8265069182209072152622) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237781) (lf 9371954915616207143002) (lf 121510599237781) (lf 121510599237781)) (node (lf 679987) (lf 8117459182130410602508) (lf 679987) (lf 679987))) (node (node (lf 1269903) (lf 1008901983103090734) (lf 1269903) (lf 1269903)) (node (lf 9224227824150620029098) (lf 136351656640566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853147) (lf 1044959917650018318) (lf 14832853147) (lf 14832853147)) (node (lf 2089211) (lf 7010609506107596963860) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 286731) (lf 8523817073) (lf 7305631311597431685142) (lf 286731)) (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (node (lf 103916332548268) (lf 119859250413626) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725987057693) (lf 1044959918052671508) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1812062219) (lf 3211559) (lf 8117540257918819696672) (lf 1812062219)) (node (lf 3154485291) (lf 12482723868) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 14630649946) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 828759095103651888) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12013707411) (lf 3424597) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 9371783753541599313964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893214353) (lf 9298122900026426048596) (lf 13893214353) (lf 13893214353)) (node (lf 7584194637) (lf 6124994649384040972300) (lf 7584194637) (lf 7584194637))) (node (node (lf 10404369013426366930954) (lf 3408255) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 101717107957911) (lf 113261777895476) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134471) (lf 1135032458745348196) (lf 14430134471) (lf 14430134471)) (node (lf 7852564533) (lf 6789140487533087719438) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597587) (lf 3547567) (lf 6936696432321592819738) (lf 1597587)) (node (lf 125906229436579) (lf 17046683655) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 9298122885732774887482) (lf 12819325103) (lf 12819325103)) (node (lf 1135030266232520908) (lf 1044959918186889238) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 81000834017446539126980612) (lf 3309873) (lf 8117414165925346115632) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 981896874993221660) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143177) (lf 136354877866086) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 972878681226281016) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108257235091) (lf 3440987) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 8043735273822407524396) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 9298185950421209350228) (lf 6107586627) (lf 6107586627)) (node (lf 8523751535) (lf 6125039685380314759180) (lf 8523751535) (lf 8523751535))) (node (node (lf 51129237069837) (lf 116557158711324) (lf 51129237069837) (lf 51129237069837)) (node (lf 11511025036863824265240) (lf 9298113875234985246772) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 1022405085738827788) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130743) (lf 7305604288900155785236) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 581639) (lf 3260687) (lf 7969822186842263846938) (lf 581639)) (node (lf 88859811120685952419553286) (lf 1026943869269082208) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8338874188302428700867) (lf 136353133035596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1794255) (lf 1022407286104293408) (lf 1794255) (lf 1794255))) (node (node (lf 96216999387275) (lf 3440955) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915728511117) (lf 981902372551442460) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 9298113888429124780108) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 1022438074443595838) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642899) (lf 3309929) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286613) (lf 113261375242286) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 9371954913417183887446) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584211049) (lf 8560081960708442816524) (lf 7584211049) (lf 7584211049))) (node (node (lf 10805797007) (lf 11543814188) (lf 10805797007) (lf 10805797007)) (node (lf 1531963) (lf 1144013269855240244) (lf 1531963) (lf 1531963)) (node (lf 8265118743802991411352) (lf 1022398488803180558) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 136905775325369) (lf 6494001592850987663380) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1187973) (lf 3244315) (lf 8560081971703559094304) (lf 1187973)) (node (lf 3825541157) (lf 1026916379263352860) (lf 3825541157) (lf 3825541157)) (node (lf 8412670172895966150788) (lf 126458065109076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101272225) (lf 1022420480512458788) (lf 15101272225) (lf 15101272225))) (node (node (lf 10805715085) (lf 3211591) (lf 10805715085) (lf 10805715085)) (node (lf 34637770743823) (lf 1117018059967332380) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793800333) (lf 9150548944137946316878) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 6789041407241773760524) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805780631) (lf 3539315) (lf 10805780631) (lf 10805780631)) (node (lf 103915996881045) (lf 963865985285799982) (lf 103915996881045) (lf 103915996881045)) (node (lf 990910679573217428) (lf 1144034160576168026) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023603) (lf 6051198666989325418510) (lf 2023603) (lf 2023603))) (node (node (lf 1564823) (lf 954862085975212084) (lf 1564823) (lf 1564823)) (node (lf 9224227823600260169882) (lf 8265096208204882935862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 1022407285298987028) (lf 1810525) (lf 1810525)) (node (lf 8389500989) (lf 8117423157731438084116) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 548899) (lf 8389599329) (lf 6125057705276382412822) (lf 548899)) (node (lf 1351717) (lf 15301927012) (lf 1351717) (lf 1351717)) (node (lf 1135011022429913260) (lf 12483166266) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718491165) (lf 1022407285433204758) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 13624254603) (lf 3375405) (lf 7010555471708161441828) (lf 13624254603)) (node (lf 11745468587) (lf 14227767324) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 125359358771296) (lf 7047028805) (lf 7047028805)) (node (lf 1062977070778040484) (lf 1022421580829409328) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14161207443) (lf 3359063) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 117659287601196) (lf 62125695672337) (lf 62125695672337)) (node (lf 123159128408264) (lf 981901274516242516) (lf 123159128408264) (lf 123159128408264)) (node (lf 7315693613) (lf 8117243009348296425484) (lf 7315693613) (lf 7315693613))) (node (node (lf 14698111115) (lf 3539327) (lf 14698111115) (lf 14698111115)) (node (lf 101717107859607) (lf 123157382692916) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 1135033558256975974) (lf 16577650839) (lf 16577650839)) (node (lf 8121147495) (lf 6493929535256949604372) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 106501) (lf 3227913) (lf 7969714100451206758426) (lf 106501)) (node (lf 125906229502117) (lf 1026932874287022156) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833775) (lf 1008908578629353530) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603739) (lf 1022407285701640218) (lf 17114603739) (lf 17114603739))) (node (node (lf 112711552868493) (lf 3506485) (lf 7305793455477668479024) (lf 112711552868493)) (node (lf 33538124849165) (lf 112157702848540) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 16912449648) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498697) (lf 1130524465097834552) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 954846693886673028) (lf 3342685) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282405043) (lf 9371927868729675431980) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 1117009263874408532) (lf 14295916739) (lf 14295916739)) (node (lf 7449927759) (lf 7010483400919983849484) (lf 7449927759) (lf 7449927759))) (node (node (lf 51129505521685) (lf 123154362794012) (lf 51129505521685) (lf 51129505521685)) (node (lf 11511308765289616048152) (lf 981883682330198068) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297449857048) (lf 1022418279878557708) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16577781943) (lf 6125039689778361270292) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1630343) (lf 3227925) (lf 8117423161029972967450) (lf 1630343)) (node (lf 127005875364007) (lf 1135030260460388448) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 117661569302606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2089175) (lf 1022420480244023328) (lf 2089175) (lf 2089175))) (node (node (lf 7600842263877932630150) (lf 3244351) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130304812884109) (lf 1135024762163740700) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124504285601153036) (lf 981896876469731404) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9150634525732254580904) (lf 1022435875822960708) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 3506539) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 123156980039726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 9371981935014948159574) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958563) (lf 7231970430594467725324) (lf 958563) (lf 958563))) (node (node (lf 12819112087) (lf 981879285692973100) (lf 12819112087) (lf 12819112087)) (node (lf 94905178124558541550600218) (lf 112162400469046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 1022408384407977998) (lf 1794139) (lf 1794139)) (node (lf 136905708208312) (lf 7010555462912068419604) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1253521) (lf 3522845) (lf 8560118000500578123808) (lf 1253521)) (node (lf 7046897705) (lf 954862082686615580) (lf 7046897705) (lf 7046897705)) (node (lf 56630687948871) (lf 139652204838996) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101272225) (lf 1022435873675477028) (lf 15101272225) (lf 15101272225))) (node (node (lf 1319057) (lf 3375433) (lf 1319057) (lf 1319057)) (node (lf 91277957943849737030778894) (lf 1135033558256893980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1504262753983479878) (lf 9371927887421373104206) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1941675) (lf 5903624713299868942348) (lf 1941675) (lf 1941675))) (node (node (lf 12416393365) (lf 3473785) (lf 12416393365) (lf 12416393365)) (node (lf 846776247694688404) (lf 9371927869829187059758) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1761367) (lf 9298185957018279116896) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8117234003248553295886) (lf 1859795) (lf 1859795))) (node (node (lf 53328528777241) (lf 1116991672560844852) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860085) (lf 9371909859828724056118) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555816989) (lf 792714906532446228) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105000063196) (lf 8560181044298291658772) (lf 139105000063196) (lf 139105000063196))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 7231916392896497319958) (lf 1335429)) (node (lf 55528894341157) (lf 1089648) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705591) (lf 9150503897146556252218) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103053766869) (lf 792716006044074006) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 7453250302387237781643) (lf 3522861) (lf 7010609514903689986084) (lf 7453250302387237781643)) (node (lf 11745452195) (lf 15301640220) (lf 11745452195) (lf 11745452195)) (node (lf 1646791) (lf 138553498501216) (lf 1646791) (lf 1646791)) (node (lf 57731273252903) (lf 1022438073504071728) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 126455380754476) (lf 97318524526761) (lf 97318524526761)) (node (lf 123159128375440) (lf 8412724220483030745172) (lf 123159128375440) (lf 123159128375440)) (node (lf 16980484325) (lf 6493947545257412608012) (lf 16980484325) (lf 16980484325))) (node (node (lf 18143888236565) (lf 98964972404764) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651925142) (lf 138550545711156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 1135043453861691504) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800663) (lf 8559964871516177481748) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1155205) (lf 3178765) (lf 8117306067439661121562) (lf 1155205)) (node (lf 8412526040113556504708) (lf 1008922873689800788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 113263388508236) (lf 4765294659) (lf 4765294659)) (node (lf 1843415) (lf 1022420479841370138) (lf 1843415) (lf 1843415))) (node (node (lf 918828891648401540) (lf 3522871) (lf 8117423179721670639676) (lf 918828891648401540)) (node (lf 90673421238059478307651596) (lf 963886874261880860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 139654889193596) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 1022425979681292348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1237015) (lf 3424613) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 9372062976718496792620) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 9372062998708729348180) (lf 14430134419) (lf 14430134419)) (node (lf 7449731119) (lf 6493992581253686394892) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537050976269) (lf 126450682527751) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614297241) (lf 8486529193584326639668) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043081) (lf 1022425976460066828) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440164409) (lf 7010483405318030360596) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 598033) (lf 3162391) (lf 6789149504627947126816) (lf 598033)) (node (lf 8486322024707362447494) (lf 1117018060839911524) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 117111747289283) (lf 13825343566) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510321753) (lf 1022425977802244128) (lf 6510321753) (lf 6510321753))) (node (node (lf 3288473615) (lf 3547567) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488486540) (lf 1135026961187029020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980237) (lf 8486511192379956658252) (lf 13758980237) (lf 13758980237)) (node (lf 1007725) (lf 1022438074980466758) (lf 1007725) (lf 1007725))) (node (node (lf 5972893719) (lf 3408241) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740197) (lf 138550143057966) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 8412724223781565628506) (lf 119311307530389) (lf 119311307530389)) (node (lf 974931) (lf 7969849200743446724620) (lf 974931) (lf 974931))) (node (node (lf 1564833) (lf 1135001673023848492) (lf 1564833) (lf 1564833)) (node (lf 105016045559963) (lf 119858981978166) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388745191309338) (lf 1022424877082640398) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1040507) (lf 8117360107336654782484) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646745) (lf 3277089) (lf 8117414157129253093408) (lf 1646745)) (node (lf 15637749927) (lf 1035926877187244060) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 126458199326806) (lf 127007486173379) (lf 127007486173379)) (node (lf 811075) (lf 1022418281623388198) (lf 811075) (lf 811075))) (node (node (lf 1812111379) (lf 3490125) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155279) (lf 1135043453861691420) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893197967) (lf 9150611994532729618510) (lf 13893197967) (lf 13893197967)) (node (lf 1958059) (lf 6789068428839538032652) (lf 1958059) (lf 1958059))) (node (node (lf 14564139161) (lf 3391869) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930775) (lf 9371972905825460846638) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788998) (lf 9371981940512506298464) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389599349) (lf 6124994650483552600078) (lf 8389599349) (lf 8389599349))) (node (node (lf 1297089471455658008) (lf 12483354682) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 33538661785629) (lf 8486529194683838267446) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605901) (lf 1022420479438716948) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089087) (lf 6789095455934860443670) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 548869) (lf 8523849849) (lf 6493974572352735019030) (lf 548869)) (node (lf 2617548835) (lf 14228185172) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021045) (lf 113262180548666) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555767837) (lf 1022435872601735188) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 1812045835) (lf 3260709) (lf 8560172043696106668064) (lf 1812045835)) (node (lf 15637815465) (lf 12214255644) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489772093574) (lf 123159932829786) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876069) (lf 1022435873809694758) (lf 1876069) (lf 1876069))) (node (node (lf 5570224147) (lf 3457359) (lf 5570224147) (lf 5570224147)) (node (lf 8781442908838841073806) (lf 100067101294636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040714383) (lf 8412679184486756958292) (lf 16040714383) (lf 16040714383)) (node (lf 1941613) (lf 8117234002149041668108) (lf 1941613) (lf 1941613))) (node (node (lf 10404224881745549475850) (lf 3539325) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 93696104730989123407855654) (lf 102266661453876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577667287) (lf 9150621013826612281444) (lf 16577667287) (lf 16577667287)) (node (lf 8389566549) (lf 6493974567954688507918) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335435) (lf 3416479) (lf 6051252716781923729434) (lf 1335435)) (node (lf 125905424130211) (lf 16912539772) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015911309487) (lf 9371900854828492554298) (lf 105015911309487) (lf 105015911309487)) (node (lf 139103053717709) (lf 1022435872735952918) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 42334217805837) (lf 3211569) (lf 6936804530807277813808) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 17046683676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 138553766936676) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 1022421581366280248) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83418980840614172431630340) (lf 3342681) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318457376912) (lf 7822338316140471222316) (lf 97318457376912) (lf 97318457376912)) (node (lf 5704933443) (lf 8486529211176512684116) (lf 5704933443) (lf 5704933443)) (node (lf 15906480301) (lf 7969687071156861091852) (lf 15906480301) (lf 15906480301))) (node (node (lf 33537051025429) (lf 1105948) (lf 33537051025429) (lf 33537051025429)) (node (lf 31339772813353) (lf 9371873829932193398836) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865737) (lf 1022398488668962828) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114800375) (lf 6936669407425293664276) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 122887) (lf 3162383) (lf 7969786158045244817434) (lf 122887)) (node (lf 88858040197222780681601030) (lf 1035945571099918422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624729795) (lf 125358016593996) (lf 13624729795) (lf 13624729795)) (node (lf 17114554583) (lf 1022438072027676698) (lf 17114554583) (lf 17114554583))) (node (node (lf 81605370723237347941498886) (lf 3309881) (lf 8117540274411494113342) (lf 81605370723237347941498886)) (node (lf 103915460059277) (lf 116555749425180) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 8486457149184428113996) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 1022424880303865918) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12282175639) (lf 3457383) (lf 12282175639) (lf 12282175639)) (node (lf 6863008549520194945170) (lf 102266258800686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076869) (lf 8412724221582542372950) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718383) (lf 7231916387398939181068) (lf 17114718383) (lf 17114718383))) (node (node (lf 85837127663781805736280076) (lf 136348502523932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1116994424628740248) (lf 9150620987438333214772) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 136904298930377) (lf 1022438071088152588) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643491687329514818043960) (lf 6936714443421567451156) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1253511) (lf 3326231) (lf 7231916398394055458848) (lf 1253511)) (node (lf 3825541159) (lf 11543085084) (lf 3825541159) (lf 3825541159)) (node (lf 7822338331541218279556) (lf 119860995244116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843421) (lf 1022408385884373028) (lf 1843421) (lf 1843421))) (node (node (lf 10805715087) (lf 3293509) (lf 10805715087) (lf 10805715087)) (node (lf 34637904994343) (lf 1135030259721961500) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906611405) (lf 7896161339924160348238) (lf 15906611405) (lf 15906611405)) (node (lf 811083) (lf 5903597691702104670220) (lf 811083) (lf 811083))) (node (node (lf 5972959257) (lf 3424627) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447589) (lf 9298086850338686091310) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 8486529214475047567450) (lf 119311307415701) (lf 119311307415701)) (node (lf 111830139851395718072385586) (lf 8117540246923703418892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1564827) (lf 1035923580867362862) (lf 1564827) (lf 1564827)) (node (lf 9224227824150620029082) (lf 138550679928886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 1022399588717477908) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056411) (lf 7231970434992514236436) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 548875) (lf 8523817057) (lf 7969714098252183502870) (lf 548875)) (node (lf 12013838499) (lf 15033475168) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 123157785346106) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718556749) (lf 1130531059751780372) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9597722763) (lf 3227943) (lf 8560280130087163756576) (lf 9597722763)) (node (lf 3959791659) (lf 1026922976333217820) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 136354072559706) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 1022418282294476848) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161191059) (lf 3473749) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 15101190345) (lf 9371909876321398472788) (lf 15101190345) (lf 15101190345)) (node (lf 7584194605) (lf 6493929530858903093260) (lf 7584194605) (lf 7584194605))) (node (node (lf 12550627475) (lf 3441023) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091751) (lf 116560312827956) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134423) (lf 1144039658134306916) (lf 14430134423) (lf 14430134423)) (node (lf 7852433461) (lf 6936714440123032567822) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597603) (lf 3383707) (lf 7010483408616565243930) (lf 1597603)) (node (lf 99517413531813) (lf 17046757502) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 9371909862027747311674) (lf 140200551866543) (lf 140200551866543)) (node (lf 1135030266232471756) (lf 1130531059885998102) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 81000834017453136196747268) (lf 3375413) (lf 7231979457584931782704) (lf 81000834017453136196747268)) (node (lf 33538393350181) (lf 1008918473160097820) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 138553901154406) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1022435875017654328) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3473755) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 9371900847131911159852) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 9371972926716181774420) (lf 6107586579) (lf 6107586579)) (node (lf 7584211023) (lf 6493974566855176880140) (lf 7584211023) (lf 7584211023))) (node (node (lf 51131384569883) (lf 117653515763717) (lf 51131384569883) (lf 51131384569883)) (node (lf 11511308765289750364184) (lf 9371900851529957670964) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 103972048137830297584173080) (lf 1022407284762116108) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 17114783975) (lf 7969687075554907602964) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1171591) (lf 3293455) (lf 7969840201240773361690) (lf 1171591)) (node (lf 100617059360931) (lf 1026943869403299936) (lf 100617059360931) (lf 100617059360931)) (node (lf 1613893) (lf 138552156323916) (lf 1613893) (lf 1613893)) (node (lf 2089179) (lf 1022408385615937568) (lf 2089179) (lf 2089179))) (node (node (lf 11745239183) (lf 3473723) (lf 11745239183) (lf 11745239183)) (node (lf 130304812916909) (lf 1008923970718318620) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132458639373) (lf 9371900864724097204300) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129425608) (lf 1130524465500487742) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 118209782145171) (lf 3359083) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638464533) (lf 116559910174766) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 8486529212276024311894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584210993) (lf 7010591487311040937996) (lf 7584210993) (lf 7584210993))) (node (node (lf 12819112091) (lf 11543830572) (lf 12819112091) (lf 12819112091)) (node (lf 34638710399003) (lf 9372062981116543303732) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843240088) (lf 1022399588314824718) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136904835801273) (lf 6789149498030877360148) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1253509) (lf 3277083) (lf 7010591498306157215776) (lf 1253509)) (node (lf 7046766629) (lf 1035923578652311580) (lf 7046766629) (lf 7046766629)) (node (lf 8412670172896167501956) (lf 14227996756) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1843361) (lf 1022421580024102948) (lf 1843361) (lf 1843361))) (node (node (lf 11879456909) (lf 3260743) (lf 11879456909) (lf 11879456909)) (node (lf 34637770711055) (lf 1135032458745249820) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 9371909873022863589454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 6936615359831718608908) (lf 1958125) (lf 1958125))) (node (node (lf 12416393367) (lf 3252619) (lf 12416393367) (lf 12416393367)) (node (lf 846777897163571364) (lf 9371909855430677545006) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 972894631594852500) (lf 9372063002007264231514) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056419) (lf 6124985643284297842702) (lf 2056419) (lf 2056419))) (node (node (lf 1564815) (lf 1008905281503756340) (lf 1564815) (lf 1564815)) (node (lf 1548349) (lf 8412670160794827784246) (lf 1548349) (lf 1548349)) (node (lf 53332555817045) (lf 1022408384810631188) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389369917) (lf 7305793440084505690132) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389533793) (lf 6493992586751244533782) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 15436128358) (lf 29140078338083) (lf 29140078338083)) (node (lf 138551150149804) (lf 136351925076026) (lf 138551150149804) (lf 138551150149804)) (node (lf 105181121531399715324264476) (lf 747680008159674390) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 10403045515) (lf 3440941) (lf 7231916400593078714404) (lf 10403045515)) (node (lf 11611234467) (lf 14362001436) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 126458870415456) (lf 7047159881) (lf 7047159881)) (node (lf 1044961022799544484) (lf 1022424879364341808) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 12013756563) (lf 3408215) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 119858310889516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008919579920498832) (lf 9150566961834990714964) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8389501005) (lf 8559964867118130970636) (lf 8389501005) (lf 8389501005))) (node (node (lf 14698373275) (lf 3244417) (lf 14698373275) (lf 14698373275)) (node (lf 135802102669463) (lf 126455917625396) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1144040757645934694) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 6789077440436839301140) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 172037) (lf 3260681) (lf 8117288053041151606810) (lf 172037)) (node (lf 6641602578041397330052) (lf 1035940073541779532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325175) (lf 9371954898024021098554) (lf 17114325175) (lf 17114325175)) (node (lf 1843419) (lf 1022408385213284378) (lf 1843419) (lf 1843419))) (node (node (lf 774698310208405636) (lf 3522869) (lf 8117423177522647384120) (lf 774698310208405636)) (node (lf 59926403915789) (lf 1117004865827602460) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107521091) (lf 17046683760) (lf 6107521091) (lf 6107521091)) (node (lf 57731273498665) (lf 1044959920468590648) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 1008900882047959084) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 1135023662652325972) (lf 14295916691) (lf 14295916691)) (node (lf 7449927727) (lf 7969714092754625363980) (lf 7449927727) (lf 7449927727))) (node (node (lf 33537319477261) (lf 125353251864604) (lf 33537319477261) (lf 33537319477261)) (node (lf 101717107974297) (lf 9371927873127721943092) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509781) (lf 1022420478901846028) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577650871) (lf 6493974571253223391252) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 139271) (lf 3277077) (lf 6493992592248802672672) (lf 139271)) (node (lf 6715398561535624495238) (lf 1035953267547095140) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 119860592590926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089167) (lf 1130506871300915232) (lf 2089167) (lf 2089167))) (node (node (lf 1187857) (lf 3277119) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 1008926169741606940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 9150566957436944203852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117020816129196200) (lf 1022438074846249028) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1677910037) (lf 3539307) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 126455514972206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 1117010363386036310) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958547) (lf 7969840193544191967244) (lf 958547) (lf 958547))) (node (node (lf 1319063) (lf 1008900883457245228) (lf 1319063) (lf 1319063)) (node (lf 94905178115550791936065562) (lf 113261912113206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398278171) (lf 1022413881966198798) (lf 51133398278171) (lf 51133398278171)) (node (lf 1121531562716496056) (lf 7231916391796985692180) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1384593) (lf 3178785) (lf 7010609512704666730528) (lf 1384593)) (node (lf 11342766245) (lf 981883680853491740) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 119861129461846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 1022438072698765348) (lf 1859683) (lf 1859683))) (node (node (lf 1450129) (lf 3375437) (lf 1450129) (lf 1450129)) (node (lf 97318524510351) (lf 136347495825436) (lf 97318524510351) (lf 97318524510351)) (node (lf 1504262753983479822) (lf 1008919573745631310) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1958115) (lf 6051198665889813790732) (lf 1958115) (lf 1958115))) (node (node (lf 14563877013) (lf 3187075) (lf 14563877013) (lf 14563877013)) (node (lf 846777897163456660) (lf 8486511175887282241582) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106587207) (lf 9371972933313251541088) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859763) (lf 8559955861018387841038) (lf 1859763) (lf 1859763))) (node (node (lf 53328528777233) (lf 12214902838) (lf 53328528777233) (lf 53328528777233)) (node (lf 33539064438813) (lf 8265123229802647207990) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398294605) (lf 828743701940862996) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105000063164) (lf 8117540251321749930004) (lf 139105000063164) (lf 139105000063164))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 8117360108436166410262) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 917511) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 9371864826031473524794) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103053766861) (lf 1022418280549646358) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1155085) (lf 3440943) (lf 8117423166527531106340) (lf 1155085)) (node (lf 12550791339) (lf 15435874332) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 139653010145376) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 1130524464560963632) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 29139004465171) (lf 3178841) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318524526737) (lf 11543642156) (lf 97318524526737) (lf 97318524526737)) (node (lf 123158994157712) (lf 8486511196778003169364) (lf 123158994157712) (lf 123158994157712)) (node (lf 15906676941) (lf 6789095450437302304780) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888236557) (lf 98959536390151) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076626847213796245654) (lf 139650057355316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 1144050653250650224) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 5903651739295679725588) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1220741) (lf 3195149) (lf 6789149501329412243482) (lf 1220741)) (node (lf 8412526040113757855876) (lf 1008922873824018516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5570617411) (lf 116561923440716) (lf 5570617411) (lf 5570617411)) (node (lf 17114603727) (lf 1130506870898262042) (lf 17114603727) (lf 17114603727))) (node (node (lf 1171471) (lf 3178809) (lf 8560145037491505184828) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 981901273039798300) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 9371873843126332932172) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738633) (lf 1022435875286089788) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256632912558071889926) (lf 3457381) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388643) (lf 98967723868206) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 8265123247394833252438) (lf 14698569923) (lf 14698569923)) (node (lf 17114718439) (lf 6494001588452941152268) (lf 17114718439) (lf 17114718439))) (node (node (lf 51129237020685) (lf 126452897726492) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614280873) (lf 1026919678603984948) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043033) (lf 972854491970469900) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121032793) (lf 7969714097152671875092) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 598041) (lf 3211543) (lf 8117315077937450762272) (lf 598041)) (node (lf 8486322024707295297670) (lf 1117019159478976517) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 136353267253326) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332555800609) (lf 1022435873407041568) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 2214731789) (lf 3359043) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1026943867054456860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849541) (lf 1008918474234003532) (lf 121509793849541) (lf 121509793849541)) (node (lf 893003) (lf 1044959921408114758) (lf 893003) (lf 893003))) (node (node (lf 2214797333) (lf 3457393) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740181) (lf 139649654702126) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330785941) (lf 8486511200076538052698) (lf 121510330785941) (lf 121510330785941)) (node (lf 974899) (lf 8117423153333391573004) (lf 974899) (lf 974899))) (node (node (lf 12819062935) (lf 11678031918) (lf 12819062935) (lf 12819062935)) (node (lf 103916399648939) (lf 123157516910646) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584816600607743361050) (lf 1022425976594284558) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 8560081965106489327636) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646761) (lf 3522851) (lf 8560136014899087638560) (lf 1646761)) (node (lf 11879653541) (lf 98963563118620) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 14362214486) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876195) (lf 1022420480646676518) (lf 1876195) (lf 1876195))) (node (node (lf 3422724115) (lf 3539277) (lf 3422724115) (lf 3422724115)) (node (lf 105015105872015) (lf 1144050653250650140) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695943) (lf 9371981930616901648462) (lf 1695943) (lf 1695943)) (node (lf 1859787) (lf 6936642381429482881036) (lf 1859787) (lf 1859787))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 9371981913024715604014) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 1117015860944175200) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131109) (lf 6493929531958414721038) (lf 8121131109) (lf 8121131109))) (node (node (lf 1297089471455658000) (lf 1008908580172857402) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 68723570810925) (lf 9150611981338590085174) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398229021) (lf 1022421578950361108) (lf 51133398229021) (lf 51133398229021)) (node (lf 14093884496544902529086) (lf 7969687076654419230742) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155655) (lf 8523849841) (lf 6789122477532624715798) (lf 155655)) (node (lf 87650737709102135901454371) (lf 14362386518) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100906021037) (lf 116560715481146) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057741) (lf 1022438071625023508) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 2885787659) (lf 3309861) (lf 8117459193125526880288) (lf 2885787659)) (node (lf 15637881001) (lf 1008906378532012060) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489704943750) (lf 125358956118106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 1022438072832983078) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 102266124582956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893165199) (lf 8486466160781729382484) (lf 13893165199) (lf 13893165199)) (node (lf 7584194661) (lf 8559955859918876213260) (lf 7584194661) (lf 7584194661))) (node (node (lf 10404368996933625331722) (lf 3359103) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 93696104730988573316399126) (lf 9371783757939645825076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384919) (lf 9298194966416557129828) (lf 14564384919) (lf 14564384919)) (node (lf 8389566517) (lf 7969714093854136991758) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597579) (lf 3449251) (lf 6125039693076896153626) (lf 1597579)) (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325111) (lf 963872582355566650) (lf 12819325111) (lf 12819325111)) (node (lf 1008927827197329612) (lf 1022438071759241238) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 80999653353768227677749252) (lf 3244337) (lf 8117396151526836600880) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 954875276826345500) (lf 1417261) (lf 1417261)) (node (lf 1777865) (lf 139653278580836) (lf 1777865) (lf 1777865)) (node (lf 9076870068535266394278) (lf 1022424879901212728) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980840616371454885892) (lf 3359067) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318323159184) (lf 918828889500385324) (lf 97318323159184) (lf 97318323159184)) (node (lf 5704933395) (lf 1026937270790029396) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 8117261023746805940236) (lf 1957999) (lf 1957999))) (node (node (lf 51129237069845) (lf 112159112134684) (lf 51129237069845) (lf 51129237069845)) (node (lf 31339772813337) (lf 8043735278220454035508) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426865689) (lf 1022399588180606988) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 7010456383720266088468) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 188423) (lf 3211535) (lf 8117360110635189665818) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1008926172224684122) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 126457528238156) (lf 14161600707) (lf 14161600707)) (node (lf 1794263) (lf 1130524463084568602) (lf 1794263) (lf 1794263))) (node (node (lf 9961593105863934074886) (lf 3359035) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103915728511141) (lf 1117009263874179100) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 954875278705459276) (lf 14698504387) (lf 14698504387)) (node (lf 136904835915945) (lf 1022425979815510078) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 118209782161559) (lf 3506535) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 8264979110216524578862) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 1008923971792142422) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040714415) (lf 7305703363693911605260) (lf 16040714415) (lf 16040714415))) (node (node (lf 85837127663780156267462668) (lf 138547525812252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1116994424628641944) (lf 9371981916323250487348) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 136904298930329) (lf 1044959917515800588) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775456473) (lf 7231862348601457147924) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1384583) (lf 3162395) (lf 7305703374689027883040) (lf 1384583)) (node (lf 7046766631) (lf 1035922479140667420) (lf 7046766631) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 123159530176596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304993) (lf 1022413883442593828) (lf 15101304993) (lf 15101304993))) (node (node (lf 11879456911) (lf 3342661) (lf 11879456911) (lf 11879456911)) (node (lf 26941189316623) (lf 1035953265466703900) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832738445) (lf 9371900865823608832078) (lf 14832738445) (lf 14832738445)) (node (lf 811051) (lf 6051171644292049518604) (lf 811051) (lf 811051))) (node (node (lf 5973155865) (lf 3473779) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447573) (lf 9371873826633658515502) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330671253) (lf 1026940569324912730) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023651) (lf 8560280119092047478796) (lf 2023651) (lf 2023651))) (node (node (lf 12819030159) (lf 12080685108) (lf 12819030159) (lf 12819030159)) (node (lf 9224227824150619963546) (lf 139650191573046) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698569883) (lf 1022401787740766228) (lf 14698569883) (lf 14698569883)) (node (lf 2056379) (lf 7969840197942238478356) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 286739) (lf 8523751521) (lf 8117288050842128351254) (lf 286739)) (node (lf 12013854883) (lf 15033491552) (lf 12013854883) (lf 12013854883)) (node (lf 138551150198964) (lf 125356808634426) (lf 138551150198964) (lf 138551150198964)) (node (lf 51132995575837) (lf 1022401787874983958) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 10403029131) (lf 3260711) (lf 6494001601647080685604) (lf 10403029131)) (node (lf 3154468899) (lf 13690830876) (lf 3154468899) (lf 3154468899)) (node (lf 7047028807) (lf 138553095848026) (lf 7047028807) (lf 7047028807)) (node (lf 128108474179749) (lf 846773493613166640) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403111059) (lf 3490133) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688749) (lf 113261241024556) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101173961) (lf 8265123246295321624660) (lf 15101173961) (lf 15101173961)) (node (lf 8389501029) (lf 6789077436038792790028) (lf 8389501029) (lf 8389501029))) (node (node (lf 14698111123) (lf 3473791) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091735) (lf 117659824472116) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650887) (lf 9298276031209849946212) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 5903633724897170210836) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 7231844337501482516506) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 954875280114745420) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 9298140900131284402234) (lf 17114325179) (lf 17114325179)) (node (lf 15101288663) (lf 1022405086678351898) (lf 15101288663) (lf 15101288663))) (node (node (lf 81000834017453136398098436) (lf 3424565) (lf 8117423173124600873008) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 1026932871938015260) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 139653412798566) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243941) (lf 972878682836893752) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136316053) (lf 3490139) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 9371909854331165917228) (lf 3557187619) (lf 3557187619)) (node (lf 14430150867) (lf 1035944470044786772) (lf 14430150867) (lf 14430150867)) (node (lf 7584210991) (lf 6789122472035066576908) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143888187405) (lf 117656804573212) (lf 18143888187405) (lf 18143888187405)) (node (lf 94300641405253634983526424) (lf 9150548929844295155764) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048106303450790821912) (lf 1022408384273760268) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783927) (lf 8117261028144852451348) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1237127) (lf 3178773) (lf 8117414153830718210074) (lf 1237127)) (node (lf 127005338427555) (lf 1035951068523839584) (lf 127005338427555) (lf 127005338427555)) (node (lf 55531042054213) (lf 139651667968076) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114521807) (lf 1022413883174158368) (lf 17114521807) (lf 17114521807))) (node (node (lf 11745222795) (lf 3506491) (lf 11745222795) (lf 11745222795)) (node (lf 103915460010125) (lf 1026938369496236060) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601153092) (lf 8486466156383682871372) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1117020816129425576) (lf 1044959920871243838) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14429905047) (lf 3391851) (lf 14429905047) (lf 14429905047)) (node (lf 33538661720085) (lf 117659421818926) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 9150611998930776129622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161841) (lf 7969822179145682452492) (lf 7584161841) (lf 7584161841))) (node (node (lf 1319067) (lf 918828890909671468) (lf 1319067) (lf 1319067)) (node (lf 94905178124558541550665770) (lf 102266795671606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843141784) (lf 1022405085873045518) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905708339416) (lf 6789194534027151147028) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1384581) (lf 3375389) (lf 7969822190140798730272) (lf 1384581)) (node (lf 3825606697) (lf 95665028186140) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 136353669906516) (lf 1630279) (lf 1630279)) (node (lf 15101305049) (lf 1022424878559035428) (lf 15101305049) (lf 15101305049))) (node (node (lf 1187981) (lf 3293511) (lf 1187981) (lf 1187981)) (node (lf 91277957943850287122169894) (lf 126451354222620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 8265123242996786741326) (lf 1695823) (lf 1695823)) (node (lf 1941731) (lf 7969633027961332547596) (lf 1941731) (lf 1941731))) (node (node (lf 14563877015) (lf 3424633) (lf 14563877015) (lf 14563877015)) (node (lf 846777897163571348) (lf 8265123225404600696878) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 990909030104334484) (lf 8486529217773582450784) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056403) (lf 6493920524759159963662) (lf 2056403) (lf 2056403))) (node (node (lf 855771900466610318) (lf 1008905281637974068) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 33539064504365) (lf 8486457137089800208438) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555817037) (lf 792714904921833492) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852565098911132447113276) (lf 8117450179329202356244) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 8121098337) (lf 8560027923010472411158) (lf 1138821)) (node (lf 55528357404707) (lf 15436144742) (lf 55528357404707) (lf 55528357404707)) (node (lf 1564735) (lf 138550948364346) (lf 1564735) (lf 1564735)) (node (lf 139103322218715) (lf 1022408384944848918) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 11476885643) (lf 3457325) (lf 8117360116132747804708) (lf 11476885643)) (node (lf 12550774955) (lf 14630469660) (lf 12550774955) (lf 12550774955)) (node (lf 12101532535098123534404) (lf 15033303136) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1062975421309026468) (lf 1022425978875985968) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14161240211) (lf 3424599) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126824) (lf 123156845821996) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 113263389507728) (lf 9298140914424935563348) (lf 113263389507728) (lf 113263389507728)) (node (lf 8389500973) (lf 5903651734897633214476) (lf 8389500973) (lf 8389500973))) (node (node (lf 120409073868939) (lf 1089543) (lf 120409073868939) (lf 120409073868939)) (node (lf 7010591510958326464662) (lf 12080513076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 9298276032309361573990) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 7969669061156398088212) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 303109) (lf 3293449) (lf 8560009910810986151962) (lf 303109)) (node (lf 8412490009117514285188) (lf 1117004866700378188) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1144016568390123578) (lf 17114325167) (lf 17114325167)) (node (lf 15101255887) (lf 1022413882771505178) (lf 15101255887) (lf 15101255887))) (node (node (lf 918813498284261508) (lf 3424567) (lf 8117540271112959230008) (lf 918813498284261508)) (node (lf 90671650296583557193433100) (lf 1135019264605519900) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107521035) (lf 138555109113976) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642343) (lf 1022421581634715708) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 954862087049461892) (lf 3514795) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 1026915280557473836) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 1144030862041284692) (lf 14698602707) (lf 14698602707)) (node (lf 8523735119) (lf 8117288045344570212364) (lf 8523735119) (lf 8523735119))) (node (node (lf 51129505521677) (lf 125351036682247) (lf 51129505521677) (lf 51129505521677)) (node (lf 136901614297269) (lf 8486511179185817124916) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043093) (lf 1022421578413490188) (lf 136903762043093) (lf 136903762043093)) (node (lf 2039929) (lf 6789122476433113088020) (lf 2039929) (lf 2039929)))) (node (node (node (lf 204817) (lf 3293461) (lf 8117306070738196004896) (lf 204817)) (node (lf 8486285992611741450374) (lf 1035953267681312868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 123159127523406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144037465285902542) (lf 1022421579755667488) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 1140973581) (lf 3309887) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486564) (lf 1026940568519524380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601103884) (lf 9298140910026889052236) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1117020815994978472) (lf 1044959921273897028) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2214797335) (lf 3285391) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593222676) (lf 11677859886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510599237843) (lf 1144031961552912470) (lf 121510599237843) (lf 121510599237843)) (node (lf 958515) (lf 8117414146134136815628) (lf 958515) (lf 958515))) (node (node (lf 12819112079) (lf 1026915281966759980) (lf 12819112079) (lf 12819112079)) (node (lf 94905178124557991190806554) (lf 116560447045686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388745191374922) (lf 1022418280012775438) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136904768684216) (lf 7305703368091958116372) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1646737) (lf 3211553) (lf 7231970441589584003104) (lf 1646737)) (node (lf 11879653543) (lf 1008905279020367900) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 123159664394326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827491) (lf 1044959919126413348) (lf 827491) (lf 827491))) (node (node (lf 1204243) (lf 3440973) (lf 1204243) (lf 1204243)) (node (lf 105015240155303) (lf 138546787516444) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920480632667160590) (lf 9298167932724164952142) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056431) (lf 6124985642184786214924) (lf 2056431) (lf 2056431))) (node (node (lf 12416458905) (lf 3219847) (lf 12416458905) (lf 12416458905)) (node (lf 1499191) (lf 1008901981559586862) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1035951067114553440) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 5903633721598635327502) (lf 1728691) (lf 1728691))) (node (node (lf 1297054836503805968) (lf 12214919222) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 68723570860077) (lf 1008906379606097974) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 1022418280415428628) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104999932092) (lf 5903651740395191353366) (lf 139104999932092) (lf 139104999932092))))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 8560081966206000955414) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1106032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 9298086856935755857978) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890928845) (lf 1022420479572934678) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 42333143932939) (lf 3457327) (lf 8117450188125295378468) (lf 42333143932939)) (node (lf 11745452171) (lf 917532) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 126459138850916) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 1044959919931719728) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801187861) (lf 3211609) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 136350985551916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 1008922872280514644) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 6936669403027247153164) (lf 15906676909) (lf 15906676909))) (node (node (lf 33537319477275) (lf 229381) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361651826838) (lf 7822338320538517733428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 124805710831654) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 6125012668180596998164) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1351813) (lf 3244301) (lf 6789194537325686030362) (lf 1351813)) (node (lf 1368103) (lf 1026937272199315540) (lf 1368103) (lf 1368103)) (node (lf 97322144410151951708749891) (lf 117661435084876) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843407) (lf 1022424877887946778) (lf 1843407) (lf 1843407))) (node (node (lf 43433863553039) (lf 3211577) (lf 8117540273311982485564) (lf 43433863553039)) (node (lf 90673421238059478307602444) (lf 1008922871206674460) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 8043735291414593568844) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 1022438074309378108) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10256777027746147745798) (lf 3506533) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12282388627) (lf 9371756733043346669614) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 9150566962934502342742) (lf 14698569875) (lf 14698569875)) (node (lf 16040911055) (lf 6789194529629104635916) (lf 16040911055) (lf 16040911055))) (node (node (lf 51131384569877) (lf 7516422151) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614280857) (lf 9150611980239078457396) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930389) (lf 1022435872064864268) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121032761) (lf 8117288049742616723476) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 598057) (lf 3227927) (lf 6789194540624220913696) (lf 598057)) (node (lf 1384489) (lf 1135033558995271782) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 138552290541646) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321697) (lf 1022438072430329888) (lf 6510321697) (lf 6510321697))) (node (node (lf 3288473613) (lf 3178821) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 1035951066443415580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 9298167931624653324364) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 1022438076188426328) (lf 892971) (lf 892971))) (node (node (lf 3825410069) (lf 3482023) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995749) (lf 918829989012013102) (lf 103915996995749) (lf 103915996995749)) (node (lf 117112149942421) (lf 1008926170815397978) (lf 117112149942421) (lf 117112149942421)) (node (lf 811091) (lf 7305793435686459179020) (lf 811091) (lf 811091))) (node (node (lf 1269911) (lf 11678048302) (lf 1269911) (lf 1269911)) (node (lf 103916399648923) (lf 126456051843126) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 1022435872199081998) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 7010591491709087449108) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7379454317793767374980) (lf 3178789) (lf 7969849211738563002400) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 1116991671687872540) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 136353804124246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892579) (lf 1022421580158320678) (lf 1892579) (lf 1892579))) (node (node (lf 5570207763) (lf 3359055) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 1144027563506401358) (lf 13893165199) (lf 13893165199)) (node (lf 1859755) (lf 7010429357724455305228) (lf 1859755) (lf 1859755))) (node (node (lf 50029725442067) (lf 3441021) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638307680279) (lf 9372062977818008420398) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104419007622332438) (lf 1135030259722092640) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131093) (lf 7305586271203111387150) (lf 8121131093) (lf 8121131093))) (node (node (lf 1297089471455625232) (lf 13691297868) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570810909) (lf 9150620988537844842550) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605853) (lf 1022424877485293588) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114783935) (lf 8117261029244364079126) (lf 17114783935) (lf 17114783935)))))))
set_option maxRecDepth 524288 in
private def p33962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409c79581a31f6540f681e8fcd0336416a160c2c10e0542f629485d8a17342e485e490592be241285cc6872171481e9028f31034640aa902c19b035e3c7a6fecdfd1b6e06bc72b5203868a1de2900c7df052210641e7493d86a224f44af88b0927724ec4b88894a3ff103c16e5103a2061d928fec03d007e47ee19983b706e147e610d8e6aa3ef098474451dda3ba018217ac2f505f60faa8fac06123ba02ba8f9c7a90b721f3a4a1c94312e2240a8f8c95f127947be2df856ca3db1cc434e483392da20cc03051eb927625c44bf42f785ee095a8f4c1650cc2124449051e7923a216e4ba885a8b8f171c03f51e588e6311a8f1c9451259248649085b0a38f05dc8e3496392fa258c3b251e183f247468e8885ea3bf0b945a0485192ee2142490c92112da21e40ff51dda39620c28edc879040133062f88cc0a3b3343c3068cd0998317ec2fb8cc09a7b03e409f4cef9aba33bc2398d3c907b20f48ec8cdf0bea34828ecc5ed0bde332a41ecd6119ae180468b418b831620f28a5c48b229522de4b888b6a3af1f9c20851d58f1625964b889650ec9474e4b68920908b25d442251d192da21e28e7cc1708362f928e6c945119945b63cf857b22da1a728e5c977107947260a7839ca38f03c403f51c5894e1f3a8e1c0f300fd47061f98aeca37f241c2a751bd86ca451a8ddc5b3106b018441a8922a373013418551b79092220e4b68882a36b03a403f51b382f601fa497c79b0a5217644978937119e26441e986e30ff9459e39c879b22cd46c61e991ab0bbd46be134821ca35b0d0c1a084baa3171f8c3a2918aa357234446d8930a3531f8c3d6873d100545763f2915ca2b71f848ad497b92f6200a48bc971122d469e07a807ea21f1f7c0c085fd221d469646d88d0a34722e44a2c95f128945963ef841b22c9468607a851d233f01f4193519d8fce1fd247fc98911fd45be33c916ea3371bf43b985e8a33311cc34e51798c121c648bc5197834206cc7d350cf894a01fa30cc4bd0a6218642f444c78fce14fc1f490cf06820d0c26351958a52175a433c97510cd1c0641a80608a7f1f9c38082a1054614fa460c96d1181231649a88c4a32714a42be482d905a224a4bdc76b07c525464a886ea904b20944bd48a1867622828c8c29d0e05463e3bb856a924f262449341978fce0a8c0cb83e8a2d31f9c19d91688b9b16642be45c98b9201ec2e643238a6614d40174321864601d4190518d8f6a053c1d046a18cf21a828c5c42d100510ce2198802a31309ec13a8692a30f19fc3418256929b20b44a686eaa30b23ec49b8898905320a449744c992fa24a2263c4c9098e00ba25dc4bf097600ba28cc5191251460e04c8449022e00ba8c0c4070e460b5a8bfc6af0d3d45c68b8898ca2fb1a04341802e91f3257c47c50e38c46438a8bdc70d22f312bc05284d2a25f1c9489751778a4617d42eb51758cfa1c6c349517381a20a74215830691431ed40a7839a905720ac450489d913a45c64b88942878b0f14375516f88e61a828b6c94512be24628b5c6eb125a257c4a85169884e0f8a8b3c7dd052210740c090f1a1e21ff28b2c331079d458e148833107ad4586290857aa2bf1bd43768692a2bb186c3f9515b8c421fca8acc5d722af134c8aac927131223d28a9c17b07914546493898912f1227e4af889ea29f09543a08258a29b014412a8741222d452e1d88061118620d64ab8834a29311042405147807e09d41048238a28b03c410140b580760b2c05a514390a2062e4bb88768313062c0048188821b03740fb410b821a042c3bc5141866a0f8a89fc333073544f601e8333067e04c2865c7b3219516162c085850ef141ce839905f04e641aa839c26f04e241ca89dc03d02e601fa89cc209046d44de14086d2a26b19f43408466a2671c743685131893613f4242512f8fce0a5c381512d8e7e12e4381512b80a209e403f5129821204c2893c26f0755163e08481730261162e2c7858b0ef14496029849f00fd448e1658326a2430b3c88c511f86e60f0288ec10906d204c288dd119016e1c9416b5119807602d2440c977110144560289114a22f09d4028820904b1444e17b9112a22b096400d807ea227014413b825a91d325d4474450f8a1e01fa888c7d9118e233c416882912f224bc2ec85db0eaa1b743f7510d8fbe12c40c0910d105a231c493910f87aa1d8c2ee510d91ea134a413c21b07f6209a885c7e10e361fd2884c4a900fd441e88287ef12f220b44638961079e1b9c3b251058db21b7c3b283cf220725944b888caa203041c09b48278c1e11443c480a50cee1a3449d882721ff225447b90d90dd2135287ec0730b9543ee47d86eb1052254a87cc5210b3215ea87bc18f032600ba87ac989118d1466412898a8a27144c03b8518a1e7034418350d98e324362878d0db07a5435633b878b0e264352877c7210c4d43b619a8372a1d719f434850e98f6a1de2873c7e5097a17a2872c7e121c71c843fc50e189461f3a86fc23321bb19f42318696a1b7262c464c97d1191436605282bca1af0cb41e750d584361a324a7c4a50da90f164be894e87870f1403c83c2a1a70cc41ea50d18fba148c2fb85d6930f26244c350cf8bd21ddc1f450cd8c02153229fc5e90a7a14fc01750cb8cfe1d0412986aaa19312bc863c47309e51b3e0398079064d1b36366807d0d9d) (ReplayFast.packedGroup 6 0x498692b85daa4bf1ac43e2525d821604c28b1c71122c546562fa919512a5496e119836ca4b3262c2648952a4af45443f752558e2e1fba866c4510b3214843c490cca4a70504928c85b1045493e39087f292cf1e7c4c7898d128a245c4b3857b0d5a165c3eb524d8bde12c44ae524b8a9a243c49f52498e3a118c87552398e4218743f9522d8e361fca912c71b22b54816482892ca3eb1c843fa51ed8e4218943f951c78a5217ec25885d6a3630a1436851af8a46466625985d6a32b15348bbc90b125545b625885daa2c7114434451598e1e1fba898c29107ad448e14286d49207240c48b857aa23b0a2c4a5511b8882120a887c81b1045254e2588952a21b17f48865107806647d2882c7df2361435e3ee9158a1a71f6488350c9863a48e285ec67d245934f633c916c931312c4887492f8fbe24ba4bec03b22351b6e36d91048d2319f4348497b8f3e46624bbc7e312f525d6029913092e31ccc86444338fc610ca4b7c1b324490bd63f382f492db06c4902496b8fbe435a4b4c0471a79259e33c91ec85ef014417b49618506471a4afc7db217925763ee919492af00dc8d749558832458a4a9c7dd22ed25460b9911c926f03b489143d38fbe0f4a344c6770d11048601a81208d3b19e434e421f806e087a110c0370441087601b821c88ab00e422a44538072114a22bc03908ad02ae01980aa815b00cc05640a78066029a054c033015102be01980ae8283011c0a0413f808e04fa0a1c047028504f6023813c824b00d409240c1808a0302062c0450189030e02280c28193011406440c7808a031a123c049048d09260248248848b01241224129806a04a222cc03908b1088e01b8222849701241254127806a049a091c0350245244e3ef90d288ef012c23b4479809611e223ac04b08e91a7e33c869e921325f44844839931220e221fc989087d23b64c489129043255c41048e392ae238a447c957111d22164ab88849083255c42048a992ae22a2425c9571095236e4ab88ec903f25b440f488d92da223242fc96d10bd214e4b68852840f236c10348bb91b622ea45ac8db1169226e46d889a90e7236c439491b926e246a487c937121d23ee49b88fa90e324dc438494b92be254249ac95f12b924ce4b8896e915f25c4457490b92e2242a46cc8d91265239e46c88e6924b236449248f191b223c2479c9351295235e49a88d6915724d44554891926a2242443c935110d20764bb881c91c325dc470486992ee21a240dc975103522264ba88888ecb25ac3b248dd92d21d9243ec9670ec920e64b087648dd72554375483792a61baa24bc8f3092d10fe46e843e840f21f4103406190720182418c83700c120be4188060904720bc030401590460052410c8210029207e40f8014903b207400a50f1883a1ce43ed8181052243c2468c8d111b6264c3fe517f8e5219e48bf4929931625f449485de879f1f7c1e743d78fbe0f5a1e8c7df07a10f563ef83d48fdf1f643f747fd8fb61ff22edc7dd0bb5177e3ee85de8baf1f742eb45d98fba17622eec7dd0bb91a2e33b868a8d1b19dc34648278e32209a8a6c2752299453e028914e816b03b405a51898cfa46228a4c0532291460614b9180a2e71d1c8b950e38fc2438a8a0c7e7228144e613a91388b1f00f42c75129807a44a2890c08f22410956028825484af014412b425980a2096212ec05104b9120e0298482890f014c243448180a6120223fc05308fd1216029848490071f8c401425b80a2096a11bc03f046d0fae3f383ea8bd31f942f450e58c3a43923fbc7e10fed02e601d80b8816f00ec05b42118d060842225c681089504de01e8136826700f40994131807a04c2069c04d01a51aae33f86aaa20300f48804151809e054205dc03b017504d601e8134827300f409c46938cfa1a4a34ac67d0d291aa633f86a88d4f19fc35346a58cfe1a9211ac03f046908f601f823c847300fc11c423b807e08ea233c04108cd1196020846488d701042354469808211a2236c04108d90f8e3f383e287cb1f9c1f243e78fce0f9a1f4c7e707d11a5e33e86968ff31f843fc47f58fc21fd23f9c7e10fe548ce3ec92328c331f9430c4021807e00828cdc7e52335461e0289186a26b010489a481b90360052923cb57048632a2922ccb316b60c3c590524389061a0422387789fef3c247c781a31fed49063bc8119247548fe37f82a305421de491ec5390a7600ba91dc6ff0dfa026c8be50a5873207ac1ce50a1a14242941be9018a4730a4c07480ef060a445c16c52378ece1f3a91ac04d00a20c12919c7dd0fbe30ba918c71304360ae2917c33b084e4632916c6830dfe08e416c522b895e13d2914c5c30fa548861dd92208d23438434852278f5216dc3e952199eba3fac0d790808b8f05e410145c58b8a171a665d219156e332c2fc8cd6a44b066c0d78f26a4471f3c3e8817b078148861dc807ea43f32b42398c808043019c0108238a43b3ccc7dd81bd2101486e027805107413e0e7c18ee503463da290cd2190c1e17f468b5219959217d456d52178b821f3a0a2c7ab077605141cd52118cf21cd43d082430d3d231e01e8041242120b641688c6a22b44540f1830aa42b1e948c5435186a20ae4909c8b1112f257c44b52118b7e15c2907c4b321a148360d18e2ea41700f401f90eca41340a47da81a31e59435e14890d6a04f)) (q (ReplayFast.packedGroup 6 0x179c29f83eaa3b720cc8ed541d8f564c3aa0dc6250ff144b633f912ca61f1f9c987541981be0c5405388a5a3962292a0bc1170a81505619d83e2a82723e42675411929a224aa07c94b10f950368f8892ca8171a2426790e191f624fa236c46d094a4382a04c32b1071501e2b485710ed214d493287d2a80b1da429987cf2807129423354018ad215c43b483670fa54ffe48284f2a7fb0e8c2cb87d29a7b11cc69e53fb8fc61ebc9fcc3330ef14fde1098696a7eb0a341e753f38d5a49229f8c20904a9437e39290dea7df0dac2b853ed866a43b41b6817302654fae35d8688a5d70b7c16d8227053200ba96ac7ab076e44fa944c71f25a922ee3f392ea8d8f4844121894911760e1a089c6c725121aaa088c11102264fa63e38778a7cf042c9ea53e585da09129f1c34d04394f860a893df822604443bc53dd89721d1c9d753db8a92049607c8124a7b304841d588c510ad4f5e245843b0246216422953d582e204ca9e9c69b048d4f4638f8692a79f216c09e53cd81ba00cc02380f9105e21449e453cb835e02ba9e4c1af02454f1e8e588e101561164153868504794f1607d819b02454f0e4788864a783152421d84529753046c1a685490ada0dc45d453bf8952129c9dec07d00f64eee3e783c6a77303d428e53b789ce14729dac0ef0a354ca603c9328a76704f40078244a76305dc10153af8e4a4bd29d6d1cb0159216647388589aa31abc6a853ab80fa01d428d53a98f9a1b529d3c48f10654e96199936aa7471ecc3a082530d4d4e8639187f889b7136c2748702873f09ac01b804702b21c021cbc39f0ed60e5a9cfc16101f215dc0a0539d8ab21de29cdc115011e0f7c0cc539990a621229cbc1150ef14e5607c8122a727083411c539186c604c29c7c10b02654e3633785caa71713842324395821204ca1c5c39507161de29c4c4fd0b2211fa9c3c08f016d4e161be820504914e0e04180c301524e068e58846a6ff20144068c9aa6fb204c65d537b98ba315c4068c60a6f3020c06253778ac604ca9bac101030e04fc42f886aa6e71dd43b3839ca6e3024407780b6a6df09f411c536d84fe08da9b5c7ab07314da62fd85ff1559433e02090cea6cf1c04030886111e205040088474a6cb034421c53638a821de29b0c5290a42345a9afc33121a54d760b9836707914d6e04580c2a6b305cc1b953579db23a1434d8ee0a6ab151c09146c1906223cc36053538a52148468c5351871e05b41e3534fa69e2f343c68d3aa69f1dfc3c08baca5431e1c950511b8932446a9a6c20504394d2e1648236a6930fd45385347a68e0fbc1f88a64a68f2c1c1fd8a8aa68b0ffc5325343901232ca9a0c7e7067643a299fc17502714cf614b83e6a6770cbc10a8354a6174c2c659532786764c9a99cc599023e14842a7533781d602ea99ac7390ff94cce20283350fea1bcc1f452dd823e0d4a2e6c5990a4217343c6811f25b94cc61368700a65f10b414e918b0ed60faa996c40124ab1e1492a5317867610a498b93188d1b1c44346532b90822152994c07306494c9e212829d07d5135625884d4a64b047c2a953238e722dda437c92710dd4c863d287cea63f48fc1f1531d8e46101c3fa531b84a60e82980c3b726014c663d7842910054c5e37d83eaa62b10145cb5313880a1fd2988c7230fe94c3e19d8778a54f165c95352f98f564be2986c213089a1a5a985c809192d2be608f8af8a613086c3c5868aa60f1ba41eb53058eba1ff2981c3f312d54c06199836e92ef25dc3fa52ff87da0fd43fa8723163910ce3d7874508654bf63c98964a5f71b7c1ea52f9876e1f4a97bc293060d4bd61498702a5e7174c31452f18a5e1de2977c5230bb11a36228868ca5db08cc1b952eb866a48fc8a052e989661cec27b52e787be1de2972c81319614b8e45388c107654b1e1fc8181258d4b863d88778a5bf1b942eb52d38f0e1c5c96952dd8a9e24264848914a5b7023401752d9830224ba942c78725094b5e38a9256a5ab08cc34951a38f42090c90891a307094b4e1fe87ee9b3b19e43d089649afb35f440988051b0135f66ce88091af9447639d911ca5a320e44bc52cf90662122966c07d00f217422e6c5210b994b2e373927ca5930cc41e852c7a2220f424bbc6ed0de625da962cae115ee204c57a52c380e61472168c2d10e054a062909280a58308cc38f8696a57f01cc2e852bd865a0f5295dc28d07a54ae63a38702a56f0cd43bc52b5852e4502959c2a105460c8a94ec7a725394ac63619248a55f05f41f552ad8f1a2592955d1f10d114aa63e786a50b2e11bc2bd52a78d5a1f3a952c02506894a7636186a8a31320a42ec46a98d4a1aa4376874123124a7412a52a3841a08d2950c11f07fe154c3f7890f13054a7e0748306a53b0824349529b888211fa94cc7110b321e24290860108a21534267929791f2243294ac77d0a52167493c52938c46493a948c73d0f5a127425586a481970a7c0658306a51f119c2b4528d87da1fd2945c17307814a261078254a50f042c1ae8130a50b0ffc3f7528388a6239c03052818b3a15ea348c6c90d2149fe14e830aa4fb20a446e527b8e3643aa93cc451232949de3e8927589561f4a939c5c10fa549c614386d0a4df0a1c36a526d8c4215aa935c30706120a6c12c52698af6499e48b892a915722ac418526582e604c2931c29d07c5) (ReplayFast.packedGroup 6 0x15ac9ae946aa8ef1edc3b9946326ba15b2a37c28f0f6e51b4a3794758e46102485e87730dfe19f433f94610da60a14a2791ed00f20b642b69471816e008c098546d851e1edc33e867f28da1b342d1946f942a3b82a36d46908120a3ca36946f28e22854a39c6611cc551c6a37840900f204e4a349461050e2e343308b6ea8df102403c8139051e381450a8ee128c20a1c7398ead069a2e32a36c6810cfa11a43db867f0d0608e4369946d1da639cc770868718d151b633f867d0f6e1b4c2d09463079205b4a338c629a0f19f433f8d070d623412a35ce510cba3ac2a34c723081242f414787b70cfa19fc12085c7040601ec03c86d328c5519e3b387730cfe1a042ca946589fa1202a31d4630f7a1efc75654639d6a1f047704a15942a19f433f8ca90d623282577c67d0cfe2bbc3588ae8942b19f433f86b70d76327a147c28f03262852a28c3d519c31ba42ee4a158e465114a288ce11429518633e8683050208e2670c6ff0cfa19fc36891b119c1517e14082d8a8bb45dc2a7545b8cfa19fc93854599cb2152472e54579bd219847024a158e460a3ca2294510ece1bfc3e887cf142a01f4033806f276e3572a2ac11f08a237faa29c5290bb1285614794510ece51143e8840924461c8c3e7819328aa19f4a2986830472101c37f851d276e48e416c8325142a515c6ae4a158cfe005c00c8a1b13f2285450481990d5e060472454578ece1dd4218921aa8ab26944d09220a8a7284c5089220a8a3102439190bca89f19f4340846923da44d2a26c67d0d02158423450bd80d601d407780f52179512e33f86810b06120a147c28f1541512627094478942119a147c28f080e19f433f86cd1956328c60a8cb10d5e203c65c94471c9219340c08c8ca88f1d9c37a81e51005511639187f2a8870df470853cd807a510a9b5c7670eea19fc341839b073a10c412b51c59cee382c1a68eb4a19301ac036820295eb19f433f8af195d62bd43578af0958705cc09c48e78cfa19fc5618ac488b30184473845895872b0c3578ac094fb19f433f8a7d14f61abc53c446d8cfa19fc03480670da10a3e64c828f08d935ee6bd8dc5035e381a6bdc1b3036e36926bac6ff05b242f403a80790502080c7314ae195c2397c6e281af033a381ca128e4495c32b846d581a1036636a4a128da495c306dc0d581bd1c5e50946f44a4795be1abc5704241848205dc035820293c33b8c0d09444851f35d414748ab91560c52147c193051d0cbe0f483a0851f0cbc14784090e4627846bd8a0f148d35ee506867d0cfe01d485e91b11926325464b8b530d5e10747674a4793c20a3c1978a0d0dfe1dd433f86830e46291c6ae90c904ae35ea864c7670fa20cbc147877504f635ee9b589e29abb05ec03f8cef85063572523ca0d0ece19fc34192370fa60a1c910825713c719fc64a8b5317ba10741218e7e93c30cbc20487670eea19f433f872313c60c6c8d89223243628344f049e38dea1bfc33e82d9228e0c0a4f0c7670cfa19fc18e922123621f42197c4090ece1bfc33e867f0d061c8c0c98d75065e33bc11c82d92362291a197cd75065e064c14787fb080e10241f6867f0e4610e46bd864b0772278485e80f513c648826bac1930e461fcc6b1c0ef276d0cbe391867f03260cbc21886f52192146a677c1930dfe1c8c677831b1abb09fc16c4a478fa2488c5078d5c865f19fc0c9868109021c8c3f987fb080e10243b38773087207ac6bd83b9065e48dc2ca86570c3a291c527c0ef0a29291e33e868304721bfca1a82d8865f101c3fd81e503da07ac21c8193051e1c8c3f9840907da1dcc3ba867f238a0cbc6b181190c8e16dc31384e713c2278c91d49e1949e26c44f08d75148d35ee20387fb03d610e40c987670eea19fc3418cef1af547163b387750cfe1a0c03c817b1af7095c1ce49e394a226cc4f18a491aeb1e648784d638cae186c2e541938ece12a48e2418f8326063c8be4d5d8cfa1a0c1c683b90472357418e8a0d2441357637a86ff05b20c1401d80e32441352e13f823899f3057413393cc99df1d9c3e887230fe61bfc03a828519c30a049db82d896df3944725834d1bd10cbe2b18138851f101c6064241a87a4ec2103c28f04820864197820688db101c6068a9919321c8ca2381810ece1bd433f86830d021fcc677846d100610d421b864d0caa194c5fa825d16de357424382431d0511b667787670cfa19fc3408d751ac6191c325861d0c36121c670846d1a4611447684cef8cfe33bc6bd8d630c8e192c6a5847319f133be33f864d0caa194c677544788121d9c37a87730eea19fc34186810fc2327440181eb03da10d421b81e50caa194c707825d090e38d472094491c72511c0b9807b00da01940398119248245f40588514a88f19fc1e094470506392471b869b0e9e35daa24c37d17b9511e14383c0a88b392477181b3036e382c6e394438212023c8be54418cfa19fca1fc07b00f21b42a1ec07501e203ac85e543b8ac64cfaa1cc931234a0f42a1bc4b30bb550d6254943381ea146a41ac8350b5550c637686f3060d50be38f90eaa85b09e412c542b841208d2a14c34105420f8aa13c697050243aaa12c17522514fae3be93eaa84703c42e3423d84fe08f2a10c1e507d1507e2b684eb0ad54b5e932856ca38f1eac1cd45e7a38e17ec96b45e18cf225ea29fc7770bc2))) (q (q (ReplayFast.packedGroup 6 0x1c0449185b0975f1f0c1a68baea72f0ebc9e788bc822f045c9cb551981065462a8fc7c30b5d437638e90dcaa3b19b4101551b80f201d4101551981ae02a2a8bc2050489545626d80b6aa27007c00c8175094e01faa88c18b01514e2624d9388a91703bca4542df86ee1edc1d742d585aa1bcc16f550f82824f0c23c539f8a9210ec9cf88e308ad54362f18628aa171a8c36a550983465402a83c4a508d1285650a81f6aa0b110424c8464aa0709ec1cc5501810a02a28f0c15723c204faa7fc28700fd53f629885e8a9f704f41d894f9918a218aa7bc7af100553d604194f381ae030aa78c17b225553be43b8200a9db023407180b687230e441c48778a9d704249bb54e980964e9aa73c019003e01fa1a2c20d0689539600b801d00fd538e039807507120d641e054e1894e03cc28a54df92c6250435054dd801202a2a6dc04b08764a0a1adc35b0471536614386d2a9af0d9c93253c582ba4f12049c3670b1d024604880930e055356253816f0b0e172aa69c035040221dc43c88511066001c09146158fda1852a68c2ed018150ae13a942aa93f0b9c06051c1806a527a546ca8d238229e2a67c43b0d3611daa66c6210fed532e0719118a3b300ec075807e89f713ec2828702999710249d04cc1888611aa41eccc1107a47643018607197d3306660883c954f332c55394cb0c22183455554cb954e2af43098cbe954f17fc2fb85fb154d532607d81a70a964f5aa63c577027d531615780aa977f01cc03d851a857f09945df42b7856e1b7c15f48318092123c34d883129872244124537782ea4dda87ec07721f953061308205044152fe143827f0d2552f629785b70ad9001646d8701000a11d2884c0f5221152ee04580c092db25b4778819f1df9090639182410fe95276a4e81b5033e36a2a5cc2d705ba03b405b54b78aee38aa9e5c0dd279552d664986af192952ce2bb8c76a96302548be4a47948e2b72a57c3b728ed52b6027805126e552ae60694a988362f72a53d48d1cd23a8c1a78df6a94b158ca4954a39bd2058472e4d258d6e3492a44c15501f204f264fc7670eea075c0e883a0977f0de41d54bbd8d6e327a5ddc67d0cfe2eec5df86b7177947dea4491f71ced52860b2815d1c09527e38088550245527671d819d1b69526e01f803b05b9355637f87750cfa1a0c16d82d7279a3552a4cc0dd292f0214053536f8cfa1a0c9b7549582ea158c2e84d5586de08e26a8c67d0cfe35546a88d4ea92705a40838132a923060460a548f82e2080a5e4c1d906152f165e48bc4a91b52346fd83491bd552361a5834d1cd5522e27380b6a6b30f0c9ac83c6a91309b41338e649a1300e401b8e6e95c72b8c0d8819f1bcd2b8e6fd819b1c752ac6a3a8ae2955f2ac43588aae9a0f341c6845487806a00e46ff547fa8fe36d40d78dfaa8ff06c4a3f548586d251daa41c049008a374aa40c08d01a551fe0da8da4a8fb51f474f82631d1151f613882671cf1512e24e944aa8f739640cd8e3ea8f338042bb8de4a8d3252c46683d4a8ab12a4938543d80ea01cc1e453b79d123a7c1738de2a3cf01ec03e83c895df19f45774d3182ae0574712828f1c0934a60b88138998b34a43578d309987332466286b11985432609f91e70b5535d633387f297eb042409b4af58d5e32aa577caf515de1aec54d4ae78d6e1aec5734bc98d5e2f22147c169051d2a1e42280c08317062c0fc4a15a79e21d2147c1070261090612087230cca1fca120c4090cfa19fc391828f0f6e28549db824128aa43247288e63150e1b4c25587c11cb92a1e9db94550e4610241478a15048243247318e51080e1d9c3ba806700de01d403c827b050a39346ba943d279a04e40988e2f0046041c05b8e11073a18641be8bf517a20604543543da76e1c8c204828f142a0904a2a90c91cc651845b78b92a1931edc33e867f0d064324a1e820300f601e40b882390da647145c95455942a0a3c6b7c67d0cfe51a2120d3b7142a0a3c3db84090cfa19fc391824128ee392ca3c8e6328aa35bc3438e590942513aa2ad3b70e461024120828f0f6e51e47318a1528a951e633e867f050e1b4c03d83c8a8ab19f4a2a54778cfa1a0c6a554758cfa19fc56f86b115b951a6a2a8d6f0d7635daa2ac6b10d6e35c29dbd455142a0a3c3db84090cfa19fc3918a99141a283c6498c950d622784a3a8dc7217a4edc03d807d094e51a2a3ac1af033a382c724943b0b1e518aa2ac28f0f6e19f433f945509521b4aa2ad4770e461fcc39186ff0812518414282d900f201f414787b70cfa2854a27947509ce2a646498b9318ce04e4a2a8c42a8ef1c8ca3b87f293c730344f18c9ca8ef1c8c37f840928c219fc33e828f0f6e12ac369828505b201e42e8828700ea2854203943b0c4a186c05b8c8515322e4c606808f030238e4719834d1bcd285614787b70cfa19fc3668723142a1fcaa39c4ff090144d63438e5899df055c09f48e391c6218250aca1519de129c3918409217a44d250accef094e0a3c3db84090cfa1a0c2e8933f00f205ec11c8a15238a51be40b8b96a8db012c0238e22a8d717cc6324cef851e1edc2048cef00f601f425494698792518a677d4690e46102485e828f0f6e1dcca36947528de51cc3e1947719de15a489ac6250a3933be37f8723226a18942718cef28d551dea3987c30f6e1dcca3b91350c4a) (ReplayFast.packedGroup 6 0x57860858136aafb0cf4abe5203805600b490151838862460aaefc82110c1577687095ceabb71534aecc90f11b9575e33c8733129557560c090772ba746ac1e955d18a6e1de2ae7c5f509a91176016845d2b150cfe19f802eab9b132446495cb8bba1ba41e9526f8efe49baae4c74709861c0a9f5c45127d5571e0478198a0ef0604ac94fe5a0ee06bc7f25451924e43d4a2855c5889a046c2a955c3822e0662437d59310de071aae0c8d710c556feab79592ab7b09e418055bb919656e62ee86e512c9227629181812b62564a34fc79f12c90bbe177889d0d3d49be33c879324dd089e19b8226ab6f148c39782910fbe1c2cac995a30eb21d84ad855b58e7a1eb435355b38b3a153aad8c7df125624c44b291a50dce0f5aac9c5f52b2556be25985dcab4717d425895a2844f0a5411355ad8536093c10855ab807e00ec16a44658d2e11943495289a5824a24232c4a508c956a63b0894aab4f029438c82baab4b01e4039831eab4745acac950439fa6410c0d18f42ab433fa47ab81af20f5567e38c894aab3b0a0c18f559b837606f483d5599852e0cd420183e8a56b100c95a55978966177a6cdcd9b1b27362c3588d92ab2b1aec6cb55938a46563625885dcaa7320e449c40ed81da02eaa63d53907d14876a63958d03664872a99c6c30f4e1a9a212c4252a65563eac79060aaff10acabf5591a05206a4796558f9e82067482046958d864a7434986950932110438e8464a43b56340d39028a433486490e81b3036e3bfaac6cfa103423ed2a63d0691fb6066c823447d80a611f401754bf84f2095aa13d16b0bb94c6e077952ca33f44e4181830b04fa56328c6c285064d460e3d9931a9b131adc6c44af980ee467a224c4490a81089657c8bca828f561c0c8818d0676101c202871b0cfa1f9c90d930f028e00b42a0918d04a208928afc0a521ad1b56a1386d521d5051e38d958b0082540c33e8779022e460c22187030a82051c1cc942b298e457a0a3c71b2a0652fc11a83c922be051ca6383a0aa07562c03e84a5046a1a4a4a7c70d0575089619d921b0cfa4c3c4a78539007e50ac0178399074208940b683c8a4df1f742918962929f1a4c34b84a5129e49bca81558d81ce0c9aac5c697284e08d2ac4c9450d41561e19d842707d5561614e842b07d51bae25886eb1296469449689888e9b225c4a5874d0575560e41485daab03023c05c50ed866a560408490ed26da0dbaac0c33527da08dc03c827f02660dbaabfc29d228155f614d824d0421089e11382108a1f1444287546985221cd43ef9468aaf70a2c91855798e2219dc10d828b07f6253444990d8a82b0a5ca0a53a3a1964e8cabac49f08fd498625885fb24c155963ed8739052210744a588cd125a0f5c3b185dca8230c3c145941105754676391919ca7eb0cb41f793f49a4b1aec69249e38872278aa6fc67929bd534e0ae94d28003011c000531f8fce4c7a36bc2850dad536e24594daa72f05649cb483184ce20c26aac6ef1aa950162ac9404a7b3057c9ec41138ed6044a2e6c6050b9948fe3f3923ea487014c92150d78962435aab0c4952ac9478608091e0a73f12349cf549f8116527a363c7a10d8d4b1e2ff92c6a32b148c8ca52798f1249e2aaec3312ae900160ad8004aa771254ab0550b82be55728e1c04f238513a627384e8a98b037ca6254cf8926533aa63c27b2a154f8e0ad94c69a63059469842078cee081a9e4c15d27914e0e06b9382a78312349e053db82b64f6a9e9c26727a54ea613593e2a6d30a1c9d45343901e4d0a9a4c3ef26914d162f893688cf70ff49a2443f8cf610fa4bdc73312f5448e2549122aa4f1014a9d54e1897e549a1adc27f06b5535633494d4a93319cca70534d84c24d3285ec6ef21794fae38393eaa74b0674a4c5379876e4e922f0c7330bc14d2e06b9378a65b18449964a8784fa4d2a4b4c15512d10bde13b82f692ab1f7c4aa4951807a254249bc283126d0c6606d8319150e228aa65c08d29954fc613a93f0a903038ca40544d89465132a0dc72128354a6e24c929aa29b08248a651498932452289cc03f227155de3a380d1061555d6146841b079d552619c9548aae706042ed557188121fd2ab7d1ab07a955b628c87fcaad71ecc35551b3850646ca2d6c173271d16a62d4805d0b594d9e07780ba8abf12a493741418abe1de2002c57702020502000d367000a00044308140aad3011c0ad8832aacf43ac11b421f84ce1a1c102821ea6ab03ec0b081a726a95596139956382ce20caab0c1670f8616caaafc0ed2a591b5e9dc90dd0dad55761a68128aab703cc101555981de139c9c3555790ee07daaaac6732a99554e142955181ea0c9aaa7c8a910f52af6a918ad5157a180c56d554d81e6171a884c2852211026604c80970e05552e0ba938eaa930cdc01751c382d6470a95bc7e7256d551e37486e327fd55163a284371005550e25784cea5a34a1419592d0aa831da43e9430989361202180c3090df60c02178c72f05e154fe36193a2aa7b1c6c3fc553ba28254e637987f8aa6f202c6bf44e98fca13a4047919b012154d61148210aa670cec93155318d0219f4234552f87e20f42a96c08f2231548ea9185ed0be617c4564552b95aa343ca94c6111ac1549e0588299013554960e785e8aa47548c57285f7157d548e2ff85f91a414e560aa9394aa43)) (q (ReplayFast.packedGroup 6 0x360a824c72b0e6e33d27f0c4a929b13f7e027804d03dd1aa687595050d5114de29b92e09e9b090c46588b707093abe2fc963a83fb25fc4bc8965124e4b7a0fdc1fb00ae07f26bed5891231234646883d699c325548e6921092ef0c0413d926a927712a428a49338f6e20446be42ab83022594ad888cb05550f960c082ab99c20f5a09bc1470f6e150c5ee963d0fc20aac4998a9911c62e4c1e183a9023e04dc1f28c9d083e2d4c323962b0b9231dc3b587750b3a57847f043e58f6e58f415589331532238c5c9811f028e2f7419583a907861dfc2a18977235219141f68c950b9231dc1a986790a42167475788ac826f1edcb1e82ab1532238c5c9811f028e2f741d483c30a860f947ef84071a522fd409b813920da41240118073033a44647a643e58f6e58f415589331532051c5ee854312762e4c1e183a9023e3f7c5fa813706860f9249dd527066a178c1f24933855658f40a38bdd0efe321429188e317260ea41958a990bf2047c49988ad06a60fb41fd919d162d24ce3ee892725be5022155c2ab249524563ef828d11f712bcacf43b58c8e3212155cc0d05560ad63268c848557051c5ee83310a4646a464a926f122a051c5ee87970ca6195463b960518ad08ce15582b51295051e1198c0d084e0ed454c85f90a461dfc0a38c770b3a23ec5c9811f0a9e241c49391af18ae195492548fb84663034b1e88e3880a45043799312828f08cc606963d2c2a2c5c5078a0d076a2a642fc85230f6a22ec5c9811f07f6051c64987130436238c19d85a7255e1762471c77f125a24ac8f8890b115e1a2c2a787c306ad051eb1e8a0d141e08cc60687b506760ed42e987b70a86169c0a3931e9177101445d48378e2620da3e2c96510521b942ee409981320662119c233076a148c3ee8a991726060408f85f907e251a42ec4233846631dc3ca859d076a2a640c087b70a861724b1e877f11c60ed454c85f90666148c3bf8c970e0e1aec47d892d125647c448589330d16153c3e2821302360e8c1b848fb8bf24bba471ca990bf2060463b85230ba60ddc2a18c930e3623ec64e895f125a24ac44b890b122e153c2a691930af61134245843b0d2e4b041098b1707ea0a3486c948911c6115247dc67d06660f2c3f087af27f623ec64b8b17127610cc5a98321061e411249dc1170a82009c0cc4233846624ec925d643193924ee1da8a990bf2060433b87dd0c9e325c62b87072b5e1cb4259892d12960a442198b5284671dfcb1e83b52c860ccc54c8c930466327247dc67d0fc21024b0942338e3617e40c085230fba193c64b8c572b5e1cb4259892d125624c448591a50eca2c5c20482328ecb0fd4146870d2b510ed6b1e8765076a321464b8a9918ee14842ce92391886183c9254765992e202c642864519391546383830f261224ec91844658f6657821dac465192e324c47d853d0a8658f464283b517260cb454c83f1023e1f7c12087230fc21dfc3db87af2bc2191463b85c90a4216743ca8e030eca20e445a890706aa4c342a843b59996102430e83b488cb119447dcc85192e324c29e8c0d141e28343d796410a7e5892232c3cb2c7a324c232840b2215119664b84650a7b202c64e4465962e2a641fa828d0cfa3214b1e8c970e1a1c6c2a193fb0a7a593462184650c1e029410982bd113223ec8bd864918ad593664292392c79592e91e85949f8b086c1fd8fc4ac93262c3fe56478f2a46fa4bdc67912f6315a8dfc77f0a42167441c91beac8b24ac2eb51778a9e45dc2eb56439016325ab1ed63d193559062148c0cac7f24b4af6c4b32bd958f64088c96ac77148c08f877f065a06041f894690bba1ba4372910307a958e637d82daac6f0f945fa8fe8ac6b1094a148256aa070a441ea422b84560dc2a34c32d0efe24ac4988829121622bc8d2854f06a60f543dd86e711b94bb6383894aa513540c9f5807ea4b719e4a34433f867a0cfa1dac3332512496c976802b076a04cab19c7232ae158c61af8778ac5f00fc01e837284630a94381422b846208ac12b47b98cee233446591f112ca1ee4344562d8e221144a09c4b112a6504c496562b832a5612b14c2430d41589e26492deac2f1f7c4649616925f06042fc892e96c71ce45b156258cfa4c3a28cc5192331588e8d585de96c71cdc5b156218106035c05555298a86548ca948abcac3f09dc18f561d8e424c4a757ceaf281144160c09104ac3710d4a7b5619919257fab0bd5ff12c558562039414ac0b1674b025613a5da16b492d55c38132570ab08c1bb1e2d583e22692c08afb04ec2be560d913624c2a04c7972811582e2f691ae8d4b1cf435252f58e46090497a55dfabbe04fab04c71b0d2d4fae020803f0d2d492e3bf845124964faa93cc52324f1581e031802eab671484ad9560588e615eaae2c14d0a76046297ec67925f908ce11986972b8a4bb2b01c7670676109cac38191243606348be45a78f6a48fa2d2c5a50b4e476a869c3310f0a434aad4d5a907a958063c287d90a421a7aaffc6e70ec20f3a869c52121a557f61f583e7066a1052afdc68708a957e62fb92eeabef4774a8c55f583463cdaaf9c4512a8557c614e95ef88560f9aaf6c73b1295434e3d190d2abd70604ad755e980a2014c35555e7848a57964478860a6bf1e5c9af55af8a4656baaf1c4b109a5544604280dd033a544234fc6790d3d) (q (ReplayFast.packedGroup 6 0x185c9168ca70f5a14843178c828c730fb43fb43e59d560f944098147026e150c3f48aa70efe135c19887df19222a5c62083f90c721c543f78c7512fe148486992fd082e46a46444eab87ca0cc43cb84d70efe04dcb158aa5189e0fe485b43e587ca43447558146a1a3205c6454eab8c823aaa1f2c77f0f2e0cc43ef852307ca43442fc81812c4a4bba868d0d11d562a8c3cb85230bea1f7c19887ad026e150c54d922d0c82189a1f2c3ed0a463aac3bf879706621f7c8df85f50f5a49bc75783e520ee0fd420b892b23524bf4955cb95195a58cc58d526f9536442c55151bf826e1e5c3ef90d11d5e0fd45868137189a58cc5c450d1826e2a3a85bc5230fbe060483b92cb2b7d3aae755813709ae1e5c1988c911976313cb1e8b9d2c662a940c0953716453aae09b84d70f2e0cc43ef83ed192232ec62785230bea442c3d68ca68f8b0ea45ce47ad8efe1eb228ac4a70a291eb633b92e108a21c4495546dd902e32d230ec5230bee07f43f786d90dba259449590d0826f18743e283a9068e150c3cb87b706621f7c1bb83c3216e1eb409b85a30ca61724755864d152e31d408f8605237d42de3db87c5068e0ddc1e1861d0752150c3cb87df0ba63abc3d681370b4617b432985c91d5649bc32a892b235e2a423d6c6410c391a963d686a48c3b5814b1d87c507520d1c2a184d70f6e0ddc1e19641026e168c6488cbb154a187432386050b9242dab20d63b09ae584ab1ec7df1d5e2a92b1dc7df0f8a1e5c75784d715491f163e2963b28de04dab1dc6410f8a135c5ce47c58f8a204c0a386412c0958ae4098641028d585e495893112ca469437383d4ac2718d4648560589ae25764088cb48f8b1f14b028137102e32cc09b881724721c8492787f50bd60fb4645877f0f2e0cc43ef85230ca6585c4ae83e5082e10648d48b4f16aa584cae5495d86621f7c54a8a692402232c467896510521b944ae56178ca6148c19887df2a8a19543d6961703021764b12c92b126225948d286e71225585e2918a9515222a74b0596138d3e24aa3e2d60509ae1f1465d923919211f1609b85ed0a461dfc26b879706621f7c65d8aa52c661c843fa818116460fb4146891311961f1446756058c824a4c26b8cba9a8317e43078c4095a735042fc8ad2abd717b43028a96abb7323c2fc8aa2ab5301ecad455cb83024bbaaddc5230a42350aadcc71b27d556ce1fa8b22a57f01dc95f55a980e6145aa9bc28d2b7d48061989200976b329c35d8cb497670a441e74b3197662cc2599cb332c662ed25d9d633176554be14a8254aa0b110423352ff9192132497f4bc983b62f2247dc73711f522964528314a193056c864489d8ad215ac22f889ca60f0604a9752ffa60e177a957c6770e2245b292cc6f909d945b63ef87390522252a6b3c7df051a1c344a543e583020f92689c7e1255d135e26b8805198f202c65943e58fbe1dfc29183e495b349643fe45198a324c3244ec12f00fd1ee6226856e89af135c40592ff153d135e44e910b101620343fa87f70e0a1c8c39085eb192e2c74a66861710165574467882909ae344c562916d198d135eaae880b06621f7c3bf84d715b22ba455985230f71135e3bf955d119e20a4465879706621f7ca9b955d119a23e44058cd31ace114405284d6a8d31d1ca8252c98e8e4bda44ec89d26fe201444e83ed083656a431892c92b52201444e87970c62323c20d8aa3030251a44c9d1a51326233c41485290ffa1b842ef55a9900a22741f6841b0f2e18d4ad492c9a59256c66478181154556a640291a513264c3462f55718d6e1782a82c0d106094fb69168ca0913b202c40693ed192e202c44e95712a0a1c8c8ad8c6caa0b0d1ca825571ab521c8cab8915b171956a61f68b1d191631b4aae91ed119e312454f882922db17f40c0916cab1b56c42ee5589830217f4ac653ed901a22749f6872322ba18d463353ed901620341f693ed0fe2325c3189588a7db203444e915d1622319c3188c5107da106c3cb955d234a264c986489d913a0fb43bf880508361e5c198937f27da323c291961713164c3462f8aa3125e51a631b8c80a55721f43de92aa913b4fb43bf841b0f2e0cc4406880b028e322c9498a9f113a31229f6d3ed101a18c40a347b988a21ee29f6d4690efe0fb420d87970662202c62d8c8b0a464fb2acfd617131556264059239245a316c6508b1d18921cdc33b955d122a2332a34c63528d154de29181812b7149be3bf879706621f7c457896524de148c54b55278dc61ff218bc263062d54161e5840aa8d3203409b53edac2e1cdcb24535f8bf257aa986c7370ff949be3bf833124dd2d9639c873716c94b8633b84512bb54b7e4538314a58305a40a84147828e04dc5ee42ab87f60a2c18795a6826f04dc155842f2495191658b83fb17250aae3cb8137082e1dfc60687df06620aac1f68a992582321429185f9030256c4add95ca8557191460683310fbe1e5c09b84170efe442c649867715324b0464285230bf20aaa960c64d2495253e14883f5014a0c3c1e7882d129d19169258c0d026e105c3bf8c9b153218441fc935f21a6148c63b864519090f962fc95b12b760f92957c74725e914de33f8536a4df0ea41a9c11f07e20d4a8cec33107ad04d600f8134a2831dfcad9413580ca04d2836c2832275360e19a837302124fb2499c9332a6e) (ReplayFast.packedGroup 6 0x52f4323863b0c51246e035842711420cec0a79585123618ec9d8491b80d6005c32880d303dd21c62db87ce8d1b0d9c1e0460d867e43a22aac97112861782293c6c3182114963a08253088a4bd210cc5291282251c264891b2c82196c2bd40a397ca10645ad409f823e594c4c18871038e027c05181c312fe242c4c091f10f0a1c54228860d0d1a4a842aa826d092a0864292852702ca443a502ca03140a01fab2ec80f19714c1e1969306a5770fd495d565ba87a4ec297dd2fb25091fbe38b84010fdd434e20d90d2acb30e640ee839c89ef12ccb20920509ed4bfe0d78f50932714a44c992ff07ae262ca9355978a52565aaf1c49b090555d635685e0a2df1e7c8b752af895e4abc4c747998f321ff27a6c7a11e994ab629192aca57b060495e52ed8cee4bb2369c67f0cfa1b4a2fdc7150bf6578a3abc3f70e2e0a3446789830bfe06043f7875707a920de33b87df051a20da353c0f32761111635586a7088a55d2b2bc281046d0a861a082a107d50d5e4578356acab249c4c385db0bb21b843ad87fca2df1ccc8b756538c261c549425651811e00baae8c7e52ba10f1639984730cf20f1448084f2832f065c5f356438d761ac465446bd8d7a2f82b0fcc09026e2f6235ec1371825113e22786bd0d1158763058abcabbb127c24054ff8cee53fa9d9c71122c618049d955db9832564e1fc8aa4a5031e549404fe581ce0be4b0f4f539fca3d4a611c41d083e2f3a5f5cc2309ae2faaab6c5a3028d54f64a99279125a1ef48f89162a9ff1c4c88e545d895e4aba69ac80b1a694ece87095f292270a344895257a41e17dc92b52dd8a4611442fa8552a17342e484d51658fb61cdc257894b119a263c98283ce9afb04ec11f8d7d0afd440e3ed83312206459292fc807196147ae3ce85188c1b18348b191eb0fdd457e40a8c98a28317dc56b4d338b0e1722697d56d12bd349e396872f16cd34966938d330d6234ba662cd25198943fe6388a930bfe319287dd5db0c2217dc54b4d8f8d6e1abc6c750ed8b7e1f4a872c07b00f21b443eb4f61895e4a62750c953281a1a326fac49d0905370607883269b7b12a4a7f4bb58bfa25ce38c915e927f17fcb20493dac16047c291945c91670cac3c689629163009401481988f8b217c44693b28f63020c06045e58ef2045c2f281988d0b128c020804d01ce46ca317c5b70ad1188e165955e8a9b101c9d04537a2c61144aee44c7814a1c6487f419792ba32ec3428c730c5e065c3e28b9d06562a943bf87f50e461c6c5da8b23127a329a0cbc6230c5e1a146398aa512ba32ec3a68c190f6e0cd40cb90e5189e131c30b8c9d0b4614dcacc83e92b0a192c59180b90c8e0a245ae8c610e3202942e484af22f21cec6e08dbd21f514de3428c730c46257465d874d183218bc2638617193a168c55290e5189e183c19a87971b06084cb21877f08a21a3449f91f1121e25cc2a685550a42046c641836f0a6e0e8c92f8cae898f31cc55290e5189e183c5168a292a7a131c6658ca72b0243b45918451005a02942358f608c4718bc4ae8cbb0fee18bc3428c73154a257465d874d1832188c08d811f173a0cd41b982132216329c3d8868d11651ec66fa89388c471a14317895d19761d3460c8623116231cc6488523154a17e46fa877f120e154cb0e87b091632a944ae8cbb0e9a30645ce83fb2c9d188e3428c731922148c3ee862f0efe257465d874d18321edc1bb8623120e22c46fa83c3173a3a84a044df5924e3244639961d189e564c0be933291631a14317895d19761d3460c83a30f8a0cd41b68213116222ceb0e8c4e916324348f88c730d1a590a311c68518e6148c55285f90c5e1dfc4ae8cbb0a9e154c2d18c9d0c461ec662784512c8518be3428c730efe2a944ae8cbb0e9a30643f387970f6e0ddc1f6840507861f145ce832b023e4b7445688b3121e18bc64887dd0bf2148c41c91410cf219d46fa8c83195e1ec4af0462f87da1a14639874d1832257465d8405173a1dfc55287c506564b74459890f116223e408f840716465944627860f2282320c3218c6122f218bc64e565192ba48e465d468592ba32ec3428ca70e361b748ad8c9cac9b008c03981308efb090c6574685954a257465d874d183259343e28b9d06561df43428bb5127a593e98e8b22927b0fec49e564d92ba32ec3a68c19080a5334b155649814a2c8ab21d10b194d21b6410886d03094ae614e92b8ac8314a48cc563da56a0794acc563b80f6080a3a6c4d70e9a257465d474d89ae1d34b15c6dd193958960c085f3286d1d3626b8aa5026e31cc3ef8621196a18e48f6915b245a313c3828723194e2c8c33b828d2c4a0294466874d096212bc648863118c113562fe84d4a7df437423193eeac4b0a341fa89130302584ab02d1430251580e2b8853308cd57ee07c91c0ab9312c44a5559b8fc24fe2a9bc4932bf5527e0d7959a88bb1c7422e540b8fca57229b4c0db293d4c263cd930c8a6f1f9429b468d8f121a3297ac7e125e94bf637f9602a2c71e248b152d189564da21adc20d06b52ea61d18ba8a5971e1c968526f8962502a8dfc4b10bde134a49ec7132612086c49e43e582ba470209bc3e52c0a04dc1f2c64d07c93d361988f4d240142de2288ca69d570fc41fa8b9d19761eb6b198b22826f0f9409b84d70f2e0cc43ef8cbb189e2a9436e860f028e))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac369565f84ee461ab2ece9b1cea0abc6e2564b9d1a39a41578db2ac7f09ac1378e66ac6f11342b656358ece1f4ab17d18726e5587627184668b1319fc340858909054a8673286871d0147e62b293ea87fb0ff48fc51358ece1dd433f868307360bdc9b950bda26a392a67ec2af1b8d25ce37787f48b8b1ca43968cfc8aeb1f4c3664537ac3a25cc65a867d0dde329c9e487070aea0edc950824116464a4c3f9915b189e185c6398aa5014a14dc648457592e632d4b15824125420ee45168a292c3a15d491b90bd0b8915d665a89732c560904950867d194e1c1cb0e867f24e21f3424f962f048232ec5ce8c1907e61f64552840f1d7a3aec2ba863512f232442ff9284ac5f28a497e45758cfa329c3c5867f195e28a433a863b25fa320c60c879f0aea0cb441c562b973a51dc9e4867d194e19fc591821b28aa39dab0ec973196a19f46538c9d279242dc9be8815076e52bc65d8b9d1cee0904af5c21b164542de33e867f28a925ce65a87670eea19f433f90b70d9a51043e9910f09560e74af58c9d0dde25cc3f9961492e717ac64e85870b9625ccb0ac815197525ce64186ef04822c8c8f6915d154a313c648852912e557ae33e867f0d9a1d9c33487d2abbb09ec8c355c58cfa19fca58c07700ea1b42a35c67f0d02577285bccb50ece19f4377937f0fa21fcc6c4937d19723274a31915b252651346398c4f216e3b5a6c4c67f1b114fae2519530a79319f433f8ca70d5e32ba6cccb5d061e2c8a6c4cd890d761abc6cc4d898cfa19fc6c4537fa1f634d26c4cd891b214df640b965ca68319f434182c7263f09f411b52a19972204465d52898732074c1ce52759cea1a1c76a525f80124f22917c7d3095646c28dac10f2961443e3b3867d0cfe1b3413d90ffa4ea1b4287dc7670fa143a695f8ff5894e146a55ecabd193108961128d368aa30a2c2a84d9789521b4a6c9cafd179a047c69d4d399a7232c440a8d8f1b2d34e640988171b252f1e5e68bc10d622f1a69accbb196a204465c48bb8d5e329a450c0dd02ba06bc0fb4539900a497a23ecd351a71109664c809f901e32c200dc4270ca60d5c00d92fd245e228413c864711760f24212847d2c6a0fb431d809f0a712af60a38d228a7314e4b158abc8a7305f46638b99154232346378c990f1a047c29185f325de24ac498890b10e614e42a74cc7901a3dca499cff51266326245dc3570036109c32987b50676486c45d895d92ba32dc92f8cb892bb331c402895c998f331c65d4ff59fea32dc4048cb89feb4dfc9be4f73828e319a68bc2a30322561a23ec01b0f6a0cec213921b114248bc0a7817b084a06440c6847c96c712c42598c3a957b194c65c4a03894e46d24a3c49b00fd109621388a102e605ec00d922f04f21ed419d921b029e0fac21295c5054611f249ed61d2a462af43028d1689bb051c64c447d8f6a094423e964a86af18ec19d84270c8e006c97e809f09ba585446982972b0e05f40a792d50fce1ed40a2925d06ae1edc2b98629127a251c64d8a99190a2e4c3c38523023e4bbc4958585039e078c4858ff51f7e3dcc2a980d923d1251e213835709ba58549a1493d98e2202463348d3a1f643fa26ec01b25fa027c323863b09ba169e29d8a9328d6319a29dd5eb153217e464245398cc2070a26ec8d3127a109c19d86470f6a486c917801b25fa027c1ab814f25aa50ac31d87e72682169cac38539032214ec017824d04a2251c3f8851f07da194c26e499796a20c3c58a44dd8c4e265c34b84dd0e0619443a44997932e203c64a8b5319262e4c58b828b0d5e15424cbc7db195219e46458b57163a32844cb919905161c4cb1f49978ca2316a4a3d22d0fe61c842c0814f25aa1ed43e786ad0ca2251c4078c6d18b632849d98c48928f1f6c5b18a99190a2e4c58b8c5716a6310c64984b32af124f64698427029e4b5420a491b992e201c64d48d380361ed419d842724364c7a1abc65300364bf404f8c73084e0d5c32988d32c2a32ea469c3570ca6109c450814f25aa0cec0a2801b25fa1ed490d922f0ae60ddc3f383cb2856246c49e8cbb24ba2a942d39341023e561c29c853b032200bc126825116ba32d4190830f1f263f4c7e184230436234c653885f22ea050c968815b1fb124f63298b229237109c0a792d50ca62e72212d5850542095a1abc6530c76327440a8cb48037194c00d8a290063201c50d401b806210949178427114209e400d806d07921014511401b9342109c45087b50676486c9178279123605f4018842507da24f40a792d5007a0104a5e83a31446279cb0a801b1422272c10d878b140617e4977811f06ae24aa49ec6471411006e036806b00361c6c944471f8c0a24f204fc52f268100c6213922f114209e4329806d067600c41e4962f080a28845148805144500c62138947282a0fb4b0a8297007a0104a5e814f25aa006c91788a104f2095c48d817d0c8e1f9c5048a031342279c51190fb0062284438f93ea8063265c018809f0e1e27fc942872512f244b449394371401251e01e8041297a109c0a792d51142191c5048a03134217e4874803d008252f450189a1084e053c96a89e7023e272c1fd833b0c8e28242fc8415128e58da874c03d008252f450189a113ce047c4e583fb13ba01acace801b007e286c1878fdb1fa23f0c3f8821b2b1628424a3c03d0082) (ReplayFast.packedGroup 6 0x387e132837d0489254637a86ff12a2367e1858825060d25466ed8ec5178e020c06b8d9d10922234007867f0d0609747408d9f1c42040407c83811c7e37fc122826504c23a9c4a88e6e9b3f03dc04e804f03be38fc91d80fb007a37fa5e3c67f0d060b841768bc69b3b19fc34180c129a20b845e3c25d1d0125fe06c80e11ba914de13d8d9689071d9c88787d086331ac43578cb0840f1d3c65841978dea1bfc103414b8296065a103c04d00a20c2a0a5d66f0296105c37f8775083230645168a292cf60faa0cbcb5d032e052c20b85370dea1bfc103897f0605081e5e38197acde052c20b81970a6e1d9c37a86ff0482081c60c8419242e2d743e883a509060c0a103c683048219f40a5841711c608ecb3781970a6e1d9c90b83190fa21ab41034d8987023872103ce691cee0de41d28e64829714dc5f3820702962f1e0cb8d35130b1d9c45dc67d0cfe48bc3e848258cfe1a0c13b8258874f22ec02883a6870f0e1c72843a78dea1bfc21591b91175081e29b820702961bd437f83a712fe0c121d3c2070a6e20940f683a6904b052c356882491771dd445d497f874a20960cb937e8efb00f43418681012a042401746a18e121c3c6c643a78dea1bfc18183a51d9d081e1038b5c8297052c29b8241074e101435084391b320c8474946a18efa1a840a583a7080a09041f681970ece19f433f8caf194e2c8c5528c19196a1e841468331079e23344a2917f047e0df441281970dea1bfc1818305299607840f381d71b4e10f40ce8e10904b120c3e8477d8a6e485a350c14b074e065c7528825080a14dc21c81970a6e1a841d2877c8d43065c3b38eb50d4232d23bec2410ece1bd437f867d0cfe1a0cb2b86cd24ee46c43be482584822c8a3bed64b29960c12350c7d11b11120eae2918c874f1a0c120867d04760e9c18c8e6c874f081c1d3842b16b90e9e0a5824108150e9633f868304f609620a5c2072cee1a840a58eb686332e74af58ca68297052c0f58e1e8297052c0cb8ea30a6e1d9c3ba867d0cfe1a0c1be8e7d04b2445c13d836d1d861f445e3414b832e3a8c29b867f0d060d1c1d2814b1cfa096412e82fd2226445c03c827b1bb23a44a538ec3063244a471d431981164f2418c414b832e3a8c1d383470cfa1a0c1be8e1f02961df403c8169047252320a5c347032e3a8c33e867f0d061a04083948d28c208e4761807d0d363aec0a584828efb07740e981e71c76394c6ec80d92976211443a81f702622b8a350c6a10efa09045ce8b2307f62a923becb9d19760ffc55246a1832e14dc3b386ff0eea19f4377867f0d060db41b792170d42595c1208cbb2bb648bc16d46a18a6e485c0cb90fa8af3385c715869b1c4510f671a8e0f06fa38e21c3d4431c99081e29b867f0d060b8412e8207087259e473f42078a6e0b8437f8775087a0fac1c383e90cfe1a0c12e877d1c6a2a942bc8e4d03ae374c0458207064115e60ce8daf05960c8221eca2d145259ea1c3c2e10a6e19fcb3c8824840f19fc65787a10e6a289c515867d194e1a0c29b82e104ba38d46cf81971cf60904acc968f19762e744c0897f130a1e0c1958207074e251445b83871b3a1a840808579087a577a412c67f0a6e1a0c170825d1cfe513c1ed8537242e19fc657868305c2097473c81970ece1f443569211128220946cc968f8cfa329c37e87730482566465d8aa5173a1c3c94285eb0bfe17a4648544f8dfe1dd4341868107d206440c68a2d145200ba9ded3cd00c654b29ddc6611da5065e85b8537032e513c9dd93bd1a6a16fc91b53bd8ece4fac9de9530ad1b01ec03e83c09b33366465a544fac2a4eee0cb944f032e14dc85b876700f601f425193baad0f5a1c72d568b89de4522b44c48f091a3b82a24c67d0d025122b43ce4d0d36398ab42c493092a3b4a346c1730d195a0e33f868328595a0633f86810906190c240567f9da21a1c738567d9ce615246f551ef9b7236fc2a48da4917759ecac246638ece488c1e14197a16e1dcc33e8683032e51dc1b4827f046e090469a961523de48dc63988bb1dae382c2a586631dc522ee33f8caf196a19f445d5615996a585464e566785065542a2cd4591bd1360e1b38ac299fb1524705419799fa360c14190b70a6e1d9c33e867f032e329c6578cb519721abc91b92231d8605ec1b389371c16371cb3e867f195e19f465386af228a599c5524cfda16e14dc3b3867d0dde19fc6538caf196a1abc73b8e9f277e59f464e8815197609043f98b231ac633f2b3ec537032e32e43349236ac5742f47314d83a16e14dc3b386ff0eea1bbc1f68d8306e60f0c911828305ae58ac65a567b831a59ea6c1cd8300ce00f437783ed0fea1bfc3ba959307d20424b3dc19122f9485e0cb8cb89b071bbc1f687f5242e360ab3cc77d16b9485e1f686ff0eea564c1f481090322581a6c1d0b70a6e0fb43ba935902e60f0437787f50ece1bfcac983e91b06485c516913aab273064ac98cba8efb1df45f356778cfe32bab3ac0f1276159ce72786611d3159c660c841917cd59be29b8be6acdb3a143308e4ca41b4834b35c1af033a379ab34c2850da54c7e33e8683263d4dae9d8820302d601e49b555db945a1bfc3ba93cd07d2576ab33c1af1cc559966d58e4f055e392ab03c6830d0201acb0356639c6638dc1578da88693392c72883491ca548369068de8acc3)) (q (ReplayFast.packedGroup 6 0x3fe0098ea7023646e474a826f02be00d433e867f0d061a04a30823b228e08e476b82a71d0201f4a7483151da20b9c24084ff1bb503f643c88c110ee2204428815f006a09ac1a6950b02420ecc1d58007001e03fc07e87970efe20cc10e822110721c4c49c844e824f1d9c76b87d115dd004e4a38e590ce2046c3b980131daa15bc54985471da6197c3348a9880270d3c74a89471cb203843388127002621448e586ff0dde55646dc838f014e002471c82d914c9254613894e8928f073c093434f824e0d3c33881cf1cb119c609381af036636e42d2d5591da90d3e85b8ed7024e046c3ba867d0d0616946dc8a870c4639bc75c8373069e29f22d2c1270b4a037406b8e590cc7072c6ed45a5824e004c8e58663014e020c283c1e31bb50ebe2d29520824f141c0098e3f075e36e40d180fb10a20484093816102aa150c76994d51c41141e00991cb1c7e0ebc6dc81a30ce2141c74a467181be0e3ca4b45078a0e39641a3947701e605dc71f83af1b72068c00991cb0dfe1bbc14183c10ce2035c6ed894704820c9499391fe928f3f9464f4671a92e198e15396668a0f38fc1d78db9034603ec0098851239605749d2894702420a9c1c78eb9068e3a5414180f5216e198a1d7ce3f01f60ebc00988510ce23964a3d815d02420d1ca3b8e6f17fa141c136895097fb2ff43598ed726fe365a5fec0ef00763b4cb428591091a3b5c0b68ed1050e44921d7c049075e5a0c740467181de004c42893b10ce619c476993551da9251e07d801310a206940908347069e51dc737450781de38fc07d801310a23964a3d815d02420d1ca3b8e6f069e3ae42838e95050642dc1658663863e198c993840a8a0f39640ae8e3f006a038441988490a0e376ca5d82e705d23a04762838d2d05141e01d811b0ee61dd43418681009a023401781e902310e3e33e8683054e0abc9b68e6e8027217400989472d05004e00982e11d020e3c710815517fa00d40248d97105e035407c85071b3a36e406f8e9505060c92283c85d094e126c7348ed28027141c6dc838f1b2e3884740888b11d63674253849b09523b4c7688ed70aee4f4c34d801308f136761c78e2110ba03e43b387750eda19fc6ce8ed328ce490c734d3e31da136761c78e2110ba046c3b9817b12d215cc33485cb1ac615ba6cbc67f0d0212242c886b31dae123ca328ed08d670a1c3e68d968b2312243b387750eda19fc769848d28ce39a2283c8470a0e34246ed45078a0e07b476245079d020e3c710885d070252221c7c5911d8a0e3c6dc850727750e3e3598e95050605b41c7811b0eea19f43418a87126e447a283c8470a0e342606b87b08d6716447628d0901c21aca684ce8104c616447628049006a3674684882e9b3b19f433f848926fe49c476b4d0982ba1ace0e98e588a0f16447628e810a0e3a5417393ba8b2305b41c78e81082e16445e382e51bb63a5407386b302960a0c17084172b3a0f0495a8c228d671d9c37a88028b233a042838e95071e19f433f859128aa3b5a2c8c88b108e1a049c481e91da2376c9e980db00163672283c38f02da0a0c1e38767216e4efc07a923729ce161c0a8438f9d021acc1c7815d03aa39621c7c38f1d8a0ddc44580350cfa1a0c5fe8ea31dae4dfc335910f040a39bc01f947704fe08dc1b292b51d72141c6ed80db01ae3422283c04f0cfe1a048da8e3f079a304434d8ed10a0e16442434ea3871e3b141bb888b1d4639bc102910fa7ca07a46ed4ea3850e52bc6cb4d099b722a1c74a4bfd84ce254685b8ed68d670ddc42e86b2928f0e4c1bb86b3a9123882335c04904ce20ba1d7c049008e3a041c98e20848b376c4a887b127320482001c003048a0ddc1be83af1c4109167518244875f074c0e88ec5178e376a122c3a3047e1d9c3ba81dd0fa24a245f141dd8cfa19fc25491b080070994024867d0d0645fc01e86b303ba3a8c3358bfd1cb203c40b89113128e0ebc71088bd1186216c4448245000608143808e6f04fa2a1c6dc80d71bb601343be8a0300fe38fc769849b000a3b425fec1dd0cd63a8c3598265009219f434183b1117a230c4448245000608143808e6f01ba2a1c6dc4947a2fe05a402781dd0cd63a8c01e826501e2444c1d79109117a3b5c44482450496081434d8e6f1da209f44a3466b82a6058c0b38e591da619ac8a241dd8d6645fc01e826500921bf437f867d0d060df41bc8e211d8a013c083917d221e079c0ee809b1cb2376c71f8a8702c64f24a5d8d09259d1ace8bf83a3047e1d9c33e867f1d4648bc710937306fa521c76b87d117fa1acc5ff54878912513e33e867f236148be01e804f02d24dfc8848ed6a2ff0e8c33e867f237245fc1be8e21245e12249bf91b11dad48be1d191b922fe0df471083791d8a48bc72c93c91bfe39bc1a6815f290e099402487011186510e75183b2a79303649ddc1e71bb54dfe2449685091e1624768522f874646e4887917ea3731dd49a0836f26dd45fe6ff815f04ca39bc102834d048a222445e83aaa2270d1c9b78e6f069a37fc102828f0262388407b837d02b2387caf2813c9d473a8c3db966909561f04769510f86fa0de471081d31d893ade16794ca9d471efc76b4e799c7e53ac9dd4e39a90a51dc6ff8347035e05740904951813a25440f28e389cd3490c7684e3981ee38fc07d81011bfe388401e804f2475) (q (ReplayFast.packedGroup 6 0x63c2f4434f82ea049e25385ce813f049c04f81db1d8a07646ed80031bfe05c40a586f50dfe451474a8307101a202c1748b76813f049c64c809f0295049e326809d87560d3c3fd80031bfe1d9c37a86ef1006076c72c8127013a1fa43fa87f30c4a524c6c18e211d4e055c07f844f0cc23b4c0ba84a70ca6172a227c767193220643e98995287623041a383b2813b000c6ff834f0ece1bd440181db1cb20eac33e867f013a113c7698661193248dc3e9819324e1027609380031bfe0d3c3b386f51006076c72c83ab013a1bf43778ed5093e13b423895230cbe512c2db8ed10b4a17fc0d08a53279a38fa2d2c34f0cfe2b7c56684730caa2ae2241c65f03721fb45724127813a120c0018dff069e1d9c37a880303b639641d586ef04821fd43f986270ac63b4c2d28661024d16961a787670dea200c0018dff06ce10bc205449f8ee63b542b49522890718ac21f8ed487571edc1a7809d000637fc2d2849f1dae1ef43df94751da63a9c25383ab292a120c76a449f8ece1bd440187b70ee619f433f85d51da61f0475394d9050e127c76893511c421654a5945d58006198c6ff45a58f6e0d3c0018dff0b4a3b5c2ea8ed30cc705d425586530b9d17563db867d0cfe1f047f08ea68b4b204c04e80031bfe1ef43df8ed31d4e0eac2278ed50be62a8a1a7c67d0cfe052c1a787b70d9a3b5c4068d6e8a8f041c8be44838cfa19fc2f985ff1af21ac46b9443fa68a120c21f45078cfa19fc5574497894e5252241c5f30bfa337a238cc990be217cc57d443fa68a2b942f78ab6884b013c08381df24750d3e0a5842502960d3c54c880f153d0d3e0018dff0ece0d3c76b90fb0f9e0eac04e80031bfe10fc76a844f8ac618a221fc67d0cfe17cc2ff8d791ae61abc6bf43ab8dde1fcc3fa85631b050e3e9a1891a869f02740018dff0cfa19fc236834f1da612ac96886d123623a9c241825f05023a547408e6f040a0e3c6ed82e7075638840ef81d5294a38fc72c81a11da90eae0ac837d1c3e0ec444788c2871f000c6ff877d1c7e05fc0f48e2102b20df4a7d434f8ece19f433f8597048b51543e9409d800637fc04e8ed5048a18a42b18ed3069e39643308c84848b2a5c04e8ed5190a091472c834f800608846ff4245848209146dc82df89ce4d9a122c0031bfe067473c422182e2556a04ec245013a292456a85eb000637fc37e87730dde54a46b08d0f0c2615a46688175044213b204ec5eb0dfa1bbc12282df013a13b417c834b95b6181c55542f98c12182c66b4221a79a38fc07781a104410b7e6dc85eb0ee6091449e8569000637fc0ba80ef0cbe088215fc6ef0fe5091637785eb0fe508861018e58843b01343be421780263b420e6c7bd1dad049e3e98c98802719fc34095e2800f16acab685b08007001c001947b002636e472c81b30b49000e33680031d2a076c76280131b7203ac37a86ff0cfe1a0c101936b00f205ac12c8e211d020c0c1c091de8027001c0d181af1c7e39640e68013000e000c0d18e3f035e39640938e811d2a3a9c3b386f50dfe1dd4762830307320b940f3c3791681049e3b386f50dfe1dd433f8683039a072c0e4830707360972001c00700263a9c33f8683024e36e40d781bd1cb23b5407880031d0209dc12c866726d5049e0098ea70cfe1a0c09380031d0209dc10b8258824f001c72c947b0362188c75c40fb8d061a0401d9650804309dc17c9186800f004c753815f02361dd433f80ff000e38fc07d8021068e0dc409091b9109e3a5442281271bb64f641bb911726d23a02093c0071c7e03ec0098ea702be00841a3812110ae231408d877506e203fc33f93d906ee445c74082bf06fa3b140f38e208043001c71f80fb00263a9c0af80210242214443b81271cb2087474a80e103ed087600980071c7e03ec753815f0042048442b88c501fe510a093c0131d4e049c0018e81104a085e0ea9134824f087473780071c7e03ec0098ea702be0084090885510823a5410b8db9055e049a10bce95043a39bc07980071c7e03ec0098ea702be00840908857118a215442780ff023600d437a87730cfa19fc1228a63133a29ec53c936729964464110821709ce376c04084e910363b542b780db14ea12d453987010baa151c238843f092d091610e8e6f000e38fc07d80131d4e057c010812110ae231442a888501fe19fc1538223269a3a0453d82211dae14dc16f83a48443004c753815f0d620eca10ec0071c7e03ec0098ea702be00840908857118a03fca308ed70f7e0eca093c08501be029a010c0071c7e004c75380ff02be046c01a87670ee61dd43b6867d0cfe1a0c340834d069639bc75c803f237208e4a3080210476451c1678e9500fa3b5c1538e811b72037c0249497107e20cca74937f1da251cc920400780263a9c0038347069a39bca308126800f001c72c821d1b7208840098ea702be1d9c3ba81e31bb607340e4839b1d8a2f1c122421d800e3964079801302361dd410e837122420dba110c0d70cc508760038e5901e6046c3b995591daa15bca968a730482151c5408ed30c0619cc53b4007800e0364283400780263a9c0af800703ed03fe33e867f04be09cc76b84a90da1001e0098ea702be046c01a8da10cea19f433f887710f221ec42888c1115203f473791b91d2a09bc07f834702420ecc00387b70f7e20cc76b8489226d) (ReplayFast.packedGroup 6 0x12c2d98e4b04d2154c72885d5850e44ea2d9c36b28c116c610b84a1289e16946d58e4f01be19f43408467099654c42a191f90d6637a4728812f02be02bc41f885302520d1ca308b6e8b4b19f434182a72cae5992212c7bf1961072e34186810395074627f914883970134046802f0ee61dd40e881cb0231072633f8bc5177503266b78c988003000c00080c9084a000c0e484a12a61164617394188393000c0e48773289215ac07986730ee6171c2b541c98006085c05e80410b22013c08381c92475164600184ef23f219fc8a487730ece1654a2486f50dfa19b40e785e90cae127e0ed8802884b19fc277914900821d9c3b9867d0d02396c2509449042e54c42338dab0a86132c01980d72a3220fc42991d3093e47e472e848d084a38442ca85772ad2056c568825f0b5e1ae43db86d31cc5109605e8424893f150c3b386f50dfa1dcc6f4856b272a19a4708858703be17a432b81eb1005032600080c9000619f434084a1042e119c2658123270636ea091c67f01fd03260008003093e169433e86810942119c2659383042e371c0648db1039e048a0b5c1552bf5048e06d84a12a62150c10b80411b52048c6d3935b1092214c42f8590824736a4045827101b6123c0798045017a013c8e1816b247603dc0838da52382057c6d9912b04fe36bc6d682e7040a03149e988911099032610b84a12a62150c05e8041039e36a404580c900ae030c424885310be16446d3804f247625840838db302be3692064c21701920b84b2f8daf05da076c6db40c9894254c42a18217017a01046d4808b01922124429885f0b22369c027923b01ee041c0918da48b4b12942d280d701b6085ca278db08b4b19f434084a508ce132c2d2883f1092546410b944f1b62031c17082e72bba36ba2d2c67d0d02129423384cb2706217c42986810cfa541c2a18217039e36a42c881d51b4d16469ca81011b4a4f8c8fc8dbe8abf1b3493887d28aa71234ab1449f8cfa1a04250821708ce36ac265938287270e4cb4144879dbe15dc71344718a42154a235c7730cfa1a042358467094615aa22fc7ed1ca500060018001073e085c7178dab0356512472f439f800651241cf40a78ee61d9c2ca8edb014e3b7a1cfc67d0d021284079846708be05e41cf445f8cda556a07fc0ff2291113e10b8002875f1d9c37a88030cad0e7e020877300f601e40329531113a1dcc22f856b02e2539c09842178cfa1a04250961c821f013c08780fa825f19f434084a12892119c72f84e3025d000600080030cfa1a04250944908ce138c0e781cd9bd2397c097c1bd1b5503fe328911a8003000400140a79dc6389c3de85771aa1000608480a70ace47e433e867f0d02128423384e300024524265854301fe01143b3867d0cfe19643368e5d1b56397c72d803301ae07042468e53012639443e981670f821b342d98e63124609cc38040ff8a86011433e8683039e39746d58e5f1cb6020c06b81c1091a394c0498e5102ce03fc03c8169025e08e47088e4b2c6a15dc1cf86d31246547c73140ff839e024c7288167091a00cc2a1912903be0dac7088e4b0aee09ac1cf8833124620fc2d794c50f6e1f0c72786d71cc5000633e86810942119c2718109014e159c8fc84ef09fa19440e787671cba36ac72f8e5b0066020c06b81c11ca6024c728800102d251047088e630faa15dc3e18d508003024c7288167091a011433f86832252077c1b58e111c9615dc1358833000221241bb837d018a3934170825c814f54c403d8132813b4e040534003800619a404e4003839a1dcc2b48ed5013a000c6ff86fd0dde03fc0848e3f0bd2085c0d08e591aea234a10bced3039a1dcc2b480031bfe524c710821701fe042471f80f70b2202741d7866d1cb1085e2b98577042d0ebe0ad809d0cb219fc09f91e110ca03844928e950b621edc891844e81ff07343b98569000637fca4985911c423b4c76a809d0cb21bf49ea81331cb201eca3380131da215dc07f8e3f0bd204040d08acb219217d42fb8aa925262b4a07fced3039a1dcc2b480031bfe524c710813300f6519c0098ed10aee05cc75380ff27aa39642c8815b008e3b5404e8659043a11c46ed8abb135a03641d7444f95de3b5a0e6c6650139064e3b38773009e014c2ca409f809a4b6a04ec0031bfe19fc340809d0ba6113c0e685e31c7e027c72c81710326192c0ec81d5090e376c7108ed1011604040c3886b10be4f8c7698563093d064e323809c813f027432380031bfe064c710828f0abe027c083816925f205420c9c55f1da6059404e81cd0bc638fc22785d303265a04768857726ea0204042948b1b71064e0c9809e8abf02740e680031bfe05d42b18647093f129c2e541cd9daa073472c865f000637fc04e87730dfa17a4227803d0d061a044d990f6889f027437e8773089e3b542f484712a4a3962238c0031bfe06e40db8eb91b72024c9e68ea7009e0144a568e211d020df44fb444f813e02740018dff0ece178c71f844f26ee088472c819f1d72535c3e9444f813a178c71f80031bfe008ca458db9033a088472c41cd813a063e37e87732a49027e04f8e59031e32640018dff0cbe198476a84971da5063e0018dff013a191c0c78ed3039a1f0475341cd800637fc04e8647031e3b4c33f855f03990eae273862c831f00f437e877302ea173c2e480690ac6)))) (q (q (ReplayFast.packedGroup 6 0x3a7a288c67d0cfe03d42888e9f1d361974523414d8006010425095310cfa1a0423383a5113a1624000827902ca113c33f8923127200cc41881d1109e053407fc0ff23b920c6000844f0cfa1a0400184a108ce09e41d280410b12248c49c80332a6222740b2877d0ce62584419883f029916261d2877300061284a98856b009e007ca568841290a16220a6c3a506ee000413c81650cfa1a0400184a108ce132c22780410cfe248c49c88310152446c0409467029a45f244ec7730ad619f4341825f23ee51f4a428239226a013c07a889c906300cc05495190016378c6e988311bb926563b9867d0d0626524b0c3a506ee000413c81650cfa1a0400184a108ce132c3b995310ad6113c0208683009a03a4491893901ba25844cac25f23ee227411c49238ece265230ac3a506ee000413c81650cfa1a0400184a108ce132c3b995310ad6113c02087670cfe038440c8615009a03a40e8877d124619cc4b08939132b48843ea4961843a00cc4198823107e02a40408009010a151c9e78e0e92470e9433f80030c2a07443be8773094254c42b5821d10320004070827902ca19f434084670996113c02089231272251c02589b71376270c3588edc928f00cc33e910710660a9c157883f2272540471946158ee6000c25095310ad60e9440c800101c209e40b2867d0d02119c265844f008218544278923127203fc426493995de371a491c7670faa0eec48f48c18cfa19fc2848a46909f19f433f8045136e26ec6f186af137d2136019867d1066441c41f82a7055e546489c8dd0903309c4134826f1cee521475a40ff800619fc07f877c8c2b0004070830d074a09e40b2867d0d02000c25084670996113ca3e94830aea00cc30a8e891ba61254afb46158002113c33e8681000612842338279074a15d40199483061a51f40708165099618546f18de1092a19748ed4615806619fca8c82e7107e20ec41988450efa5a2c9a545758dfe1bd418683050cfa19fc6e38da31b5e0b9c5358a6d0d5e29ba1d2c0030cfa1d9c33f884f0ae909e633e86810006128423384cb0ee654c42b5844f000236fc06e8923107e20ec460884504f2513c74c86151bbe206406e83a51d0a0b9c3d846158006128413c87732a6215ac33e868108ce132c2278dbf00023b7c02680e9043a390c42681530c2a0a1c867484d8002197ca88481980061284a278e990a6e3a14131800106ee213c30a884c8a6f14dc427963484f31dcc00184a12a6215ac33e868108ce132c2278dbf0002037449191cb024600cc77082790efa4d5c74288190cd5248e0549519010a377c10e8e42903336fc37f86ef0cfe34c430a8367290a0b7475e8e730566299a13cc44f1b7e048c3be8ee11db2012c00080dd006619f434080030942119c26587732a6215ac02080511246377c074821d0042390c74c808504e202a440c883f051e09e444e492381ba00cc33f86832a3220fc41d884504f2095c17087b084f3097c13c861529d1048e0918002923f1bd437f867f0d0609e412b825922560e3407a929e92372b048a08aec911f223c46cce450336381a447c1a10366379a435cedf0366381241ac67f1c8638cc707803704da011c41a85730aee446c720485790ae06840cf8ebe8a8f013c2a348579c8a06e471d484f894a516a426c67d0cfe516c75683b10f6e1b3236bd54f0629162600080d90cfe000c250946722361df436b946d2a62150c10b85a50b12371c6df8dc51b4e36ec6d6865d0aee09b441a45898006085c2d2800101b219f434084a108ce132c0419519107e20ec41988450b120b8406048439b4636fc6e28da71b76087432e8577025e36a2420c67f00061284a33911b0efa51b433e868108ce132c3b995310ad6150c10b800100821a0ca4285a50d720134074802f2276020412f82831032206e07080dd1b61206636b91db105e472c05487c19b7e19746e2477dad123b6424a8edc8daf05940ab8e248d731694a368de31bbe37846e88da31b9a377424a81650cba09b406e8577106919ce02580491d0519c62438eda8cc7347c4088d208c2b05942d8c1631d59169601b80331b59162612f918723ed154e68e86b11a350bf63b387750cfe1a0c12b825905fa0e6a212cee1296e3b721cfce7b1b123a920e5c6ff0cfa1bbc341823b03960b6a0e4c67f1776072418c86bb1785081e56986110bee2b2a097c101219102b603282028003000400187730cfa1a041cf8dcf009a1284a24821701d254c42338e5f1b56150c26585531cc602b409782a7040e39742b5865b043a52147178e51035602142d2953a840f04bc73180410ece1bfc37791f91aba39443e891b90f7e081c727412f9cc61d9c33e8683046e4c7c13f8e4f1ca21f443a78424815b154c73184a101d2085c3b387751c9616c48fc8de9025e02b4b3286851ca21f445b783710f7e29fa056d1f91bd219f43408467099654c42a18dab0082162442a8841110a02bc05680df0016393c9d486851ca116266f4804d0dfe1bbc33f93952a163844728858902de3574895968714cd16c62a98e63094254c410b8dab2892397c3b9856b246e087471781ab15dd16969d6891e8aa7085c6d580330cfa1a042508467099654c42a194491cbe03a402687730cfe513c72780df0b4a16c472e856b0cb6087471781ab292e20fc42188d90c2a394c28191491cb6) (ReplayFast.packedGroup 6 0x36940a68e0b0d6637dc0b1825d040221dc8e580af054e0abcb2b8dea829b000c03091f9042e3694000944d1af6048c6f880e108d6132c251804102d637dc0bd891f029a37b40748dcb2a320b9c41d88450f6105ae091800300c247e46f88271042e36940198001289a35ec070846b0996058ca74883f2a32033c6e581e31bcd0536091800300c247e46f882171b4a0004a268d7b0946010437f86ef0cfe05ec8958ded0d3605346e5804d1406357413f8deb055e299a0a6c00300c247e4251817b008244ac6f6869b1b4a0004a268d7b024637c423584cb0dea1bfc33f80bd2a320b9c182883f13ca223403f93d304fe08146f54123800601848fc84a3008203d4a27816b1c160534700812304e6099c6fb94f11bd90536227800300c247e40b58da5289a11ac0a684cb0cfe45240e884ef2706372a091c00102d6000c03091f9031637dc0b1844f1b4a037401984a3289e382c091814d0096123c8ed418b8002113c001806123f205ac6d280dd0066128ca26846b289e382c07a814d0996010434291b31b96013c02180532a323794700883f02ae4e9a0b5c1230006018425191f9089e513c9f580010eea19fc0b580dd01b2371c6d181d100421a146dd8daf23720dc46d9869b1b5a0d345db85bf039105ae0a6816b00020574091818a82d7048c0018061289a47e4235844f029a19fc13c816b074a36ec4609148874b09e40b5800100060184a2691f908d6053426593eb0a860c64a8c8061000619fc1d281d103c639021d2d44b1bb909e60018061094651348fc846b089e513c0a684cb27d6150c0008dc70632546472481e31bc505ae025800102ba00d40018061289a47e4235844f01ea053426593eb0a86128c020848f04f205ac41791c110a2002409480a9068e369c9b7804f1b5a46cca858db284f3000c030844f01ea128c020827304da099c13c8db329e236ba13cc00300c2128ca2691f908d6513c0a684cb000254649e582a7263e47dc0108dd08247113c0018061289a47e423584cb27d6150c000825d0736371406e81231db60e9413c8e44874b00040018061289a113c1cd8dc501ba128c8fc846b289e3b8c12e815d006a053426593eb0a86123c1d28de12a3220fc8e5885329d219ac9ca82731d0e389c1c98eb0874b000c030944d0946113ca27839b1dc6371412e93eb0a860004020804d004246d47438cf91c4d0e6e32f80008633037413cd3c52656033a12ec00300c251348fc80010cbe381a0a6c00300c251348fc80011af60534311825d1c0e06e46fd425d80060184a268001036606c475f414d80060184a2691f9111e0002030c0032892018207fc67d0d0651f454391f6819f0674a8040c58ce60e4ca3640618002000c3b9844f094254c42b580cf018a1f040db819d036a391475f809301fe033c00080c503e607d43b98003094254c42b585430cfe00cc0db819d1dbe3b8c7588e45092a1f0c139821d1bc20114041956100c21c044248925118653cc2d783b309de0d1c8a4828f0ce10316067877300061284a98856b0a860004062803301ba06dc0ce81b51dbe391475f8165043a024c6f08eb1008a03fc77184950f8609cc8dd40ff8002033c0db877300061284a98856b033a391410e8de1010606d475f80931d62037433e868108ce132ca2785370b663a6c743963f1cea0b9c15788a529890316067877300061284a98856b0a861a042278001008219fc3418dbf1b8a05940d081b91b5236d410e81090126368c6d9804501b20534a2785370b6603fc6d88daf0b4a58fc033807905ce00bc8948081068e07e43db91bb0766123445e8dbb108a452427780c483f319f433f86cc829b36cc6df87670cfa19fc6e387d5092a1f0c13991bb14ba0c6452c40ffac6a1b4a067c0030942033c33e87670cfe157a067c14d04f219f434080030942119c22780010cfe1a0c067807501ea03a4288825903f215d2067c14d000209e40b2867d0d02000c250846709961dcca98856b089e1d9c33f86830736206c1d282592d06097c3ea89391062033ca33911b0efa51b44a3821d1099033e000844f0cfa1a0400184a108ce09e43b3814d074a5a0c3ea89390cfe445c2d2868304b2097c12e839b1036059426587732a6215ac02085470102033c054884f01fd0e961cd82790ee6000c25095310ad6150c22780010ece19fc0fc8dc71b6215d449c8495009a02f40e887d5108644ec1de828e83f351f4000844f103609e40b2867d0d02000c250846709961dcca98856b0a86010433f8683006607e4a33911b0efa19cc417910723960a9c0549519010202141d2917d025a042411d9662874b19f43418067009a08dc35c439b829a09e4227867d0cfe20941d2804f00a6064c4de89b9135e15e421285770d6a0e6c6dd43a5829a20943b98003094254c42b5867d0d02119c22780410ece26541cd893920da1f521cdc14d104a000413c81650cfa1a0400184a108ce132c3b995310ad6150c227867f006603740fc946722361df4339882f220e472c15380a92a324c7c04286b9043a3914724865d106907e600080dd0066059400180410a8e020405491cb10ee07e432e8ee31d0e1254335414d84f21dcc00184a12a6215ac33e868108ce113c00080410ece1dd433f8683074a18542c48511124624e406e814d10620bdc13b913b00fe05a41cd483195de)) (q (ReplayFast.packedGroup 6 0x19fc3368dcf1c9e396c0ee8021087615dcb438479199e35344748451123a16aa094c1291b76512c00981698936519a094c0031b5604a40ec8da2825304a46d380031b56035406d8db10cda05a410181dd1b8e36943b3877500f605dc0bc9467237236cc1b887d51b7e2ebc6d6416981b636c40018dab0cda15dca118dbe8253000c6d5817101aa5472001c05b01aa000406e80d9000604a46d181dd0042371c6d781891b7610ec34d81691b4e078c6d48101039211e49e18cee839306246dd85771b7e140c3348ff482d304a406e80d903d2368a094c683000619f454380d900021d9c33f81dd0252378c6e88687031637740b481c91bbe07ec028882505ee0ddc0f883930faa375c0e887c319f611cc0a78d4e83e3377c6ee81f1000237349cf8dcb279a07ba0fdc0d9025207246ef818b1bba000400181dd1bc61a0c33e8a871ba21a1c3b3867f1ba61a6c0fd87cf1b0907ee0ee87bd1bc507466ef8de30ece19f433f87d51bae1f0c6c241c981b204a40c58ddd0002000c0ee8de30d0619f45438dd10d0e00ec06a867f094e07446e681c91ba61a6c52b91b3226a375c1be8bfa83a3129c00080d90252062c6ee843b000607746f186830cfa2a1c6e886870076016c06a804f02de46cc03f8dd704ee374c34d81d111ca115c2a194d483a3081402d80591122221c479824929820ea435f416980020364094818b1bba10ec00181dd1bc61a0c33e8a871ba21a1c01d805b01aa13bc0e8804f02d2129ca6a816f0a8601fc22b827711be374c47494ce82d300ec0948683000619f454380d91ba2062c0e8804f09de377400081dd1bc61a1c02d80d5089a1dcc3ba8ddf03f608046e98277072601fc6eb81691752372a100c00108761a1ca6788eb11022384a608457068e150c2a491011b9507ee01d81290d06000c33e8a8701b237440c581d1021e13bc6ee800103ba378c34386ff0eea19fc28681fb072624dc6e98dd907d2533c34d88eb18222204a6083ef043d07ee06c81291bbe000400181dd1bc61a0c33e8a871ba21a1c3b387d51bae03243e181f515d5074627780d91bba000400181dd1bc61a1c3b387730cfa37340e884a70a1a377c2ca85771a8a07d456741d181b23734000843b000607746f1868700b6035433e867f03a2377ca33857708ea353452188eb0d3623846e98457104a09dc2a4913500fe05cc6e541d181b2373400086870006016406a867d0cfe07246e994cf0d3623bc52b889123664e146eb41c980a220948d9913480c3015c02d8060831713f40c2418989fe0612094c1e30251060e000844d2cfe1a6c950414d8f3a0cc44c94129809a00ec046917d000600840ee86830cfa2a1c02a80d50eea04a428180d305c20bd40c1818503d203dc00086fd0ee619fc7078e131c2e388c2bc948b040a10ec9e98c110bd2053444541858cfe1a041844183800604a40ee81e91c55053600080390cfa19fc1028687103a060c6b24129811a0354094850301a50186030813e825710ec23a41298d06000c33e8a87011a013401d917d01ee1dcc3ba813b0232522c094802100b20b8417d818510c604ac4488e351c660534a8b418581ee000c010804d00ae0354677813d0ae6004c0c2838106fa3b1c75293e3050605cc5018ec8830b03dc73f8e8306f64f8c73d8e850506544a095c1a100060bec170808d016a013401d917d01ee0084341867d150e016c02c800110c6217442d889110d2238443a812b029a39fc73e83cd03f606240c285ef0bda0034229414d8d0619f4543803b00b203541c0837d1cda3a941028283216e05cc123807f1d9e126c34d8ec68257235c448814d025639b4a8b8e7e829b39f4a8b8e6a82570f3421041298006008402b805901aa39d474382050a06034c17082fb1d960e04091d5e70279018643088db08e9000e070897f10360234001948b1d35000e4bf850301c2000400185451d32129c06a86690a35000e070881b12fe01342f58003007602348be8001089a1bf43b980610ade15a49e6812b0bd253b426584a70076023402b805b01aa000437a86ff0a0619a4a2580d31d2e07b4181843b1d26247c2298e8d075e237c1bd857310b6050a030c0e1103625fc0268a93036606846f893cd1c6d000e0f48e188003000c000812300c2085c40d40618252000c030944d000247e40a6844f1b8a35ec0c5815d021904a61cd8128831700040018061289a47e443b818b042e35ea0c5c00300c24fac2a1814d000221449e2944d23f211ac265818b272a085c6d481df1b4d04a6000814d02ba00d4091800300c251348fc846b09964fac2a18217103635ec09481c903a221dc43c818b1b6225446dd41d18002000c03091f9289a085c6bd8123103605340ae8200839304a40018061289a47e423593eb0cfe452488d85090b6e0322094c001000601848fc944d042e35ec091881b029a05740e881c929de0004001806123f251346bd8123103605340ae846b09964fac2a18851031604a46d98347069a51846d641c98002000c03091f9289a085c6bd8123103605340ae846b09964fac2a181c883a30004001806123f2513410b8d7b0246206c0a6815d08d6132c9f585430d6607266e394ef0317472c428925f015105aea258edc829b0184a25800300c247e470080010246000c03091f91be20384a26846b099619f434182171af6) (q (ReplayFast.packedGroup 6 0x1b4035806f00e246a488a409d8e8a4c62041c08301ae02743d841838cee2534449923082530a4c391949a81f7014402787770ed20e82064c6d703fd02d624c9504813f06341a1958480b70b9c18a405982ae285202bd1d103ed01562ad87788027137455f400f9a720322002c01300060014708800f000211343b9805509ce4cdc120862b0c5a02d402d4055800a004c0018e1101aa171c0028e270026000c7088001089a1dcc37785690fe605e2009c00303e20016002866d000a03542e3800f013e4d9c27394cb0026016406a91190dea13a4000844d0ee61bbc2b487f3017d004e007809f26ce139c26580d52232008ca968055000a015c000844d0ee619f43418a8703ba44d441285c70ad205a49ea8013030607ec21e8ea91d6253246fb409f800a03542e3809f04820154002800f000211343b387730eea19f4341856902d2004c07d81791dbe3b6c2438129150e07741b687d51dc634a40e88d0682530014120809f000211343b9856902f203ec02a800f025201620bcc6fd0ee6549405f41298dde1bfc16b803b0eea08841b781ca81f7027c000844d0ee615a41208005001e0b2c0c780bf1d36036c0ec8de0817f24f4a91952a813f0904002800f09ce18ac04f80b58c96526204fc241001e139c3168773000a0004226805b844215b202ac00501aa01549d840599d36036c6f040558cda001600180fb1c5e040409487e9001e015c02d805901aa00043b9877500aa007c0118119016e4464a4584cb1cbe027c72780db1b9e062472d843b017e02d425481790baa39441c38005279e0b8445e88df29020ec422985090c06051a002c003001e04a407d8e2f020201543b987750232035401191190fd2027c72780db1b9e02fc725801f016a05e472682050002062472d843b054e02dc265805700b639441c38e1f279e224443f88df10c64d342298005068e150c99f8e5c816b000c000844d2c5602d20bcc4a904f644ec17e40bf8046522c72f82cf08bd02d60008003001e1dcc37e8023291617a472f844d0cfa02d4308860b0bfe34446ad86690ad102d672f87e9000211343b9867d12362b5c2b485f10cd22b7204fc7730dfa008ca4585e91cbe38bc000844d0dfe1dd433e8683150e077405a962b1ca60fa40d6891b025a2a3202ac0031c5e003c33e8683013e373c06d808b1c9e2a1c0ee8e4b017e062c02a40bf8d06027c33f82f703dd015600080031cb610ec731805500b200e47269687040a005440e88f11116533c05f824681f7003c0018001089a19f433f868302f203ec04f805100a6373c06d8e4f150e0774b15968714ad05e6001800f0cfa1a0c08481e31b9e036c7278a870002556472f8de90a9611343b9856f0cfa188c0ee8e532c5606fc5604129801e0354094952d0482000c000844d0ee61dd433e95591cbe05e40848de90ade152c0c28d2b159206fc72982cf2c561acc1b88b6f175505e6001867f01f6027c034805100a6297c6e7968701b6513c7274129801e000c000844d0cfa1bbc3418179013e373c06d8e4f150e0774b15812904824d9c27387f2825307740c5812882f3000c00780d50dfa1dcc01191192916090472f85e902f2234a0c2c0011cba05a42a280131a1615dc72d41798ee61bf400780230eea0464a4585e90006397c06a91190482007c7178001089a1d9c33e85430ad204b4a89818502f20b3ca4291471ca60e741c381ad151105e606a800f016e132c88c81010006015c02d8001089a05e41658e4f01b6373c0c48e5b0876114c46f962b0d6609ec1c393ce830b19f45768d690be619a46b94179894e035401d80030dfe25f472981dd236606b4731834914f904a633e867f0d06361c0f782f72d0d027e01d86830d02027a007c129001e037c06b8dd500060764727400f830a05a400981790252035c00180d50002113433e867f03ba07240078377104a4ec47088dcf1cba398c72696871cb60e042bb8e571a9a42f40f09485241a2b42007c1c902f204a406b800301aa003c01093b11b9d003e0e481dd030a05a400981790006015c02d805901aa00040eb93b11cba3934b438e5b087615dc23c950f11de003ca6141d78252035c0018e1103b237320e4c1dd030a05a4009812901ae000c3b3867f226a1f5441281c9042e075c7128e2b1c3a15e410042178ece1f54728867f1cba398cb4382018f862ffa0ebd135104a1d9c0ee87d502d2004c33f946317fe2fc49ab857703b237720e4d135104a1d9c0ee87d502d2004c1c381d728c608040e4837d1d0615dc63f42018cfe15e465541fb8ece1f540fd81c883af44d44128dd703ae0e7a0fdc001089a19f41be8e831d124a842bb87c31a9d05a63b3877302d216520e8c0010cfa59f42a4956d1c1651e43438d4e83933ab41be8e8483071dcc000844d0ada1d9c3ea867d0cfe060cb3e81d126ae072477041838eea0dc433e867f17da2fbc5c181832389074600085492ada51e45f841c98d0e2fea0c2c0d502f2171c253812901be035c00180d50002113433e867f1b9e393c026818903ba00847269687030a46cc01f962b14a906167318e110ece19fc72891350fa20df43df8bfe82f319a43b3877302f2165431b818482f304a40018013039207440bc81f18cda38420e8c66d1cb90726000844d0dfa1bbc33284ec82f3196406f80d70006015c02d80010cfa) (ReplayFast.packedGroup 6 0x456a445c7311a791c4620f8710910f0b9c7b5487f851a262243cd0e121a921c63b183d490df1e6c28c435586aa484c15e46d782b20dec36b94f9224d21a63cf84730e6612cc294890309e5214e21f82f91ac1005e00b891e909f005c50143a7802e0e9a426c0172cf5183600b860c867f005c19f4843802e4bf2287c0170a1d210600b95489077005c8d94835802e4422418c01713c114fe00b853e905b005c975481d802e4aca40dc01724791f0e00b923e8f83005c92047bf802e48ea3dcc017244112ee00b84ba8647005c19147b1802e4492017c017005d01fe00b807e8f071ce4342477d8ed61f4a388c2430e210ac615882ad1dcd1d96b2b87d68e2b1dcc3dc80008e271e0c8ac4711a2de45c498446eb8cee1e2c195896284af1d1439e82568dbb005c25391a68daf056409e461d8fb218722bcc72f0af11afe3ee92ac82f317ac0bc405b81b6016a02cc10100b1198e0a3866288fb14e423e45258f66149235cc79b13251ade38895f28d6b051c5f546858f3634ba33dc5ed2c5919ae1fc8eaa892b181424a439f8ede0e7a31bc7e725710be62f982f8888b1be422246318f124b7230ac4191e9917a640686dc86a71e341a945d5a80a3302126c745049904ae245812a8b6703ac9d845af8e56349a235c52f08d516ae0b981750fad16963c492e08b131f7c3b245798e1a50422bac7d9259507f63ee81fc8adf1f74ad1455f8bfa21ba2a3c5f92b950d4e19683528a6f1f7475745118fba57b2286c7812811142601c94da89fb1c2caa142c98592557a274cbcd1b262cec57e8fc51b2110f621e840107fe2c0a19ec7a925e10cbe00b84630a6a0c8c25d80b109d9093619e843505360934197830a89bb0edc5cb43578f3a2f843cd8c7d0f220d5c65844998dd21b9c3ee8523255a591224ac78d2671123e89e8054890f14bc2db856a88eb152c07c815527ad11ae029804f0b6e1ea42ca446792a650348b1445fa49a48144b8445782ea158ca4a82710f52172a138c17504e10b9607082e525be0b9413187c4865f1ebc197410d86660432229c0171b79113e9c09620821b1ed4978405582ea01549c740fd82be03740d780fd021910f633d8a70885b04f4ae0842087df1ed40a7859487631e5439684730d6e1a744a184f2875f03443a3842b24fd033e06e80ce874b00d40198ef2873f05d42ad938e873754fc94e4387895e1cb4279434d84ca0df41d894f902850d263d4887085731c34145830f05710d0e00b8771235a464217ec2532aee149217dc0270056066217bc725053202c416c42f5806e4cc2138c563271d092600b824884bb005c07a8249a21246cc3e840718e8254fca99942b0d2901ae37686fb05b9005e00b8a2900d601c432a82478c82146a0e8c28b07ea569c416920083971bb44014183861e55ea094c81525c902760d7819b1e3501be3f98723081501b6121916e80831f74375403f8e26060a00bc017143500f6259916b2c1500c620e80198522441200bc01713ba00c400c8a2280773f4c7a181af20c50066407880b00760064b198a21141a272c94981cb23fa27fc4fc89f518462684198894e8077005c035806f06490066407880b00da01ac01d803f00de01c404e80190e4656ac8c082d907da288450689f90512268413892930fe6107450289ff0c2e57545044019ab72203c4058031007a01044ec80191392275413892930e0e1e2c4e88999139e047c307845104923f5430b874f24de274a04ed5b900d600f401f8071061e027452589ed04363f0c28e91ed025228ea04ed5b9007a00fc04e8a5b13e6086c7e181d1146e47b412e8a4083a300fc01d8f3b014a270204ed5b9007601041389293013a091c10d89eb133607444f44247807a00ec4f889b5147e28c408f80a51df1027601e803b007e010479d90951f86027405282471369027604e8a2e848f114405289aa84071e1492b41c98656085a094c11f136102764d3811f13d100664ed95b913ad005e0e4809d007a006400b804105ee56e45088203139604a4b198723143626844fc89e70fe6203c08f8a0d2526185c4ff8a090332114417d420385ee027410189ff25260bd2101c2fd0406091c4fa42fd85ee56e450881c907da268441383f513ce482c4fc424783920bdcadc8a11048e47f417e4203868627e414681c905ee56e4508845100021e2433b8247013a1f6c036806b007a00ec020879d2aba440c46685210a4647c447d8a071412458c86a8a010f521ab44f386312ba21f4410189a106b23d4a1a1c1c905ee56e450881cb05fb279c41389a085f706047d442f785f602720e4c1c9013a0bdc17dc03114450bde123809d04e20bd650d880f141909e62948bb484e31884463425d823e2702124c03d007e01041248451213e3fbc10d811f1331092601e803b13ae26d4052811f1e09091e5108a1b1016027210fc04724a5085e33b91d4813b0274514864103c201b401e804100e2194c2e7856d0ed25512102cfbd1e6a068c81942018e2a49820fdc7770ad9027604e81e1145107c6a1c85d883c31e94aa241d79f7e57d481a41d188a202947a241cb880a482a04ec09d1451063e77e8fb9033a3e9204ec09d031e0726036806b00de01c4502418f944227e4219813713e9062681985491f3906162399160813b28a49978a29013a10b414e81848253101c09441858e8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x403253cc15702ca3e5a53acb17061e2d4a539c815162d29be077851c8daf040436b4379882e0de41808b4094db23cc5ae4a6b8f5e0ccc1cc4a6386f64e5a52ecf35035240ca52dc3630ef1296652c90a704d2426252cc26b04de425a030c43b00c1295629187c492db063c0da896c94a72fdc20f8b76949700b4ac542e78e9e400214fc1a503523bca0c7d207031d044e22580632c62210434b809b29621bec14f811282470b9c091434d9f6e3ecc0ac834c948f055c0aa8fb494873fec7ca81a31e1d2906aaa86410f4a1a9c3e94429878210a42054a3f8422206a51dc6470c4d28de54a924d152d28c6b208a2f8ca62a52514ca8f0bde2a5a22dc45b005d288e19a8a8a94432a6440a8aa294372a1420c8a68942b205c5624a11953e28365508817153128263a28802940f14a4934964094070e9c31b4a018f1a4c924ffc67f0f664fe2229c4bb225d05de0bb80f308a50d0e3ba83428bef17dcafc915124a9213e026884e8947128c3e5817b0b0a4e742e54097812a025c183468f8d1e0d6c3bc852f088527e633e86972b1600a41069362854b00a401182a489331e6c196849913e9272699f89c8939f1d1c4e749f583020f548d5895e93e73e9c81681af1e4127c608f821b1f9127b68408feb0336414a107c20f04b127ae0c081f093d3057c0b18f8e93cf186c8ae86f129f927960f780d10cad278631085bf280d27760d1819d1f75276e14688c08b2b16dc29787a9051e49742ca865128d5276622694030002480a4ebc04f00a20e5a4eac0a50e1a12c48ab907693a717e44e549d180a209ec03f49cf81a249aa4e5c32d0a460604a2888ac87bb06041f8958307b92726af08ac302721e9c87249c3822e1de4952819893831e643fb4999851a46720e8c30f03a1250e4a18f3320ea06ec7dd4943933206c44a1468b8f121a2a4dfc677135518c6228892d125623e448595cf037618c2159c2b313771a1c58c42b185623e341578eec936f0344a1849ab87ea26aa4dac9b5186a2fe420c8b78936b26d45a3841f17a126d620e841b168526c60c087c4935b5394a73819880fb01f403c85ca93570a3438c80408d831a1c24986c0934f0caca9c49a1839224aa1f3c6f307cd21c646484c9030223ec2ec86e910e12676b2b836c93370cd420294c68e3f1e3438f4999a5fe3f8a4cad379227247ea4c9c7a3048611cc10c916e92ff0edc3e84961852210741e949578ef215a4226800092a34ffc496494f80e60f024a3c7352c51250e7dd81b51dfd157e08f80a50abd24f63ee94269273010449bc7612b7d248e3d291a921fe1f4203dc07b2585247e140828706e1229e196821688f7094c23d48a38b6e16d464c4883852a54d202cc1a100b1110e252844308d1002e06d88a71146220c42289570016030248ec2932a5d1cfe141827f05a915de39f836d066e0952048c0912a29001e0ad848d0aee001a47dc5f32ae523ce6118b4108362d120c3c101030d237e1468d67119a0f4a459cc49061e2d2244cc67d0ef11f168c482bc88cf119c95392788f8724b4498875da34a162239fc33306d9048e13187c510920304004800b02451cc641d95bc88f71cfcab5847b01a210c4185829f05360cfc0178149230518be20e933487a312c42fe85d686af1e7415e88290fb617b429185d70dc21b943fe88b313150af69a1899106ae1ff4371880f057a226446787f30fee1c8c39093ed163a31241e8891b153d0f461f688e50436436454f4357901e0af4467875d0c5e4d0c3fb83d106ae304a33dc7a70d861f421e8c3ed0f860f42317c79d101e2f84407879b18fa4d0c4c8880d101e32c43988ca92a7e432c15e87f30e4202d433d88ef0a5e18ba1ebc33103020f5a1eec18111bd0af69a1880f119e2a7c15e8b1d263a58cc6099307172d0af69a1899107ba23bc4078a9f0c4a31243988ca9123a0fb447d8899119e1c6447980a512361ff447286e3057a084c10d8ca10d8645d248ed3431322203c2f588cf0fea1bcc38287230e42312458e8a9f014a23cc3fe873916ae246c609891d2caa23d48df491d82fa57ba48dc181257523ce1ee88ef101e23ec467879d0f362f8463e8357244e304c9fa84dc91df203c63648df9322233c1e8876311bd23ae3d392a887bb23bc4c883dd101e304c398880f195224745ab83572669239698a8c1287bb0f744078181153d1f0e1f68181176629ba1eec5430cb2174c31488eb0ba617acb2a890711ca23cc32c85430c4e1f9c407880d0fe2101448f891b225a0f746588a1f153e2e5c3d387c3092a31f248dc5230bd62394479880f1235247e4c8880f0e6232a248ec29d0fce148c2a185eb101e19642e986290fe2246c89686269237316c1ab851891f7203c4068cb091e7203c60948ef8ba623ba475c80f11d6150c32c92f291df150c32c86290cb21e6687787f48e631cc43cc48e58bd6148c4c888cf11be0fb4472872b0cb20e3c475d10b0fea1c8433dcca10cf63122472c5eb0a46264446788df07da150c32c85d30ffa1d741eb828d0c52442c40787f50e461c8459b867b164d237e0f883d30eba549a456c907115a1e3408f835327fa153a46bd5d32b5d231e254851c918349340c0956e914b1f74ae4489d806600dc01c80351f923bd42758fc6912312543c685212bb10cbe114832f0ad1223e3d287d28a2f128428b488d8e46) (ReplayFast.packedGroup 6 0xd6420640598c8201620dfc1bf1766069c815405980b209ae87e86551fe9099663885f118c9096e04e920884ab326c62b8c850406319a125c7850c39033e06791cb2aad05463ba87730f8104964b781d7034206dc778411181c229f202ccbbd00b203f68f68abe80b71bb492c40598b82195428d954d0b8617043d28655177a1f8c03a80630d1a016c07e87cd2b8a01640f5811127c246a4401892322660b4486e8ae704120544980823529c20b8a02cc0fd2a9a016c5de868d00c601d43d295450b8607bc20b842f0dba57143e680d500ea1e9430c91ed0fc604942b1805515ba2b5c1948577049602cc510825504b609841fa90612142406482080592155098660b88151819096e9228997061e4b1c5a2425594e62c82125caf102db288455c843e824b03bc8f6818f144103f62e187a5177a1f8c3e880fd03d6200c37686f90dea4f841c585570ab203bc27640fd8fc62ef43d287d1024a553402d868d0caa03f2092c5c30aca158c1a580ef097503f603a81ef0f4a10d4aa282550c3203bc2cb818f08b5016e03a85c30f4a2ef48f687e302da1f34ae2805b03d64f844018923262e43741048a6b081d016e3f187a5177a05b4ae28b430f9a1a3406a806300ea55142e185c10caa18648f68543099607bc4008435085e1044919840f0e4a02cc1a390df0da21b7402d891d27e20b6202dc699054e1e943db87e3088a0b0c02d80fd04c60994130909081fb096c137826b211d016e0aa80fd0496096c02d887b10aa04947db8efb1f4606740fb405b915222149a6909100b63e2a12dd03d20b62b447e6424b876622f445f888923962144092825b06fa4e1412588871f85096e7b696211ded03f60aa80fd1f2a401c7fd8a43155d03f61d988bf1186220445480fd269a405402d8f7881fb400c7c88f0b2026385407e416d8d1a01d432a825b03d605b2346c0750b86213a12dc7a50fa2018c03a954523da1f8c0b68435085e538c346825504b6488c208822729c202cc19187c0977b19045de90fd04912ef65de807a966f2b5459b907a979b586c37a93fa869749741ae805485f30be41a54afb80d201942e7407b894e19a403d85ce95cb204457d881715c92f1e16192a2978b3a6c3a78ee2853f0d9c3e840e7809a039a124c4a70a39039e073824883af0a7c0eb4bc3abfa10425dec5bf17771954289416d8f4a1f443f1880303de1bb437a93df02da4c5c4bf838b081e155c3f94bb3836606e40d08fa486bf0d7c9514bab8262497401191190975180e30185ed191d10fe5d58bb3037210fa5d9cf2d038241a25d5d0ab20c206dc7a044bf975612fc77c81b51fa12eae8308f2d03763ed25a3cb85171a2e0409b8b98897f06bc0d88f40813712fc04d4ad595aa2d1c7ab819d209d2d060d681c11e2d2b560cf81b9168117be2f78ad5036e06cc77c409d975602740ce8ef881a70a8c0694ad59e9206bc7ed44bb8dde1bf4276445b953a2a5c548886915290b8e25d845b05c510fe0da8f48869710fc1a58ad4975f1bfc6cf485394ca0c3c53446138bc618aa17cc2f910a6184c2ff8cd09513069481a4107820e4b024b6c06900ca172a352c37d02450de6176837888ff05d41ca4257808e2a2212ad2910d4a56d423f802d04a90826104825685830b34160429f92de3ebc0ce8f04831f25b40c7829f2c223e725d5c09d1f412ea678e81af1f452e0e0cd819d1e0d2de637686fb0dea58c416c4b6fa41a36acb358da5033636a25a3c1b703423c7a5a1c05506c22b5a5a0c1b51e4d2cde79b81a920692c9e78981af1f312bf672f8e53035a38ba57ac3f107fe305a2f7d0690bde3ed2578c2d515be2b72576c6ef0dfe0b72573c67d0aca2b7434b4adf8dde1bfc16d4add82ea042c9c8805495b72b6c56e8f5903723d9a56ec1b5036e430256dcf3920fa0704846449d8dda58e21e3cadb078e127477981c11f7d2b6e56d81b5036206e47824adbab4206cc0db8efc893b06fca4f8f36878f3cc4a4f8fb882ab0f1c0aa448595ce2bc2168c49d09090b0e16182d095af05d492e45ef837a3cb22e2c72b0b890e662f78c8e85c700bc191844a82a300a410681510f5e0e62154d21f18bd020e15482e301052abe5579143278900d66c795951b0d00ce01a803900663c02544c04b151105560aa8f8f02b23eda22cc459177a328a569c55b07212b2eb1596651631298e00082d51b623a4474f82b31ccd1aee32a948088b31aec57a4049808e01221e3c15d15a50ab606a851c85370ab458c4037806e1a1c2498458809301240228f7a84ef014413b807e82db05b41e3834902a1057e379829b0526559a0aac15f02ba055480343758202298a13ec27d05060dd206bcacb1f0a035c796497f8f5625fa569c16302ae3e52568c15d2c0a07da567c27d05060dc2565c0dd01b23ba20f3cfcb1f9e3f4c56581e6959b28944038a2c84570e7489c86c304552afe55f88119022457a565cfcb05da3dba240c4a5088202d4361848095532aa450748b391662c32564cd350a72202c65b49cd93be0c3c4e649e984de2adc0ac89e8871f0e3cb0a4ac18e8257a255fcc9b102e32da55cd245102a29d20b0c15d02c12ade9718314955f05740fb4a7b80a229ea555c2af015d2aa640a8a24951b0abc58c4a89808a3dfa4ddc2af137529f606d80df1dc929ee420802f04120dca0b0c16102aa)) (q (ReplayFast.packedGroup 6 0x448358fb5148e41944b4849310c2236c02b80d501ae3fd427784ff1245015e83582f50e024154839826706ca451c82c4011923a1d3c7e0908512d221840c388db1f120f0427784ff02564222004c40d00ae02a427284e121d6132c2dd8d630f5222142f585970ae60224057800901aa037406b8ff51df23d1427784ff01f201847a3400981c200247a581af1fb900260ab80470066048477c8fd50926082c3808861028604fc0048011020a040c0fb420b84ce09b41398fcb1f8646f47e741f7892637bc6f9804710664a0c417883f11c202aca9b8455054e3f0c3c491390a9e3f2c4838383107104860ab804712d206bc4308f4509260bd43808f3b04ce09cc79e91bd1e7d03860ab81f710ea22fc42d89691df102be0ab84e10b76358c3d488850066132c2db85970ae603843a780af04163c1c7f88e0d0242011c43a887710f6211442d91cb027e00240558311061e1c04684848b1eea221c7f9420b82ae16dc3d485970ae625a40d7885b1b9221d4090c1ff101e178c2c086530ca21f446488c7318c21de438f8359173902be0ab81f710ea22fc42d8880815316dc51d4089910a0fb444488a301ba082c7c9901f035e1d2c0fb887510ee21148e5885111c20224124851301d213bca7a8f7c8113386c26584e1015202bc80d8009001a021c0448493024200fc22a420b81ba22143a78f9b035e228443a8877108a472c428820b0492144c07484ef29ea3e02105ce2d0996139427080a9015e546437c90eb00120a9c7c0901702420f0427d820b068e08ea02bc40d0f5222142dd857300ae033c6b182231e5a40a47da896910ba21848e5884b11b6230c06a80d7055a3fd427084ef09fe4194491c12b20cd230ea8484cb0492144c07484ef26b63e12111c2230e9e40da111c91d01be230c111491d8e9e3ce2461c74f1e72068c7e042238e9e3ce47e0896910ba21848e5884b2a12525c265830f049234240748f88819f40443a7900480af16ec2068d630ae6015c06a80dd01c2035c7fa851d11463c6c27784ff09c204047a380611e89015e20687a9110a16ec6b182230ae6015c265861c80af015c067815703ee22fe43a887710b6472ca6e813e910b0a7ca1d422384b6088c45f874f1705088e0d7819d0e9e3ec2067c2231112033a02bc8a302ae221402b8f1a910b221445fc74f1e51228e786874f1e2922260ae8f930e9e3e6a443c4ff078122160ab80578202015c09f488192d23c1a42ac10119dd1e1628183c08cc7198c64c473f9ee6326236ac6d50a25116e874864f08b5026e1e093b50136144a1a0c18d06811be606f8aaa8bdb17b452a46cb8dea2eba1cfc15d14f109d63b4839e845f1b2c117420984ea082217ec7b305f90976253825c814f48dc05341b39c1206cc73046dd8c9e0d8a36ac64f0a791ad6327838e8a7b16dc9be853d11451a96329845a8d1b1f84aa5461d8ca2144a2bbcaa110162a922b2cd99101e29d22adc0f30a35128e2c381ee881b194c206449d99321ad455e445ba6fa103e64c8cc715790f7e3f3819107c20f7c4268a3f27d110363288513249e0e3a115c431066608ac8fd43c181d23fd2168c7e1080e0b440cc43998fce4b9a18dc7e707be21343bc431592d2061e42e88612396212cb10830f1a11022e0458186836706cc0cd8e4683af0c7418d807e837f075c0df83151f7e067c7d74315976606b47ce41bf83ae06fc0d88a8883af075c7dc8bb31fd1075e0df907b0336413a005c00b062906860d0819f0372391a0d0cec1034238f20dec8311cc504960eb812507323c5c0de8f9c873306ac0d38ef286c72a941adc80f153108be11793d0869704240cc42e789561b54366422385ce3fe2037c06f081d04468db822281af044406b423da1fa3fd2114c66f0a2501ae7978ee51e121a94795405b975206740cd8efa80b3016402d817500d60e541148641069d08a62df85c1045101ae02d806b0cd20d3a035c05b00b205d4035839482db26743e8406b80b20794035407b87ea0fe4590406b80f601ac2e0805b0ab615942df87a500b253ac3f191a910061bb437a87450fe61de45a1823d2362073c0b6423d8d961a5c1b192a280f701640f2807a81fb0da411e407b80b61e943e887e302ea200c37a834a80d7016402d81e500d61f342e087a50fc646a440186ed0df62b9c49191b128bd01ae2ad85650f4a1f8ca1787d1012601ac401807b290a2bb203dc73f0ab605d43bc8ad306ba0f02035c73f0dea01ac3bc83692725016e320805b00f603f42e4407b80f6016e320805a85875184135d4a714e1016e253805b045319549da405b84d60b0c3e68229094e1e9402c87e30b2e19540f281cf0c9a5514289851b286a4eac8d48803124647b4ae2846321ba016c2ab93e9254658c41cc845a85871e943e882292cce01643f1865503ca073caa28513100647b41ad82c314420e6655c84be85870f7c161435b8dea128c3bc855700b508a61ad87cd094e01643d287e30caa0794289851b286a4eac8d48803124647b403195c5093a25d486e90df0452045c1718191081d0d6e253805903be1e943e8865503ca144ca1993ab10064924392849d0df60b64104836506b60e8491143458df61bb416c8b7906890e2e1cc8c4c86f32f545ed886917bd079e0f381af1dd23d0c79f83791e790d060c88341005d0b4612081168587) (q (ReplayFast.packedGroup 6 0x39a30cc39f02c23ef2303d41d06760faa301c7732c6e00021f5c81d07d517a6b01856a88b3116465096431961179656f8a5b05a916963ba877312ad08d613f8234850b5544b3382850fa9168e636859918f9161652589f88b0742e484d8a8d1ea115a607d87b88a7b31442cc8c528a631eac9fc41f7a6fa07da282c0f5118d13963e4877889af262c984434b811e0d2a0a6c1810299130e79881ab205512f64058d1485831da42b44271858209c223cc4bd0986144a236c5310ad5116e0779386888b1e9c222444b8de60c1221ec6611dbd103629487c48803203c63e43df96222c642288b0c87b328a430485f318810f063ef88a6875b0c6c63185a318fd0e969a3934916050e5e4078b9687170fc45c54383a962231a1afcc7d101e320a1abc7ab2b350d363fb838e868b14842d2431b8b421664637431583ca1862188cc9b1532100458b42f799362a641ff8b92841b0efc10642f5887a2a8c59083fb173501ee17a807b160e100460b42f5951629941fb8aa284db09b4360402f852a00ba173c92926190b0632d865f20f10ab68e7814d17c909c685f866120f509963ce8bd8845308a454c4257993630341f98b92806f000401b85091ce1083e1078cb084972f743a68c0c847732c461b874d180108ae6098181191508a664285ff1935088e90b8c0b17b6135c646420f8d7a31b20fbc5e91961079e1c585f10c0e31020c3c60304c9044e000849309163b72073c129196502be32380af0ca6052c07382410b6e00242cb8113080a0e9c421832103cd044e05786530296039c12085b70012102c089897f030d044e329814b0eea19f433f85b70f5216ec3e686d104f647240c340e78012325c05786532686052a057c1f70b7a1ea42dd80e70226508c3f385810b0e02bc2c241558a4645da089c653022504ae20d8be0822704ac089864702a907de32981f6841b0ef403f420b829e4b520fbc6470256044c2db80090b2e0554202801b03cf31b46458a9f192e2e5c5f0871f06ae316c20f917316ad05562db87a90fc2552c00481552c6604140c3cc6d1826322c54f8c970a762f8420d810282ab16dc3d4800907da01bc2f58c6d1826322c54f89cb172d04ae0048cb4820b1ea40a7810482431c6c9fb41138012044a08ccc13083a2d5a089d30b2c2904161db897f04564b52081c5231361022686d862e80c31b7c9424057865a092a004c009094e50cc3278009094e50cc9dc805703ba1d9c37e838f04820224b33806081c30a4402040af87320f640f7409b8e82570a035d4ab1939015e00484a728664ee425c805701121f8428082c12aa2019c25391ed00d61742044c6cf1a264ca2035c7a90b7a0972030d1ed0fa2174202bc009094e1ad4a194009801201ac20680570112018422d4089894e1d9c2de80170fa1015e206800900d6129c6b187670112015caaa85870136090432986f50dfe02bc181830507b610c49b283c081371dcc3ba811916de1b7425386ff0a36026cb0340af829619f433f880f0aca52d474f4057881a015c55f4089910a5252035c40d00121d9c3b98775288211b4ae284ab00fe0224120806b29d6247c18d840a80d7002425595c52882103433f92d113a21bd4044858726e611b403f86ff00d650ec20293ab0f0a193c182814b101e278a044c40d00125134377867f00ae0b9a035c4ab08da1d9c3b68d630f0a0542004d5550011018655f853d0c4a193c114400981121a942c3800880b723ccb388a6c809b03a412440098b6e1ea4206805b001216043238399011e18a49cd87e10bc9002620685b7147600243e6840d00b653ac0aa85b70f521edc25586ad0bd60fb42b984cb09ca1364270804d01ae16042c186530c8e19440f2950d07324eac28d87e1022e1614ae18199004a0204030806b200a3cb482f8fb520ce41947c2906312d210ec245837b10c6217443088c52396238442583ad015611542a88d0880d7095c06b803302aa01ac8a786a306ee44fc3a4840b05c20a9c0578143019f217443091cb109602ac0608ee4815f402c803900904de452a030c0d702aa1ea42b980cf015e0184070914f0d460ddc89f87490286102c170885d10c20a9c8e5884b0156030477440e1872e0c040f340cf81ae05543d48573015e01ac8a786a306ee44fca58874908161a5c17082a7019e03840a1885d10c2472c42580ab01823baa070cf95035e3c3a035c39706020d142b240619e1a06bc7c9404d878212ac2de850b13a213942db87a9009a004442785050fc2191c14083df2b85016e00484ab081a358c30e840d0f5216dc0048061015e096c3e681550f6e12ac2f585730996191c31487e10fe2136427085810b06194c32887850b0a112c9d5851b01ae07bc1ec806301c258c41af820d04725384361860d041e016c7c1806b1fed016e12d8155019e016a070c06307b2112c3f087a90d2e1b44070856508720bdc30640e18fc2432c3a092f50226102a067c26f0f6e0fb4b18835f041a2f1c11c82a70d861d2417089e90192203c6398c1913963242057c65306c502a6474847880c309c4346806080d701ac18a834c80af16dc008400981521b5420680a90012015a054c00908b50226329853c80c31f9431440578c4a2afa004d5550011004632386288013161c20687a9110a16ec2b98009019e358c05484cb09ca138487583a5008e) (ReplayFast.packedGroup 6 0x660fe80190cc507f664d80190a7e326440881fc8033303400c81e100e1006612b853f00e2191425f86550402006225fc09725f1095e25f853f00e21e94aa28c9b04ae3034642822917262d4c19681812222540a29fc64d00e112fe55f8c96895b1cbc3948b7480e301c454c43558f4615d2038c07119390536259916b2c8105266a48d612b2e33da07dc4632b1501c60a68071071e1014abf84bf01f64ccc47187f718ee32140be84170bd61a1207dc195266501c664b838f0fb60534395880b19324c7463b8b93162e1e6c1fd80fb190a14a43ea872123da493c63385eb02922f7419583550ffa107c5a98071125659042eb8c57095a280a038cb9318ce1e3434f8217192a01c46494355931a262cb1386be829347b4390931d012e109c19d8843283a1eacaa087cf0292027c2248a030cad052635687ab162e2e4c5a9855119261174361854100520524a5f83a081f70e3c4058c99029a4c7458b8b9318ee1f6c0ca923901f6279c6218c67104e324c33e871b06aa2d4c14e940b0a250d5663388271926047c3c6852117ba0cac05283fb0e1a0a2c1558355112a084c34f8695192914ee213833b1086181c3d5921a81f7109c421941d01f614fa0a6cc0d193a0534419874b029a025c4268c6718ee2c5c29d884b07ea4be43a6484d98ee0e3c3a5814d2c66212e3cd8c67190a2e4c29d818107e20cb43c685889067331c64c477b976e17845d1474b871e48e43258512829b053460646f9a39a45ba36ec5fd25b11626294830512bd12961968781060905360a685c2860b1f7cb0b42fd8302565a13dc5292b1105361c786f9193a0e3c17e806b0b12053404b87f708da48b48f694010baa15ac1b387d70fa61e9c25286d104f646c408387f30de61bb432589e7209205f40f181e5060a218c36e45898bd6186c3a5446d80de1fda0a6cc7717ba053464242fd871e025c3d591ed25f21f3c3e986ad077611b464e87ab0fbe283c63b8b93188632143cd832d096217f40c085291066177c4fa8431125a24ac144828d128a085c58b8c930e460bf43488c950b1225ea236c9e70c36163c23645a58ece16923bbc23f22dd1d5e21791a88d47195467a412782de049a0fecc331abe06040fe40978d46025a100cb5308322f720fecd471afe30cc6af87950ef60fe42ff852903fa2ee410085d919ba20a44c187130eae35c486f8b3483fb14a42ff83f9065a44440fe92fa8bdf140c0f74097812e170e9258c988033315c6428c77181a2d4c25985290031025e3518a99012e32722a6c8d91cbd08f65718e52812f025caaa854d21fa01f411e86570bde0e3c2e1931d064e45cc3bb921d04b61c0627386268bdf08f432b854d21fa0e3c38085ef249e09222f7c5eb0c4e47d41f6840b0bde1d343d58431076e4de4199897f24ee05144e847018fc21c8c12093110fe60fb431393dd0bdd022620e808912d508f62a6823c8b874ccc99f454d812e15341c785c307da506c37c95f110951be61f69311181a0fd458b45c3871e47b437c838f0a9a170c04b87010856212e98e933310991c063f095550e02212c471884d992e321463b8c4316a62c5c5c98529055658341e8484bab0a4c9c1d389e50ed64f82380c40726791be61c791ed0a9a025caaa8597190a1c0462185ef0bfa04ec4f284310e9917be6428c77181a459c5a9458981a216222a6c0970df112fe395932287a709bc55b409795323274425865707a611fc03e90fd2aaa025c25f854d2a5a0c9c8b985ef0eef29d464b454d8a9a0e3a25fc09707a611fc87e81df03ca555425f952d078e486420592d500d512fea22838e812f212c32b83d308fe01f487e896d03c60794aaa950d0c4e1f8439084b9012e280c4268325263a54b442e807d21fa12e4501832512da21340f28777094e14042e58703028a0f8425f485da83a217425fc4bf128629d4529485d89721c843f083e10a021c0a04bd50d0fc217ac32b807d21fa2174193817d192e319c6428c77181a2c5c39592ef0d0a0fd449886c1234a1d1c04b485d8cae189ca8687210fc217ac120885d0a02570a42ec7ab26220fb43a6484b87a608f6325823c906731dc5a9879b10951f5664287d518ed191664d83f918191706419930887a7325c1e98c9c8b131d1c0eb92f687a70e3c1e9858903ca303498e88e30c8916261f683f526222c5a1e9cc77071e217432b85c10b86078c0f283d323da32146068c430a524c745da8b1687a71e6c39587e102fa47b45078c85188614a487884b12b122d4c49689310e8e469404b858903ae2c5a04bc3cb02fa025c183819905121bfc08b83d30f5652a242ecc97032a303432585c128662172431d15d0fee48b40378c5718861c8c64992d5095e2c5c33b94a911bd21762f1838f10c6217464e486387da0fd49d08b1690bb192c82481950bc6078c0f2817d23da45749168c571926310c39194310cee12bc58b86c111bd212e419862e907f27cc4ee8f3303363bfa419d0db12c11c0663b8c9d190a310c3cd85290e020f423eacc4304f22c5a3a6cc77193a3214606806b25b11d2e63b8c9d190a4b646064701a4ce464a1f5c77707d51be64f3838e8dbb351c6c08bf716ee33d43888ca88dab0cec8e346c1981a327420e8b528197453c06546bd8f2243c2352c473140d160e2c190a88d47016464b468da4e627443e840e7957e)))) (q (q (ReplayFast.packedGroup 6 0x19ac3038b6716da2d845b98b690bba4d4c83b8089176a249c5be8b010f4e58cc4568b3e8c0f0a44627870b0b8b3244639818112710ec62e285eb0fee0fb41d885dd9a822d322e2c5c516a22d245a58b4f169a148c83b8089124e2d545da87a715fe22b4b198b3c8b8b16bc20e83b107da0fd49888b0d16222c5429f8b1287631074148839900621e6c98483b113161c2cb0c916487330e6462942519016317204bd1ed0c42025c2e2863504a232d22e2c3ed07ea4e8458e4251823209445b58b5f0dba2dc2128cc5b18fa08ac1284097a3da025a2e0cc61190632442e0818109660bf4665830b925a24c43ae8b22812f188404b86350c720c2c65c85c516ce2db45b08b730f2a14a412a8bb5167e332c58045c58b5e0a44627870b244a32446538677008117066418c91173a16163ca8254861716bc185457f90162d62185c80b111a48946518b1f189626fc64640978b5e18843f0915b0c6a16fc916846d0fee1bbc382872325f20fb4a0083210baa15ac1b0836702821f5c3c787a728060bec04b8d99189e32440c085fd208d025e47987fd1316025c1d884c9073209ec18545758ea6129229fc79b15b114ee31f80708a234ca441a4035806a366a02bc0710c7e015a27bc20d0fa513ae3c88bf088f71ecc560847a86172d445ed8c8904861be490040bd88e619e4294919909ee053449680bd051225143bb830a89bb106c5ed44bf8cee0532256d16f05db0bb497444a58ebe1d643b083050bb900c663a8b4f18c612cc2918030876331048788b4887331e6c62a90f11695095e5f287111959094620e85c082930cb40a4405780e2190402b409798ea31ec6298b4f17b20604259833124b5015e02b8c8300ae320402b8202811311cc39984b312a20bf202bc089197601c402b8089196a1c242e287d90c6a3184657867908e632442ff893f029a551c4964089811232cc03880570112305c2e2863506aa0aa462f8251191d022629c825700ae01c41fc86350112201c64585ff02564b62044c80718b61cdc1cc80890862322c294893f125631b4654960108e60cb404b8b9681130fe46458ca90a5202221ccc7ab0b7e322c49f892d19522514aba87ce84a732241298b90811311cc3cd811916ae4c2404484dd12cd094e239809680af015c6418c810407201c63e405780e2015c65d8d352b261e9c65a8c610e1218d464885ff127e080c4148c73130616fc38987cf0d86329a02bc07100ae094c156cac91965094e60b83b10c6a4d843cd8c5f2b62234c6478355055a14644958417083a2d6ca9f8253194a4de41cc43b1982e18d42df87a721da1f3c361879b2b62323c1aa8ca5055a14a449583b707330f045cd435598be0bf4647405780ae095e4038c1280af14e41fc807100ae095c4038c6d18b618448698be1076e19ec650870f04060c4631a8c8a85ef54fc634425780e2015c1fc85bf0c6a201c97c8c8b04562f8429485ff0662106c0f8405787f21e6c12b8635100e322c5cb805718d9095e31a82570662106c96388071915095e31a880717c22e5c1158c8b04ae0cb408c86b884af16fc3d393a3219643b4015844725364b5a12ac5290302129417e424d87e202220a4c11f2c8d01ce0398516812f1e7c9bc8d7d25a901c654c801980e2195404b8c9900e200640a4864d085e46a40a3824d23da319a126cc85192e315c63b8c9516c60ec2100c42f0f5e210c19d8d17261e486c191409780e200640a4864d085e48543d28655263a46a440186ed0fe617ac04b8c84831b189c2c2845d09d6096c0c685410731025e3ee8c9718ae32545a98b17012e12cc386828b2bae24b20a4c1490caa01c20a4cc77181a01c4100824d0a7e32140a48c99192e06042948c9518ae12cc12a41498f4a55140a4424d98ee01c41008433049909562ef91e32ae109363268c85192e303462b8c950a5212b40c084b308e625442ef420198ee01c432a80710c9a080421a8437029108068d48070829330346428c5717ba2d4c0c085290966588c4aa409798ee590462b401980e200643268097193205246a38d7f1abe1d5c6bb86a30bfe07f6294879508e64664503892d128a1ef42f04149812e2afa07dc71d01f5025e03880190c9a10bc3d28655012e05246a38d7f1abe347c67a8521241e24b44958829128a245c4c1932d23522cd46bb92b50f3e11ccb00916f177215fc194832b047e04ec1d08bf6829301c400c864d012e02fc32a8201029235246b08d2119ee35e43968257235d052600c809700e2193432a842f0e12052495a831104a9052638480710c9a195417b8254812f006403886550c9a10bc04b8d471afe357c67a85ff096659044968905235235dc39990c6812f326c0a4801900e21954326842f012e4ad410092150e121f64256822916a6321463b8c9518ae2c5c33c828b0299025e03887a50caa193404b82010e121f3c1148c8518ee1ab40fe42018eae01c20fec1fd125a20a44a28983250a1dea0fec5290bae59043728ba306aa2fa20a4c01900e21e9432a864d085e1f8c19d88431a2e14ec90d877902fa0c8c12681fd095a08046bc8d491ac233dc0a4825788e609462598950840301c43d28019085e0cec90d8d170fc6210c3bc8323049a14ec0fe80970caa193497c870904522d4c5c98c8518ee325462b92850cf211cc4c095470a2107f612881df0741) (ReplayFast.packedGroup 6 0x30a460d8279161100c6038864100ae01c411d80310c6a09549498cb52c66094c3968399192206049af84b306150e6668c8d0d165a09e4666425399e6339c65e8b290bf22752018c63504aa094c1cc803118c6314c39b9633252631d40c085f909662c4c63f84a5187d00c601882550c6a094c1cc87e10f36316c39b84310a4258cc94984bf0bf24d7c25985191256106c48b84dd0bf206046588b1d094b1dfc1fa84a5135513766258bd3250214fc8f244bfa52658cc3f087df191a31041118b15095e14fc1468719191211ccaeb8919250110c639b96332526319461e8b110bfa0fd414689ab0ec227d21cccc5b18da31f439b963325261e6c2908c8b030217e49af8685125a24ac20b841b122e312417b8b0507ea0a3449b891485ef4be496a85970af9094e31a82550062094cb1985af2526202c17b8d411896275464642538fc24a4cb1982531a820e62129c399097e13741298c7513aa30fa129c28d07ea094c21889d522f62f6c47a90f52ab910c66208bd3066227d2129c5210e560d1c21892f912fe14fc2cb86ad04a6222c4ea8c4689bb1cac58a8b1303021a14044841b163614fc58244bf98aa2c3c4ea8c3a87331cac6288c6318ca2d8c58881810a2d0bf6307917a85ef202c58f425585ee18d417e8255269e12fc6768d0d1ab2350c5d895bb0a6e17e49af811f1256242c457854f0f760d4a12ac2f70c6a0bf412a839918c631d40c0852326be2e3c24c879118fd12661f8832d0f1a0c1212ac03105ee18d417e8255171a2e440c085f912be12644958917168e2e64940846f08e6432c5ca425585ee18d417e83f1065a09543c68c8b0f3606042fc858884ab0fc43cd8c5118ca095463742fda52611b42f5852505fa33b46868d430afe2ec217ec525179614949a9866b1a6e0bf426e8d6a8a4b31b42928b8f18a631d42bfc3f10a461372292cb9718da14841f8849909ba322a17bc03105ee18d42bf84bf19da34346ac8d4317621cb409b853703024d7c2598bf30f261f0c6a98525165d12fe9a785c1097e2e743ef83f11922060425985f9094a052465c45c1975a34ec68c8ce70b0b0fc42c2457fa52619ac2bf8ced1a1a350c5d895bb09b915fe6398b9d0cd64d4c17e8c9109bb1e34196818109ba4d7a17eccf3174a32f40c089d3065a1e3417e827a85ef00c431a82f70afe15bc17b872b0b5e12f40c0935f096617e43e186850836202c58f8be30112149465545af901631ba2bfc0310c6a0bdc128439999ca2e84675839919d10bde949846d0bd60bdc6318b8f18ea30fc3c683f1065a0604291907709bb274c17ec78f06090bde24c87e109ba102c1d2910b0fea1bbc4e482f7171a2c0c5c889d517110bde39582f7023e37e417e44dd89321fa4153931107da13745c68b91125e022420d92ab0a4a2e0226ed31107da1c8c395832d05ee0bf433b86e70cf227d46448c870a4a1e9c36186a885fb1e34290832d0f361f7c4b189651072262c49588ad0ffa0bf43d584dc85ef0cb43cd8c6503024b642c4808908361e2c63582f717ad12661c58c511716315424c8c52876331445c58b0f1876209c62c423b80e2015c01887e10c420ec42bf814b19fe355c04b8ccb0b5e08ec59c8cb10a7e1e546ca867908e61ccc31a8d6b09660bf44d5892d1052338c4a288370d3a4fcc6c6457f8c42025c66591ed0c6a316c39b8b1d27da322c4df8c48876301c402b86210762052c04b8ccb2b6616bc31a8c610e5a17042bf45af8c421f84949922d02821fda2bfc72d1ada356459d81810966145e3e182fc8763015c03886210fc218d41d88ccb23da4894a6682bf101605046468c4b163e2ed42948c7e828316fca0085d50ad60d841b381410fae1e9ca5885168adf202c63f453fa1964e8c22389fe876301c402b80978c4201bca664031812e0ec431a803116ba2d349498b5116961cdc5af81190a7e2daa018c635012e00c4949856e897f33b425f8cf28adf31cc1488c610e7619ac6278c91030256fc2e2832d0e321eb45ce44bf9a022e943ca853680634a4c01843998f2214da018c6350762025c01885eb245a316c1cc85f90c1e334a1ccc3990bfa30f21ccc41d197e340c68892af261100c604b83b10c6a00c41f683f107ea442c1cc8c6d097e2e3cb198b12897f10743cd8521261214644c78c4128ba321a1cccb8b2c662c3a018c399006210743cd930925b209344c588c92bfe1074984898f0e72334c48a8b3087634a4c1d844bd901632321d8c635012e0ec425e857f16da2d845bf8b7316d21e549a9877f0b3a2ed429b9295232a2c0459f960f16f512f62d78291097a181c627870b07ea0fc41f687df22162ccc2fe84bf20ee18c458c9633178112fe6738d0d097e34b2155c2ab230a45ea25ec5af097a0fc41fa85dd0e160fd41f883ed083a0a4488586110c720604adb87530add18e6307870b083a18e4257864510164c2469f4645883a263c4c588f922da23242698761035244c2308c41d0c22060425885fd2aca1e0c33b8d048c232e9cb198b2a8bbb10742ee8c41187630fc6a0852310dd17765cf9633164912f620e82910bba1c2c30884bd0c72202c69f91650f364c2429087530ec2567a31cc80b19e118460c084b10bfa15d4ab245dd8bba18440c0880b0bf21074148878311ae33aa308c80b19a917764058cc8876318d42d780970762)) (q (ReplayFast.packedGroup 6 0x2d8c2ed85df0bfa14a461f41d7ab22067c0da8f1a83871e743ee8b0316262c3458c832b0a5219dc3c5927d07a106ae038863f0019064625e8c8a81f71e6c21840dd97ce1e8c5ce81c9194d003603886410019021e14583c4801b075c65d800d06160c440eb808719020cd4ac2819102fa55fc1f6842b256a174c14e83a70fba14a43cd8c5f09661cdc2ef892d125624c441491f1120a245c439899126120ab406e8b2119662b340d5870d17ca1d043d388eb0d86467c95b86ad194a56b433b832318e2234c3c4868b0d122594119837f038e15248c9408783ae32040eb831106160034215829d0fba01c4294879b010e17e42fe81c3082a57f4931942902fa0ca462f84b3189a177c4958b9b18e2085c07d82031b15070e2fe8c5f189a0ab465985f903861c9439b84b30f3614a43ee8b9b18e22b341978be5194a07fc37585df120205f41a181aa838710ac19d87ab028a486c25f8c70810f1e6c188852903ae0c2c006842b053a1f740e18c5f2c8224ac20a95fd17360ab49318329042e021c6268cb304072b341a0845d1949021e5cd9641125a2414495879b0a521f7404341c38f3614a404f83a70fba1f9c62f84b30e6e5904496892b17360ab44828a25010e31340d58741275e114c12784448357487c279408799660e1c237921f21960e6c5f281c9194900360eb8311061601c400680871975037621382f6810f03746408b5b0bfa14a43cd8c5f03562d9462685d31966234c590828b055a12cc3cd87dd0b7e4be40438257261a4ac44c792ed194906ae25992b52b32105c0be82e681bb3204294879b18be590428c892b122e105c3cd808705ee0ab2006c1d71976075c640831103ae2d941858071001a037462f84b3248a0c84659852905ea2d6c20a87dd1d1e070c590892d0af206ac2ef40dd98be0ab465982970bfa17e429487dd173631c45668c4d0e4a0cbc65280dd03ff1e6c4958829042e2644194832b26122f9420b8145097d03765ad84b30bfa14a43ee85d30bbe05f4ac380dd010e135a06ec79b04ae2e6c4698c4d17ca4ac4231400d8622075c5b287dd001a03742599641125a49141908cb30387105444b8b5b05ea2c8412982b91d1e08ca06ec1d718bd00363cd83110a52075c5b2830b00e20a5c62f851917360ab40069587010f2d6c20f8be4801b590449888731256242c49684b30f3614a428c87dd02fa105c1538a2516b632cc20f8be506760514a0a83ed0406313425f8c71023e1e34500854f038e070c2cf859b01ba07fc43b91cb11c202ac006808725da1152101c935120a23e427e870b09ea113417482eb0ea24bb4356942f1949075e188830b00e208940eb82031906318449f892d105223e44c18d352afe0fb42ff8713066a56140be842b256a0fb42ff8b23194e32d42fb917b18e6313c2df82648407080c18583352b0a17fcabf83ed02fa257c41489830e2624b447c880708564ad40388539094a32842df822f04cb187c9f7422f861610ac95a8b1d189202942fd41d78622075c6418c61127e20a44c185ff173a4a143848cb483af0c2c112842b053a0c442ff81d72bfa05f42939437100e20a44c18b9725a62c720ebc30b00e2149c10182a70856027c1d382e10bfe1f742e983cb0a521e6c49f8519125a20a44038945130614e450f8b9707fe145cb2992850e260ca41958c490e0a3284ac28be1084254fc19787ab028a23546548bf518da507434888a908e645bc08f8541088e075c18b8fd6844b0c441858225045e09946418b5d18c224fc414898309ba2c8a132d63d061508be2ff822f18a609945a78b1308e2137625985ff0fba1c5c3f784dd0eaa24b48cc447189661f744c08979124e175c3af85251625099614b92b5080656648b4841702fa50dc414899104ca4c32117c5ff0fba14a43cd8805100e149c259893f0a3224b44958829082e245c4c192b5045e2d642758b1e845f105c3cd82f716ae107c2758b04844b01c4188822f19062e742ff83ff0f0e318449f85e7125a24ac41489451216260c96992851a6a1c1438486a11672338c530832f044a34dc238844d285e1ab436185e11b2908be1888071040617fc3ee85290f36149c49f85191052105c403853913062e5c5ab8a1f2ca64b4c9428517083e312458e870f06522f846508145045e143a293c80718b5149638b911c895b11cc256451793061e1c94286d911b913ae38b84dd8fde1d4c88e431180e20c4431a8c8e897f1eac87683b90a1d1296636932d16390c46038961300e2201c18840bd8fba1ccc05e44638dd632921a1d5850e820d0a197c5bf0c3e4374231832e88631e7427543998b3a0552185c0710c7e00c217ecc632c3e31fa15dc28d2b4e224c49390f5131109ee386827b0bfa12c4052915684ab12c44d583f50ae908ee5a6824d1719050617d9416812f0c3c5a74057904e321a018c0710c8200c460980970062015c03881410476308461c8c2d184a14843bf859d0c6a30c425985f902aa466408f892d170e23e49499633183a0bf4585423b806201c402b80970282202c60a4141a52630146048c03180e183c31a8c0b12a624b447c890509fa1adc1c3844d181e11cc293927a812f00c4609807100ae00c404b814123da456c3918c19101608ea129c70d061e0a2c15d41418c6a302a04bc6210fc2456c9498097245a1fdc37781408477) (q (ReplayFast.packedGroup 6 0x4c74097880f18922c7408c8c6c825f31cc6278b230233125494b91788143015c00a8b8b025e31743ca8781029231540508c0507160462050c00d014200540a48c550a524c748f68b0f176a30ea050c057002a052462a85290be61f740978c5d0b422e2c3c080a1001a314409b8495023e30144838155124e1b94a29850d02fa4c5c5ea41498c9a028209bcb8b0fbe31742d086590fc231442e48605023e052409b8e030cea2f543d795e0825f028400a8b8b00ae00343d295451696193462a8529025e47b461d924d126246940e18c050716060a0e1d31d176a2c3a097c5f30fba14f4628878d092a047c4838155124e1b94a29854702fa301498b8bd50f4604ba050c01500ae31844078c5a80af015c320807080af028402b8529001a01cc03890e3061618d498e8225001a442c3fb87f50bd61bcc8b48297176a070a02bc00d00e6442c03890e3299a0c2c31a931d00ad02860068073221601c487194cd0616005498e83b0801b02845cd8015001a028440a8b9683230604b1291ab2a0502860508c81002a003440a8c7c83070a4495e40a1802a00340e280a10322060c57a8c17065a193402e8c8f06aa56c4294893103e2469420b950307aa46a45ad86df195a1d1405e4183885e19348d4805d191e487c0c18cac832307140508015001a04a430588151026064432681c7082e322c49f8931234a4c1c6094191885e19348d481c7191a064465541c7a3521e944018c8b19521c9c0ae41c5802a317c00a800d102a316a0c8c47303071ccc09e417f8be659020aec4730279028600a80a1001904f625989512c8104ee24a890921f1005632a8014825f0cac448411b87ea0a340528719221904662f98529065a06040ae40158a7600540fb40e1a68e0e945c240dd932e322a061c6050c123332030c72f01c1017630585f3191d005600a8061080214ea00ac0c30a7601843cd864b023612e43ed84ef01421c84407924f23da1fd46458b971432287458e85a318da17ac1f6840b0a52047c24a85cd0f1a280c4838911121e04ec0aa8b57124e23b445a82bd0dca12dc25a92ef22c24cec20b841f107205f40bf801510420a845f0832911e221843d586d5074204f4a5f805d0d3211da061c53b00c21e6c325811b0972030c689880f23da4c746458119045617b406e411b80c214ec20080c30c96018429d8397023604bc9a3880f1826322c58e8183189104be3cd83d9101e304c50f8c8b045631241f8832d049a14a496c895f0b1223045ab8417083612643c5828901a21d1c6899577060e2f846368ca10982131418e833f025e051413b412183ea22aa08dc0610a76030c3258397263a046c6458b1d18920fec9268719014a12c449688f9112e1354226812116ae45cc1d7830d28560adc10d9609194104861fd87db0e720a2cabc90d9024232820c1c32d13b5046e407853a81f71e6c24a8907101e261c609862f16ad037611d8c06818714ec050c659071d018629d8c830c963244294806116462ed462780fb23ea2c8c6418529196a2ed4627872109722e740a584ef08160f2c31b8b5d1b3202848f68c7281430a2c2f983fb144e28ac2cc878d023e12540aa890d120e244425b84b5112e227c4a28927116a060c15c825328a64cec6538213014205fc410881f0d26235442486ad0d86030c65782f12422108a030c11b00c230645ce832d07e21f7c64187e1029614ec65a864b192217cc294818103e221c4a29841712b624b4495893111f246941ea95030dbe1b8c3748b5d01a24f749648c4f061a133c3a8844d0d5a50bc65380dd0d5e11ec6574061823601820aec30528a504be3648461285d047625585ca80c314ecac98cbb18322e74641860b065a192c648818128a6444441483d51306018208dd31d0a7603ee32c961480e706ac12b853b061601c431a931d044a0fb41e5822f23da456c379870500e606445b182ad01f60ddc2138d172b0e02e40be81ff125a24c443982e7040617f40be87db014a04bc7ae8dc3038e07145cb911d03be046c0ae811d085a2c9a07dd22d038603ec2fe82039892202c62540fb81f648b43ed8297025e2e5c63e93ed04ca2f82097cbb50a5215ba039c1ab00e20c2c117915b0e0a47b42a182bf245a18d41f689e10b7e113494d85d50ad6507414782030466093c0e182eb0bfa04bc039912885d71f6c5c48c3f188a2f4c3cd85290cee1e2c4d390d4825f04bc14bc7db171230fc6228bd30f36099629489a12c8104be0528bb51e4e3d947b18f130a52123409741c383862c12127c7db18a62e2c61d8b0f18b22f543cd85290bfa086c0e484c68467315458a8b911882321c05284af10f21342117c6350fb60fb4127817d07b60f845fa922d25261fcc1d882330dda015c5b181ff125a23e41178b0d187a2e246228d4113e253fc8cf8b48845f17f4117405780ae3102127d22d0c6a0a5c127929304c90b9e58f880b16390ab61288c5a84cb09946a08c3c849f132c02b8b630bfa093c5da829d8a52148c6314297857e48b43f3929313924d9c336812484cb30f45c48c3f1882312c3c6811f16c60e62127cb03163e2c4c588824f0f1a0e6212bc66500e1015e58a8b9100ae3192127cb03023e2c42119cb9719162c74624855f18d908be8bd83df09f908966418b23192214a49498bb5189d085e1878b4c840702e4b2680ba83ff) (ReplayFast.packedGroup 6 0x2bc066862709961ea43e7828705a202040ef81cf02b61f84ae186fb116202cc3db81e303ca0a9c2b980d705b2352c34781c3026e1d24170820306ee032402f819101822124423885f2396050c0558f1080bf19848f4805f1242123485940c982b6032406781431eee402478480c1108e40342a48491278d032677981551ed1017e330892100be0322066c7e10f5214bc17889c2816700340bf87a90066191c12b87e1263a090408b95c6809314bca0f4033801a18ec14486a7001a0adc3da863b04ae1c8c0bf87f5015e1f3c254800d02fe18ec15b814f00360b9c12b87230fea02bc3f0824108da194c323865105e202cc10286270f6a1f3c0ad85eb07da0a243db810300c60354091803303da0334360883e8067053c2b981ef29c20e341c483910092084c2c5881b052a220c1088443058e00cc12d82632a42123424881af1ebe068c7f6412381aa0ddc3308ff701d250d40f78f8304b60e340918212820700343da87cf05120eec1dc87b102060fba059c00d0c8e18ec31387b5015e1f3c2f583ed05120eec1dc86510ca60b3c16280b309be02c438187b107de0bdc081c28907760ee4006801b0f6a18ec32386530f72040c2b442f780d21b1440d957d0e91040e20b82f7140a28b4505810313f50bde4fe89ef147a272c52442f18f6a1f3c29791ed297a12041f742eb8c8e063c38081be85cf00343da828902e6095c3f0824124b90ae6006823b8c7608ea15bc00d0ca218ec14482adad1a03ec28d42ab8ca60e3a111d49104450a5e1258c9884ef4dec13b9216851f1ea42dc87d2847f1ea411f87f48513095c00686470c7605fc3d492270fa602bc4e0411982324dea13cc65304c909de4068c8d163e312ca1b915522f105fe00686530c76099208cc17f0d8209dc6488b5d173a046460c4277901a305420e8b5882ff4dec0bf8c99181a2d4c64e86bd190905fe13b880d1732323460a85f302fd09de6488b5d173a306400a896a84cb07dc2e14257801a194c31d838e849f50841f1424d8872016c4a1423f815e1f4a073cabf01ce325a11dc6531265004600881be844b47d451d87f6835f3c8c7d581af20610816112820484671dbc3b487730a5e5782117cf43036e418a048c0ef0121056e1cf815a8427084c81342038526080c16c41a7966e2b545a084c282c340b40d38fba823f03a408f415b82c218640ad8f8e844b0894781819d1f5908960d7819b1e49084e1098ef7033a3e7a109c1af03363c620c1c1832051080e97b914d0601061683c8185209907fe274956d18e5047e27f811e83233bbc0c88f86825f04bc83c41c797ba327464291eb18ad07162de85bb00fd070e36190ea813719fc04d4191835e3dc20c6d49d1ca506160ce8f54830706947da417f89660f720aac44f1a1104de17d8308825f3f9c0d78f54823f126c28d407780ee58ea039c33100e503ee03a894e815b05ec2e540a180c602b2043d5a5228901ce29489ea80af019c03283c913ad00c63cf8184802b46acb12400d80ae003400a80a118ea021c00c803100e64a4c98e829d187e2ed45894087801a015c0438c7f18fa005462980a118ea2e3c3f086590be603ec3d28a4100b255143e78b4f0d5a047c589832107f60aac1878551187e59cc63c872123da47d492795e1031a102a08fd31d262230241f68119865a064207dc05706bd021e04380190c82015c63e880b190501ce00c86410032003403994cc8143193402b835f0c6a0062043c057102e31f202bc057014203ec0438119172212cc0bf892d1256241445b811f0f4a551459e873b172e016427987d308de11cc1d18b950e7a46a4b0d86ab082e10bc5c0823f170a1e8c1988384823f51bc5cc408781f6015c050800d0fc2005408c812f0f4a551409b91f523da0fb40aa842f263a200c8d486f52bc2047c3ee84b302fe24ac4858495169a31b45888c6b0e1a021a08fc3211916319406e80590b32047c7ec41558f4a55140aa817f125624c448591a5092a2d340c18c0682ab1e946058c8b18ca016424a87d312220e8c45a8352826f1964289412f8232015c050812f063604dc868871f102e31b209bcc6f0e3e3232097c11901f6015c050812f085e04dc0aa8c4b191a117c8d48caa82ab168440b91a9191621a4654413b88be312a09bd1ed001904be08c80fb00ae028400691ed07b204bc40b8c15189632341f8845f026d04be0978c8a826f30546468cab065a14a40c091a9082e07c2097cc130b0a32c208cc64d01f703ec5ce839700ad03ee02b8659002a195c08c800d01f6186c236411981f6028402b800d023204bc8f6931d101e322c6248279163904be08c8c91025e47b4627412f82fe24b447c91792c9d04660ca89e681f7028402b8659001a046407d85c9075a04bc3028495120e261c09b879b101a4c2409d8c1508361074237847317c62d648658caa826f047c3f0814b183232e490b87df065a591c33c8e0308ca32ba097cc73101a31ba07dc057014203ec09b85990e3e04ba07dc00d0232015c050815524721254483898703861e6c984813b08de11cc40780fb182632a420d90cb17c1070e24a8911116a24344828c19189e0d4c7b089710746329c33d8cae82ab31cc47780568293203490b411980ae028408c817f1256242c24a813791de31ca08cc0570142003408c812f9922203c6454119a472))))) (q (q (q (ReplayFast.packedGroup 6 0x36b2005c0230276002c0c1867f02aa02bc0008175094e172c2b1844d0dfa1bbc27687670cfa0e0c14f400b8276008c0ba84a702aa02bc2e585430cfe1a046fa800101de0174a12821d279a4ef408780930c464e1c890834700a20a9c20180050112132c0a4834b0a120c5472d8ddd1ce23a5c0058ec680bb008c09d8175094e055405785cb0ac6466c07785430ece1dd437787f3001a0d9c14f836b0d1a07740a490a5020e0014044805d0caa0e3a02ec0ef0cfe1a0409d8df502aa000449d84cb0a12017476d4023804603340aa814f2ab21c5437787f9031a032405f418d9d7e397c0d88e068193191c01180cd029e4c6caac87150276129c0aa876712da01f405688bb1aa9008e0c682bf0276055425380af031a1c5405680c901de1dd4011912106e200320c6c18d16de1d9c37a81df03c607946fe81911006052c00692d5080a1b2c4794191831a2dbc0f281550ece1bd4401838e831b04ec0aa84a71ac5060ea1d8ae082c7392c7298dab0566398a0a4c14902c505fe1d5824105bd059e0b381651ca1058eb1f8e8c82b721ac72e41558cd204ea0a7c23d15c638bc0d28de8829309a41318e6482771d9c33e867f048a1f3a09bd49d031a36ac0d48e2e8267196431d830a824f0fd415d412380d2018c28e41199932051c2a9401f803e019409941158342398471881ad1ca903ae34d8a4481b3326452686b114a1009e06c81d501b2009c006811501d6523c2d987750cfa1a0c1b882cf2a3608da08ac02701b2073c11087670ee61dd43b680a103b21f0206cc02701ce090433e867f0d9a09943b386f501b2200c0f284591cc639240ce82df1b8d036601382bf01cd035616582de81a701a403386d28113022472881591c2102260ab81631c3900ce33096731ce60abc6df402784f2009c091813a804f045401387e123ad009e13c80d90b92006408a8027299607a40f68089001a034c20282650c9a19548d4818306ce049ca6583ad026e0354019837b0231049e3d7913e82330de417e40d383da0034499865501a5036608a8027011200640f6800d068e036432686552352034c8f6815a81a703a42088bc3066a561406940d983d207b449989e70bde195a013c089022a003401381eb01b2128c0bf85930b1a194c3288647029e1de41b0811903ee127208cc41123da463c2f5814881b3009c06c8089022a039c08c924f05be524c0c140d9804e07ac0278089022a04648f6841112662f0c98b82a105462074083812701b213842b641198032009c0f58115001a0d1c132864d0caa46a40ad81e70231009e13c8155022a02240f78191249e0b7c0aa8115011207bc0c891ed0e4248e4006840504ca10dc3ff880103060d8408587790a821124013802d046105565dd826482930a5c0aa814904450646208842f126506169ed88592781060e2e4873f075a08120bfc5930b1a4ada08cd1a90232204c62f8c8f190207f4656413b83ee0062044c2650ca6099409d85e3001a05fca8684050282079432a801927f646a417e820f102e323460a8cab011231720bfc2650276178c08a800d068e039c8f681e50caa00648d4815b8232205c6248b1d11ca046c645415584ee0a5a0a1cb231922306408d8c4e8277099432a80e7249e144a09bcf11201a06747fe412f845e42ba06cc3230ad5017602e822880170364174800a824701dc32a855a8233323463f8cab0276317208ac00d0812039a081c771022a026206bc80304c9008e8cd802281ab41fc828819d1eb5033e0eb958e806700cc82540cda8fe36ac72981bb1bd100de28480371db903266bd81cc8183142475d4081a3da020205ac4e70a2502ce24584911db102ae0558183033e06c47d040aba0c23f440cd9040810348b4947407980ea01e4a38405f8012016202bc18514ba06d40cf8f24806741bc0ce8f4e8047153438a80be80370e04172400d8512003400d8011039e0a242c78033001a18ec32386530046102c02b85b700be0f1c3cc838e80bf00cc98d801080af00cc20580230022073c144858f001a194431d86470ca64c6c1e3838f0fea47d437780cd0c4d008e00881e303ca0a24019800d0ca218ec323865300460f0c02b91e7287a454c07087310231008e0198289001a191c00888b1046a0bec0e7858f0c76194c01183c323ce102c0708933025e442c02f8469081e07fc7a98661198e3ee42a48c6e80bf14bc2b691ed016a0fba011d43d2a59004600682890022006e00d863b0ca20ab2008c0110066003431d82890046102c353818e80470034011863b0ca60a245618173069216543f0838e80930f9c3fa4023801a18ec144965b001a0a2404080110046063c019840a80470034144808105124994011801f0056003411980330572102c3f087f50dde18341e14011801a18ec14485b300be003431d80ab002202bc2db82ea8023003401982890092006c00880fb01760b7c9274011801a017c01984150c76191c0084049801a02ac3d4805f0066194431d80490fc2102c11291f50f9e442c29782f113b215b2024c05f0066003431d8647082600460df8011009218aa055c00d05120204019840b0066017c16f81be8103006c1e1405f80660a24932802301de4462019c00d0ca218ec0bf87a904ae1c8c3fa80af0f9e50d4006864704ae4c740bf846d0c76194c32880330512163c12087230fea) (ReplayFast.packedGroup 6 0x17601086ef0fea01360198037290a03d40108665011e00dca42800b0cca008457684e70c5624cc32480b4806f008437787f50cca00cc010804d00161dd401b836f2372529c025ca771502204c53f403780660084332804d010e062c022800b0dfe1dd4056860300ba012c316950d28ae132c1f48089030659b4066931f054e03147318e5d006e1ef456340c5818a099c3308ee0819b19fc576816323ee05240a89356815b03d4091408f8506002c3ba93592b3a10cc499408781ea19943ba867d0d062a1c0bf83730c06129c41d826a809b1dd433e8683001a03345438372804300cc33286f50dfe0084078936b228a073c4128171179201341658086804300cc9a086650016009c02280010072113433e867f01aa02b424b818b011e0084a318c9915d658ac00186611dc239cc242826c81ab199406a81e501ad048e253883a81af1d9c37a88030016099206ac6650066011406a815501ea002c01387670ee61dd43b6813b04921e148f68d330f8102ce0068a988097002c301950d029e004a022c1dd006705b402286650dde00cc3fa800b0ece1bd40138aef0096398c0ed80d68097002c5778e9f1032125c0c58ee101663b740b286610096048a019c04502da19944b982410016125c16f8221001619f401382410d06595c5328a99006659920a4cc1114ce0fdc579404582da1bbc3fa86650292002c013804482db199400580e682ab1994005802700162b9496241518002152424880030cc2534a0a4c1490dde1fd4301866500161d9c37a950d026a04ec499849f029d0526332800b004e04d409dc603001600040098aef1dc2382c2a48a15158d04d600581f8806b002c29c867f0cfa1b34301800108fa00d40a4410f801619f433f8cc5021d048e00080390006476a008d3330021043e005867d0cfe3492056c28326b9002e005866d015a028400540ad801655540058767015a1f3a026c7670eda013206fc6ff0cfa1bbc16c965d163102b60bb87d2809b07640ea8150802f05b4000400b8016261400b400b802e04ec005876702f6048a00bc1a90276002c3b38775009a043c00b80ad06de0db40ba87d10002113425d80ef094e0a044d2807e815b06a400b804d0002113408784bb01de04ec377800b0ece1bfc3b687d128c20b5c13581751755005e0268001089a043c25d80ef0276129c37a86ff0cfa19fc0bd87cd002e02b41de820d143e284c50b884f246a1abc9db89de815b04ec0bd804d0002113408784bb01de06a437787670dfe1db4a3b82d7175606a409d87cd021e51dc0d686ff0dde0b5c0268001089a12ec25387f90e2a05549da80ad0c86061c06f410f8352043c37f86ef009a139c16d813b0cde129c00587670eea19f434187f50fa25714b2b836d033a05d42b1813500fe172c35a93aa833b1dd41b6826a821f06a437f86ef009a139c16d813b0eea19f43e6810f0fea298c0ce81af0ac60dcc17a41af827606a437787f502f6129c33782ab0b9506b637f86ef05ae0004226867d1d7e3a6c7718e7524ea0a6a026c1a902761d9c37f867d0dde1fd402681af0fa2521416b8155035a129c537816314c6067424180010cfa3b8c73a82b31b8906b60aa86ef035201343fa813b0ac618b206fc67d1726326c64983fd162d01360d486ef0fea04ec0058767094e06d43e8804d0e2a055428980ad0c8606b2026c1b502761d9c3e8817b094e005c37781a90fea002c000844d0dfe19fc340866f009a29bca4182db021e18b42a194bd1bea044c30980de836b06a409d800b0eea1f341b782c2836301f419341a9827605540d441af82aa19fc33e8382835b06b45538bc4835b000433e8ac515d2114455940af8b7202ba0d4c00b008b011454f4123934a097207bc363153d037e8fb8001089a1bfc33e86ef01be0b645658123009a1efc07b83e51b4a37ac6f38df11bda372c04282af0b21011602f836280430114010867282c72bb4000867d02c50696771865d1dc1068e55d88e708490676000867d1b6a39ac4dd8ec2832f273450f41918322397432d8e5e8323197c21e40c58006000401c844d018a02cc417910710a247bc6d293c51b51037e0018e4f01be36aa0c6c42f0cad060e0008e531d7a37ec71d8db50a920c6205fc2bf017d05b62a2854b1c09059e15f883c829333f4770410f80021134377868304fe559a059c0b30001023e0b385b11cb9011602580451bb902263b3876d00a200841c9815080bb5284a51403780021134a2c4023953e201c551400b8276555409d8023001600dc09b8001089a1bf437794eb09da05d43b386ff00ba077412e80f50fa2019c00e948529720c7c0f2819680bb19fc340813b0046002c01b813708fe16dc6fa81830ece1dcc3ba876d0cfa1a0c2f2816d026e53ac21f86ef0ff205d4253867d0d66521400b814915b601743a78ca0806f002c011813b02aa022406493cd006e11ac23f40378276008c0ba84a702aa172c2a1867f0d0237d4077800b011203249c384cb021e00149e6805100861bbc3fc8001011e0b240ee80ff029200640f9803682930004226867d0cfe397c72996872c561fb46c3408f8046002c0aa813b011203249e6805100ce023c08786ef0ff203bc37a86ff0cfe25f491a94852c5e28944fb8a0f142e277c30582431d0d032642b8afc8113158c0bf405d8002113493a8687036e)) (q (ReplayFast.packedGroup 6 0x3272062c1110ca618ec08987e115320f2c00680c50495044e0a38cc71a4504463db823a821f442c9888b1881f303e40d5410d86664be44bf81450239042e23986790fbe14a4259896329be503c48082ed0db5040e946807a81ff1cb44a640f181e218843fb80ff080a003207fc0f10b6a196418540f18b6a03c42df80ec81f300344cd830a805f0a6401740f180b22a7a077d10b06ca5822076caa501d72a7c4058aa081bf1c2c38c8b1c81b3238c0f29332816b1ea43e9835901690246b248c4e8003000404840d78002040a06ac001091d034e0008530819b00041ab40cb80022d0a064c0012b8502660008098818b000408640c1800209d202ac00100a902fe00084568177000419e40b78002552a05ac0012ba102b600093dc815300042d640a7800213ea04bc00124b9023e0008116811300049c7408780024f9a03cc00109b50176000810a80a700042c5405180021c0a027c0010ef101363d484f6809711cc54e4045a5f22a12021c18104a900e60c4902e806f32a45ab953f194100d632c863b035500ce0008173250e1392011ca7b044d00868c58a68803702ec07680750035007e04b8b12803753b405c80bb06020094065401780462a92009d2290d19003e131801a80170a3c11f40058cd21e12001c5f31361000600095550eda00842d28003006a000415f8178800700840018ee3006a0afc005867d0cfe003a001c03500060004ae285c6800700d40008221006d0006010800b0002113433e867f0d0600d4001806700a2014c06980051cbe5a1c7318a5114ae42f411b824114be182c4de40058006002c33e867f006600144dc89c50d6226f2002c00300a2002c0698001089a008401a876d0026007c2d28afb0ae6005c019867f0cfa036401c84bb01fe132c2a1804f000a014c0dc81f3004e030201cc06300a6014400e80010cfe013405b8609099a36bc6dd869b137900ce0018013003e150c02780050016034c0298051004200042268e2b1dba055c01984cb097603fc28440338006002c01a876d0042004c00f85a515f615cc00b80d300c6007400080b71b8e031426689a8802f002c06980530226013c00280510086008400080391c4e3a1c76d8ee302ae099c21d869b0152208a009c00300ca01a401a802100161c542e8805d008a005c0ad865d1479000e0108001089a012c25d800b000604d47318013279a00cc0648aee8067002c00181351cc62bbc01a800b004d000e02580210002113403c80350976004c9e680030cbe022401940138026008401a8715000602fc00580210e2a172432190e880f301e432f800280f3012c01a80130006132c2538079006a0084000844d009612ec9e6919b00060afc11440798042002c0008715259a1744047816f1062382c715847502d5012e0108035000601e402587150016000405a80ad1b5613340538086815b008401a800300f2012c38a80b50cbe02b2062c00b037206dc06240ad806a002c00080ad006613340dc80c5804e36d2053c1c1004e394a025c00b0cfa19fc08c804b0c1218044734079800600d401080790e2a029c73180211062000405a8dc7099a197c55640b580424f349b3919b04820be2053c00b0026008403c8715006a0d3c00195c512760afc32182f880f3000c00980350042002c2e492bf0a2a190c0b34003802600d4010800b000200e42268e5f0006029c38a8175026a3b8c24980790976129c1a780ef279a15cc03f8e4504be161c713804702ae494442a40798042004c053871502ea04d47718e5f006a129c06280790169031625393b8816b008400980a7026a3b8c01a80b5018a01d412440c580421c5433e86ef0d061a0411c8237025a0dac416407980060084000844d01de116c52794ed26ce01fc72284ef1bc20a9c12f8079045a4d6c1a39275022239d205ac0210002113493a80de815b002c64c867d0cfe33643588cda814f008472f8003002600d400585c9257e4b342b980a7094e01fa053c0010042023c7718493007219fc341815302ea05ec0b78e071d62389c07c8273043e0ddc1be82591d0d023e005966081130084005802710ad012e0258605010f141c0058ab48027008401a800b0cfe1db42d2867d0026064408c4013826a1db401085a5006a002c0de8e63034a004a02ec1930016034c0298051009e008433f8ee31d0e3b6c33880ea809b002c33e867f147228d43588a32806b008415f86690069012e005867d0cfe330a01bc00b0cfe19f4366876d004216940008edf1dc6381c2a4810e806b19040c5876d0042169432c814b006a524c0b4863503561db401085a5001619f433f86cd15de068c0538425040d0086025803701420082025c667006f0084032806300d2002c33280370096173c2e886250ca21452025c021001600dc33286ef0fea009c02240378cca012c010801d291600da025c0210016271c4e28813136500de332802100ca018c033806900161bfc3ba8027026e093c01b40458326002c0698053009e19f433f89af138a26e44de86b1084900de2f189ac8067002c55840218dde00843fa803300964dbc332800d006e59d401080450442529a025c033006e1994b3a80210eea08841b740458016012a01bc0210dde1fd402e80370cca0114026800b092e002c572946319610176019800b0cca00843ba800d00ba0db498f824101cd) (q (ReplayFast.packedGroup 6 0x9c0ec834705963adc00783670196487444e804704d240ec82b819b1f91011e244804729960a9ca76811902ae048208ccfbf0996138c08f84a72106421c0c2908a801f03a4a6580ff058a53b439280a7290207b400680f9256a04cc01387b703b20d1c1658eb714b2003c8238375214d003e07494cb01fe0b8416282a7001e056436b83d303ea40d2007d4cb054e53b48388157001e428c03cc2ff00f104561a380e9299603fc16581ed054e42048118161215e055c0fa836707a642d2033c2270606019c37b804e8223391c74e8e290dae3aca07fc11101fe03a4a6581ed267a07640f49035210241ec80783cd0232045417f905d07022f3a08ad4cb29da1c9499e81190526076408a8000822303fc07494cb03da4cf4a76872503420444099811905260d343a2800082331aec02d4111a0a6067c85d40ff83d203a4a6581ed267a003466592d50266039a029c3672041001e08081590ae604fc432892501fe014c31d837b000e430a07fc34702024e5c3db8151004d03a600680ff03b2069c1b380e90c76009c087c7a9015e1f4a074c0ff03b2069c1b380f90cb2009c00286590fae223caa080e90a0624ec873865681131da4297808881ff076409240fb8f3218a2075c4a1271502b60a595530a0a02b4a1a40638952142c03140df8ae616a204fc64700e1020e253938c80c32b3c1934041810606042fe80df096201841fa8aff00823664ab2841d0ebe1d4c3ac87612b190106041806107ea2c7457f83cb00f60fb406f8041021d018604180610086027c397872b04f61cb45ae801f0c9e2d2a04fc08300c2010c5ab87390e76366432a8c5a80c317f425881810aea037c58e806115fd0106148872f096217f40c087df079619dc9768041127a2334070851f12aa2f34582408390a62a7a022c02f002e00fe0178641144100be01785770c822832017c02f0fe600fc3328a98807f00bc5488659007e2a6c1b186590fea017c99086ad0d862a742aa8a2e807f19642f5802f152212bc396870b007e1fd402f93210d5a4ecc549861b152e1f74022892d11f2241449a84d324561d4404192ec808b194c51b403f8cb20d8a017c02f06c61994017871b0e462994548872d007e2a6c5498045010b18d454b40458e1605aa01fc4cb2b5216fc2658169010a150c54d86770c6a2a9454a87f7152e14a404f9309007e2a2c236841b008900fe2029129007d027e54b84af131e262c48a84c91516177c0be803e805f1c6c54d87230dda132c3d28803013e199431981110fee2a5c990888f08ce12a414395a9005e2a4a04fc4cb0a25012e0258a90810b1ea43f0815323e500f63ee803c80931f7425980fe807f051401f8011013e0124042840502f10216202800d010a027e2178aa4810b02149978405023102161508405001a02141008aa4810b027c202800d14d20a2c397840710a60c8438683ed079603ac55280fb02b629c45428a97133e268c5488aa10656051c3ee84b30f021e5c1a88e8b207e15e44a5887d042a02140aa415b8276223a07dd68d01f6091a075c00d019f1954552409f880a00342038a64807f05140b79333001a05ec01f809f0856033cac2876b0ff60d8c0ad80ea807f05ec395840707da4ccc00687fb0fb629a44298a65051629c454b836323da48945478a9b096200fa0bdd33302f3003454f415ba1da49940ad416fa666003454f9333001a05143fd94cd06c50516636931d028a05e40b74145828a31a4639816d101e319a0b6c665245905160b68c73028a19046334179885e238a0bbc217162105160b68c65162231cc0a28177112e1c1c33b9215169a1cbc145830f114a30f439091f526260fb49188b8c828b24b432a8c51096605140bbc81718dd051621787a5028a194c2f5829d0bad05b64078c6702da05be0068a9282db101433287f682d711442fa941282d315ac2ea857082cf09846094165858a01e20b0c9ed232e05820b1d6330019056e078926c82ab14ac296886c82a714bc9138033090d00be2f483670851007600e802e809b0074026414f803a07120a5c01d0a21033e00e83ea8197007410640a1803a0b8a03fc01d108101a600e91d880cf007440d4065803a0c8a031c07f003b02844d2800d02a6018c00e806700ca0794034832502aa1f8c3ff814f2c6644640cb80cf04b6009c1b380cb111d01a60328153086e052a032c15b02a60194031806700d23f7c4d6864d0295056e4d2800d02a6055421788e3029d02860a980a082ab052c0a9c9a502a6003401a813303ca238a0a9c9a5001a054601a93330265052e0a58a1e829f2aa450f414b945a203c50741498f42251a0a3caa1075229c20a0c8170281031614880c4828b072c3f940b5815e02d20a0d1ed0e7d04ee2db8058808717f402141378aae050209ac361009d04b61a3800c811f023cae34123801a29c2001c18100060af43ad8763105223ec37486e111a104760c085f328a504660068aa4822f1e8439a824305dd044e392807905b904462dc80588217194c03840c58f3e042a059c6510c7604440628c990c8e194c0598117192619dc54c8c570966325c824800d0302044c1c79633162e0fd446f41178c760ed2059cc85209232643d480b302262a640c0838f245a442c3f0871b251a17ac00583591132147cae681f113164c12089c417041652a2088c63b0ca6) (ReplayFast.packedGroup 6 0x16648bc80a511ee23d447e8007122e23fc44d928d00620e1c1298caf08de0e6c5ae408b901e58cc58e4085a2161d92000d371000101be40a8809196a004e009881517c2195420c8c5b00de2e5c98188cf1052194c3268c7d191617c4b20406f902a004c094865518b61cec5f0829100de194c3268c7d191617c4b20813d126211bc8d2929d240232843f580d280df0d1c40a801302520b8432a8c5b0e762f8420c83310f4a0a443ec8ca9020e1e8403786ad0fa20e8c1c2861511721fac44f89452bae0bcc278814880df1064198881305221cd436391a319c2045c121921102b209bc1d981011282252445e88c91056211442d886724020bcc09f83f901b64d6c4c9808a8027205432c87e9071e004c5cb8787065a0fcc0378c8b0caa10d4b0d865318b646a43938c7d018a32a2037c7e90cb219341c7401382524be44bf83b706661fa432c838f179a1eac2c084352c36429408691a900261bb410485590d2e52c201ec6790e6600f2025c01b04c900861a3800d004100be00d80f68043006c07b83470042012c017802b0bd604b45458a97065a19540f08a9114d20a440378085125a24c44828945234a0f3c20b91a90ca62a742568a94810b19545188a9080df0fb498880e080970d1c00686492472011454f402f805e0d1c0068aa0804300bc1a3801b001a042c217864d0caa2a8454b8a910f4a194c0108a9f23522a54397804b007e2a72017c347001a00bc54f40498caa2a42021c007189100be3db8006803705b4949801b0cca1fdc01780cb008601bc2e98145000e32c4624953d1941006e949866502da03c400d80b90ad5006e07886652526006c31f95a8805f05b4949802f0c4203c40b4801b02e6038c2d540478e5a012404b402fa526011c0178a8e808f00bc549816d005e2a6c02180cb005e011c98e8a7101ca2992023c0430196048c29187dd12a6119c495878f0f5607241e08a82808b0114547404381960034042403f827a196c43440078086205c0038115008e02f4017863d007d02f608a802f01d9011e0218115017a011c065c665000502f640b80cb1885011e0218817022a001c0069293151d010e0218265022a03b400680032c664a4c2f586210c2e2c7c6258c6f191a1c34052852321ad010e08c81150c822a84396800d2c662c7c3868047195646a43268027085e32348fa8c150086312a023c00d000617ac0238653086e1d1463f864d017a3232023c679001a58cc58f80030bd62d6414586530c9a31fc0238c8c8233047c132863f0231047e32a8c5c82330944680411581ce19044ae411186b202ea083d24717c103fe1ac804e814f03746cc840d014d03e605285fd09622ed4269852911ea309c49390f507ea21fa072c21b1d41004e3d5937900260432071d43f0f4e48a206ac55d0065034e33b8046805f199401740c38a4225c4239859912050306376844a817315c42999446816b0da4945409792b21d42040c815153d00be001800c8037000c3f0809700361284160402b800611b200dc003026204e401585350101000e00d80030fee1014099401b953e493c547802f0c7e000e00180e301ed000e92780030c3a01c2003c10b04c9000e3fb8027249e2eec00384170fe61bc43fb83ed080a493c665922d0fc2006c00183330f560edc4bf80d325f203048fd891f046e44e4012839d2cb202e40e98124800702d460984170186035400140c38fbe030c5f08c4918fa328463683310f3a182407240c38fbe30046718d8d1aae34dc06183310f4603962cc8344816b105c4078c4f17ce2c8c6538c1919060cc408d828d079e324446580d512164334639401b816a000c40781428007322c60980031969001e3f986ed199648b43f08007003653dc13240078fe61bb43fb800710061e940138a10800f03dc3f987f70e0a0fb4202924f199648b4072800719422c746248c13196a19dc08d828d22ca322c3258c5a81cb1fdc2028007182604ac65a400784ca493c66591a1000d038e9278bba80371eac07140078fee10143f987230de61bb4927836301ca001c00d8367021e0062072c3630fee10143f987230de61bb492780e5101e313c60c8b2317ce07445ae90f30a2503963f98723249e1fdc20286f30dda03940f1830681cb56041b189b50aca073c097401b86c61fdc20287f30e461bcc376924f000e006c4da856502c24cdc821401b8fe61c8c37986ed249e006c183812501ca546c03b8071029e0132003c80f189e30645918be70c120744003830716b903a63f087e3071d038e97c8079132903560f294fc81971edc0a040a7803e31f2046c6e50ae901e60ba80d480cf1904085405385aa160a023c7dd0299003ea499227020d001e0f481ed01d2532c00692b501fe0b2c75b81d90266009c3db800f0ca202bca4082e1008e414c766902302c242748578115218a0d9c1b08269000e42d2023c0e9290203fc01387a9299607b416582c5011a53b4023810f06b201e40334047868e03a4a6580ff059606cc1b38110801f00340f680ff01d2532c95a8133004e4b540ec800f0fc61f9476689e500b5003e0f680e9299603fc00680f9256a04cc01387b703b20d1c16582c5054e53b439280a729020b8408a800f1ffe403c80e819b03ea07cc7cc83d300a5003e07494cb01fe0b14a768725014e520417081ed001a038c07c92b50266)))) (q (q (ReplayFast.packedGroup 6 0x189c2b38697070500c6002800b02124ddc00480930fae00bc3e987a706d618941ca943f09c25822005c005013e4c6c0058005006200dc02481e5007226dc3fa4039805e027c13e95508063002c2f580090022001417d88b1005e027c00d87e10fe200c402080cd007600e42538043008a1d1c06480d70f8e0dc488b803d23da158428e80752acd00f6022801b007a03ac03e815f28d1011600d8513177e18940414043805e1f843e580fe8083004409b403b803e00140be8021013e0044190805b0872029c01d4031800a079401840398012001400887e10f4e026a018c009005e4be43f8800b0022001404f801b0fc200e43d380310132078c32b84f900a20a9402087d7015a25da020c02f013e0ef4b33926a8063002c008801b006100e63f88011000a006c3f080c90063140432b400b8bd6007c0048011004200140be802f013e006c3f087a9011e00c401c87f1019204143e787d300160a1c07f86270a3e0a1427093bf01de1b443a0805b087200ec6cc87c501b900e68fa86510036144a01bc009005e0084980824c8063003c004401f8012006c0108011000a00643d482fb005e1f84001800f0f9e1f4c00f91ed0176035404b81fb2216500a00fc009005e006c010801100321ea400787d325f2000c3f080fb01fe147c328802f000617ac008801b00d6071a007c02f0006004400d80af0b6e03ea004c0210036009c02587f523ea1c1432980210022001c052804301f2322a002c0050012011400d91f52771002600d8021004e002404f801b000a0114367800f015e172c8f693b8801f00bc04f809701ea0182004c005008a00bc00d87e106ce0024007802b017e223a007c01b004e0082004c00500360994017836706c20dac022809f00361b3c00887e10012003c05f87d30fae1e9c8c691b12c12195c2b3850b0c4d003e001802e80131f840448030800b003c002802f0042027c003800300121e9400f888f264200dc1b382df04b500de01780030042004400d87e10156035407d401f8f4a008400d87e100be04ec05b80aa8013003c004880f005e000c0028021013e00446488c19030240a4330904505be022c04e4009805e000c2f5800f000e0014010809f0022006c58b8c0d190a1c34146812707ea06040468c43208218946338523003e3274395893d003212cc3d48009021e315c3e783bf077a018a00fc01b0215003e0178003000a008404f801100361f841158c972052198482282df094e02fc04e4005800a027c01782df0005001605e804107da027c008801b00ae001c002800f01ba32140f08036801f008400d800f01660062007c0210302001c0178003013e203c3308f17001e007c591809123da00e4639401f813e0784329801e801f00840c0802f0b2e4be404f801b023a166449891a5001e19540f0851323da05da007c09f1646244c5f34005800e0fb401780030bd6008404f80110036001410292f906ce003c447810f0aca01c44f2880f082e3244641807317cd001601780030bd6008404f80110036017c0048071101e2c8c6488c830302046c2948c4f23da001202bc3ed005e000c2f58021013e004400d822b163a322c64b811b189247b463685230072015c002c0210bb224c400294d5234a07bc20b891a8117006c3f084a7017d015e0178021040a3c941b582af207100e62cb86610172138401c4041805e000c010809f0022006c0c7910b0fea47d407d86f30a86158c02b804101162c74645811b1891010604f801101ba0104459408b800e00bc04f801b03c2030c58b808b1645030e00381e105c21edc010809f00360fd4189851309de0344a3491390562031c42491d30186198440780911e61030e010801b01be006205ec09f160e304c1878b450036304c6068007101e078460c40b99e2e40ac157836b2049029604f80071639012600d80110cad002e3f08111001500be006802180422a54329802e806f203c64840218036004454b802114e200dc20b8a990ae6000c2f5802f23522a743cf80a5154216843528048814b0084538841711c62a2c0f08a9f1436016497c4045813e2be201bc011006e2a5a01ec09f0036029201bc0370172006c54c8a9f007a0114547924d10520af406740b9813e29940108a71051a0a2c5458a2314d21014931403d813e006c5328a9f0e1a00dc54c8363235247b454e8a930caa00f45484037953e006c1ad8011152e00dc552817d004229c4999809f14ca14a43ee8a8b0caa10dc21a8a9114d22a1425980b90bd64664496893129fe469454d92010e36040a05cc021000629c201bc01b1532004401b83d923da169a01bc037154a14a42ec8931234a027c5458a65133210d45424037953e006c2b98011031a195401b409f8042058cb198a7080631f84018403780360d8a018c7a9009d0046018809f101e00443238c7c802302f454f92390196004406280bd017200c43cd809f00562c746098c490c3612bc8bc8c6d253223dc47a85210b32030c6508917130e15ec654862f08de00dc94e40cb82c602f454f4011817a2a7c0ca8010818b192c62d80bd8062203c04f40b980621fec0254031803600c408580b8813f006c04f40b9803600c464e40a5a1fa06c2018c0310c9a2a9204bc3590ef900c691c864d001a00c430d80028063313c325800d18e632d43238c6119061eb47b08ca70e36) (ReplayFast.packedGroup 5 0x4c0401a8062802700d400680130f564be40748078802f0034019400b8016005c32c8004802f002c00280170c760182005c00b102a019a005c435086e019c025804100861c34015803b007a0a4432a801b000e1e94329864d00b2002c01b87cf0d861ab40248677008d00060df812502ca0b4c000403988f21364004402b8056004e00380038026000c007c6530009000e007807100720014038800f007e32c43d280032a8a01ba01fc813001d00ee32c8002807319640948005005710bc008402183ca0042009c035006500463d28a0900560044010881500262d5a010c6530c8200e40108c7680731e9440187430c82315a010c0110c8246a43d28a090056325c3ef870900ea325414883c509660ad2008c6410072194c3d288030e86006c00891a900421e944018727007e00c6326800a8057193403d86530f4a200c3a18727141246a43208067005600dc020931703be4b540068053006100de01083770f42002c02b801b00220864035402b806e304401d802b007f11cc01f407b8ca61e9440187430e4e46a4033864d102a322c62d8c7d195217c40ae407596ae20545a9407380b20012037c06f16ad01b613f80b4802b00541eb4033802e00cc040806680a30ce419b807f08820282014c02f001214d42998725003a0142012c02f283e0022011c0250052008a035c01b007a010403680108007000c0b34035800600d200bc003002d018e00180e680c3000c0d5405b800601ea02bc0030551014e0018a20809b000c051404b80064912024c0031949011600184108087000c590404180062f9201ec00316b500ee0018c1e8073000c64d4037800630aa019c003154500c60018af6805f000c314402b800630ba010c0031959007e0018c168037000c62f401180063202007c0031965002e0018c8e8013000c3154005871e000e01780d90036001403b855b0caa012c00d800500ee555401792f901e601349d887d30f4e00240ed802100360014038809f005e000c16f85eb00ee156c32a82212a36370400889cf00b6410c2b2822b014d00260e78005805e004400d87e1000a0024005802b0f4a1954289872109c2032439e800f111e4c84077927125f24efa007c00f0089002e017800300620014005810926ee002400888b1005e027c00d80fb0aba00cc3b5801f010a0db200fc009001600140849377002200bc00d803101f6157401987a90f4e159c3fa92f9221647d40cc8095069617ac00f88b102fa027c3e480fd285a4684060805b0872029c856909300a63d0c15990b080671f843e780330fa500c60028011001604249bb8009005e006c3f8809306d61f4c3eb87a70062)) (q (ReplayFast.packedGroup 3 0x78c06482cd060d002e0138021004a002c00b835d003a00143f187a5009e0154054855d04e2042a00ec05b004a008400b835d002601b400280e900221e9402e804f015214cc00e86551002044c2894025800a0084011c7a50fc6223c0ad80b68017008400580230009002e002802102e2451403b951b00d2004c03682d50015008e3f187a502b6021a010c005006e00ec3268017004600bc09d8a41004a00840c74025801200bc01280b100c9008e01680228077001401587e30f4a193452081bf011e0f1a01bc0050017002c0084013806a004a013c02b0009004e0018013001a009c1db92f9021e01ca009c00d0026) (q (ReplayFast.packedGroup 2 0x440048001001a0d9c011400980221934009802b0016011402f87a50fc60034007802f0012538400a80390051005609a804f00a215b2008c8010021004e0f68010801f003c00280190056002c02280130caa042c00b801f0082006c01e804d052200540184019902a006200bc7450f4a1f8c149864d086e) (ReplayFast.packedGroup 0 0x198003006a001c002801100021e9424f40018056002c02287e3001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33962 : (runProg 6 (evenMask 217) (s33962,get4 s33962 0) p33962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6011 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h111 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33962 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u111 Z3257 111),Z7186,(R u1 Z5 1)⟩,⟨(R Z784 u32 32),(R (R Z4426 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1520,(R Z5505 u120 120),Z1520,Z1520⟩,⟨Z2359,Z6142,Z2359,Z2359⟩⟩,⟨⟨Z175,Z3489,Z7457,Z175⟩,⟨(R u68 Z1012 68),(R Z4797 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1814,(R (R Z5623 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6418,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3682,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1176,Z5072,Z1176,Z1176⟩,⟨(R u111 (R u104 Z2011 104) 111),Z5751,(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,⟨(R u117 Z2751 117),Z6740,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z609,Z3877,Z609,Z609⟩,⟨Z1358,(R (R Z5314 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u111 Z2216 111),(R Z5849 u120 120),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2950 57),Z6915,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3323,Z7244,(R u65 Z26 65)⟩,⟨Z888,(R (R Z4458 u32 32) u96 96),Z888,Z888⟩,⟨(R (R Z1574 u15 15) u32 32),Z5541,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2386,Z6202,Z2386,Z2386⟩⟩,⟨⟨Z242,Z3543,Z7568,Z242⟩,⟨(R u117 Z1067 117),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2639,Z6493,Z2639,Z2639⟩⟩,⟨⟨Z461,Z3727,Z461,Z461⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5125 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2787 117),Z6770,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z656,(R (R (R Z3998 u32 32) u78 78) u96 96),Z656,Z656⟩,⟨Z1393,Z5364,Z1393,Z1393⟩,⟨Z2248,Z5923,Z2248,Z2248⟩,⟨(R u57 Z3014 57),Z7056,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3376,Z7333,(R u68 (R u65 Z65 65) 68)⟩,⟨Z930,Z4578,Z930,Z930⟩,⟨(R u65 Z1689 65),(R (R Z5590 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6266,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩⟩,⟨⟨(R Z302 u15 15),Z3583,Z7764,(R Z302 u15 15)⟩,⟨Z1104,(R Z4862 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1909 117),Z5665,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2692,Z6556,Z2692,Z2692⟩⟩,⟨⟨Z517,Z3786,Z517,Z517⟩,⟨(R u121 Z1279 121),(R (R Z5209 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,Z5794,Z2131,Z2131⟩,⟨(R u117 Z2845 117),Z6819,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z672,(R Z4038 u78 78),Z672,Z672⟩,⟨(R Z1441 u96 96),Z5407,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2282,Z6011,Z2282,Z2282⟩,⟨(R u64 Z3071 64),Z7080,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3427,Z7424,(R u4 Z158 4)⟩,⟨(R u4 Z973 4),(R Z4720 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1752,(R (R Z5607 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u64 Z2473 64),Z6336,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u4 Z351 4),Z3633,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1129,(R (R Z4885 u78 78) u120 120),Z1129,Z1129⟩,⟨(R u104 Z1961 104),Z5692,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2728 53),Z6682,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3833,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1320,Z5257,Z1320,Z1320⟩,⟨Z2173,Z5821,Z2173,Z2173⟩,⟨(R u57 Z2927 57),Z6859,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4226,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1481,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1481,Z1481⟩,⟨(R u111 Z2322 111),Z6086,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7123,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3267 64),Z7194,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z4438 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,(R (R Z5512 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2363,Z6156,Z2363,Z2363⟩⟩,⟨⟨(R u1 Z182 1),Z3498,Z7472,(R u1 Z182 1)⟩,⟨Z1023,(R Z4811 u78 78),Z1023,Z1023⟩,⟨Z1818,(R (R Z5627 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2581,Z6442,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z418 65),Z3708,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1180,Z5112,Z1180,Z1180⟩,⟨(R u104 Z2058 104),Z5758,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2755 53),Z6749,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z622 u15 15),Z3881,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1368,(R (R Z5340 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2224,Z5856,Z2224,Z2224⟩,⟨(R u57 Z2954 57),Z6944,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,Z7295,(R u65 Z31 65)⟩,⟨Z897,(R (R Z4466 u32 32) u96 96),Z897,Z897⟩,⟨Z1592,Z5556,Z1592,Z1592⟩,⟨(R Z2397 u78 78),Z6220,(R Z2397 u78 78),(R Z2397 u78 78)⟩⟩,⟨⟨Z250,Z3548,Z7643,Z250⟩,⟨Z1079,(R Z4840 u78 78),Z1079,Z1079⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2663,Z6506,Z2663,Z2663⟩⟩,⟨⟨Z466,Z3735,Z466,Z466⟩,⟨Z1235,Z5147,Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z5776,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2807 53),Z6777,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z660,(R Z4004 u78 78),Z660,Z660⟩,⟨Z1398,Z5376,Z1398,Z1398⟩,⟨Z2263,Z5966,Z2263,Z2263⟩,⟨(R u121 Z3028 121),Z7060,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3385,Z7344,(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,Z4624,Z941,Z941⟩,⟨(R u65 Z1703 65),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2441 111),Z6286,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R Z307 u15 15),Z3591,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1114,(R Z4866 u78 78),Z1114,Z1114⟩,⟨(R u117 Z1917 117),Z5669,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2706,Z6582,Z2706,Z2706⟩⟩,⟨⟨(R u79 Z531 79),Z3792,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1299,(R (R Z5235 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2151,Z5800,Z2151,Z2151⟩,⟨(R Z2857 u120 120),Z6825,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u79 Z732 79),Z4126,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1446 u96 96),(R Z5412 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2289,Z6024,Z2289,Z2289⟩,⟨Z3087,Z7091,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3443,Z7430,(R u68 Z163 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1762,(R (R Z5611 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u111 (R u104 Z2485 104) 111),Z6358,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3642,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1137,(R (R Z4890 u78 78) u120 120),Z1137,Z1137⟩,⟨(R u104 Z1966 104),Z5717,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2735 53),Z6719,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3840,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1328,Z5276,Z1328,Z1328⟩,⟨(R Z2183 u122 122),Z5826,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2937 121),Z6886,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4266,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1498,Z5457,Z1498,Z1498⟩,⟨Z2346,Z6110,Z2346,Z2346⟩,⟨Z3158,Z7133,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3275 64),Z7200,(R u1 Z16 1)⟩,⟨Z859,(R (R Z4446 u32 32) u96 96),Z859,Z859⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5516 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2367,Z6174,Z2367,Z2367⟩⟩,⟨⟨(R u65 Z207 65),Z3505,Z7501,(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R (R Z5631 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2607 u122 122),Z6454,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z3715,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,(R (R Z5117 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u104 Z2071 104),Z5762,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u53 Z2759 53),Z6759,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z639 79),Z3885,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1374,(R (R Z5344 u32 32) u96 96),Z1374,Z1374⟩,⟨(R u111 Z2233 111),Z5861,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3000 57),Z7040,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z7300,Z35⟩,⟨Z905,Z4490,Z905,Z905⟩,⟨(R u79 Z1596 79),Z5565,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u111 Z2429 111),Z6236,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨Z264,Z3568,Z7658,Z264⟩,⟨Z1090,(R Z4844 u78 78),Z1090,Z1090⟩,⟨(R u53 Z1879 53),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,Z6518,Z2668,Z2668⟩⟩,⟨⟨(R Z487 u78 78),Z3741,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5168 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z5780,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2817 53),Z6783,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z664,(R Z4022 u78 78),Z664,Z664⟩,⟨(R Z1419 u32 32),Z5389,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,Z5982,Z2267,Z2267⟩,⟨(R u121 Z3039 121),Z7066,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3413,Z7365,(R u68 (R u65 Z117 65) 68)⟩,⟨Z958,Z4656,Z958,Z958⟩,⟨Z1729,(R (R Z5598 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6306,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩⟩,⟨⟨(R u79 Z327 79),Z3596,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1120,(R Z4871 u78 78),Z1120,Z1120⟩,⟨(R Z1947 u40 40),Z5680,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2715 u120 120),Z6602,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z543,Z3806,Z543,Z543⟩,⟨Z1310,(R (R Z5239 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2160,Z5808,Z2160,Z2160⟩,⟨(R Z2882 u40 40),Z6839,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z736 79),Z4150,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1470,Z5424,Z1470,Z1470⟩,⟨Z2294,Z6046,Z2294,Z2294⟩,⟨(R (R Z3100 u122 122) u128 128),Z7108,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3456,Z7440,(R u68 Z167 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1768,(R (R Z5615 u32 32) u96 96),Z1768,Z1768⟩,⟨(R u104 Z2495 104),Z6374,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u68 Z377 68),Z3651,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1153,(R Z4895 u78 78),Z1153,Z1153⟩,⟨Z1990,Z5729,Z1990,Z1990⟩,⟨(R u117 Z2740 117),Z6732,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3861,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1338 u122 122),(R Z5288 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2188 u122 122),(R Z5839 u120 120),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2941 121),Z6896,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z758,Z4290,Z758,Z758⟩,⟨Z1506,Z5478,Z1506,Z1506⟩,⟨Z2351,Z6122,Z2351,Z2351⟩,⟨Z3204,Z7150,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R Z3287 u32 32) 64),Z7228,(R u65 Z21 65)⟩,⟨Z873,(R (R (R Z4453 u32 32) u96 96) u120 120),Z873,Z873⟩,⟨Z1564,(R (R Z5520 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2379,Z6186,Z2379,Z2379⟩⟩,⟨⟨(R u65 Z219 65),Z3533,Z7518,(R u65 Z219 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),(R (R Z5635 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,Z6474,Z2613,Z2613⟩⟩,⟨⟨Z436,Z3721,Z436,Z436⟩,⟨(R Z1207 u32 32),(R (R Z5121 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u104 Z2080 104) u120 120),Z5767,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u53 Z2763 53),Z6766,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z650 u78 78),(R Z3978 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1389,(R (R Z5349 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2243,Z5867,Z2243,Z2243⟩,⟨(R u57 Z3010 57),Z7049,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3359,Z7315,(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,Z4504,Z914,Z914⟩,⟨(R Z1601 u96 96),Z5585,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 Z2433 111),Z6250,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3577,Z7733,(R Z279 u78 78)⟩,⟨Z1098,(R Z4852 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1900 117),(R (R Z5651 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2675,Z6538,Z2675,Z2675⟩⟩,⟨⟨(R Z492 u78 78),Z3775,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5189 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z5786,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2821 53),Z6791,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z668,(R Z4028 u78 78),Z668,Z668⟩,⟨Z1429,(R Z5399 u120 120),Z1429,Z1429⟩,⟨Z2274,Z5998,Z2274,Z2274⟩,⟨(R u64 Z3057 64),Z7072,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3420,Z7411,(R u4 Z153 4)⟩,⟨Z967,Z4681,Z967,Z967⟩,⟨Z1738,(R (R Z5602 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2454,Z6318,Z2454,Z2454⟩⟩,⟨⟨(R u4 Z339 4),Z3613,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1125,(R (R Z4879 u78 78) u120 120),Z1125,Z1125⟩,⟨(R u104 Z1952 104),Z5687,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2722 53),Z6634,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3826,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1315,(R (R Z5244 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2164,Z5815,Z2164,Z2164⟩,⟨(R u57 Z2920 57),Z6846,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4178,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1474,(R (R Z5434 u32 32) u96 96),Z1474,Z1474⟩,⟨(R Z2318 u47 47),Z6062,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7113,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3471,Z7448,(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R Z4793 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R (R Z5619 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3675,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1161,(R (R Z4900 u78 78) u120 120),Z1161,Z1161⟩,⟨(R u111 (R u104 Z2005 104) 111),Z5737,(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,⟨(R u117 Z2744 117),Z6736,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3873,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1346,Z5297,Z1346,Z1346⟩,⟨Z2204,Z5845,Z2204,Z2204⟩,⟨(R (R u121 Z2945 121) u122 122),Z6903,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4370 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1510,Z5493,Z1510,Z1510⟩,⟨Z2355,Z6129,Z2355,Z2355⟩,⟨(R Z3208 u128 128),Z7176,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3259 u128 128),Z7189,(R u1 Z6 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4430 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1531,(R (R Z5509 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2360,Z6149,Z2360,Z2360⟩⟩,⟨⟨(R u1 Z176 1),Z3491,Z7464,(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R Z4799 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,(R (R Z5624 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6422,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z401 1),Z3683,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1177,(R (R Z5075 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u111 (R u104 Z2012 104) 111),Z5753,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u117 Z2752 117),Z6743,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z619,Z3878,Z619,Z619⟩,⟨Z1361,Z5317,Z1361,Z1361⟩,⟨(R u111 Z2220 111),Z5852,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2951 57),Z6917,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,Z7261,(R u65 Z28 65)⟩,⟨Z890,(R (R Z4462 u32 32) u96 96),Z890,Z890⟩,⟨(R (R Z1576 u15 15) u32 32),Z5544,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2388,Z6206,Z2388,Z2388⟩⟩,⟨⟨Z243,Z3545,Z7584,Z243⟩,⟨(R u117 Z1069 117),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),(R (R Z5640 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2646,Z6494,Z2646,Z2646⟩⟩,⟨⟨Z462,Z3729,Z462,Z462⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5126 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z5773,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2788 117),Z6772,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z657,(R (R (R Z3999 u32 32) u78 78) u96 96),Z657,Z657⟩,⟨Z1394,Z5366,Z1394,Z1394⟩,⟨Z2254,Z5954,Z2254,Z2254⟩,⟨(R u57 Z3015 57),Z7057,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨Z88,Z3380,Z7334,Z88⟩,⟨Z935,Z4600,Z935,Z935⟩,⟨(R u65 Z1694 65),(R (R Z5591 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2438 111),Z6274,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R Z303 u15 15),Z3585,Z7778,(R Z303 u15 15)⟩,⟨Z1107,(R Z4863 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1911 117),Z5666,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2694,Z6562,Z2694,Z2694⟩⟩,⟨⟨(R Z518 u15 15),Z3787,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u121 Z1280 121),Z5215,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z5795,Z2136,Z2136⟩,⟨(R u117 Z2846 117),Z6820,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z675,(R Z4039 u78 78),Z675,Z675⟩,⟨(R Z1442 u96 96),(R Z5408 u120 120),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2284,Z6013,Z2284,Z2284⟩,⟨Z3072,Z7083,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3428,Z7425,(R u68 Z160 68)⟩,⟨(R u4 Z976 4),(R Z4752 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1755,(R (R Z5608 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u111 Z2481 111),Z6342,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u68 Z361 68),Z3637,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1132,(R Z4886 u78 78),Z1132,Z1132⟩,⟨(R u104 Z1963 104),(R Z5704 u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2729 53),Z6694,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3835,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1322,Z5261,Z1322,Z1322⟩,⟨Z2175,Z5822,Z2175,Z2175⟩,⟨(R u57 Z2928 57),Z6865,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4228,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1495,(R (R Z5440 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u111 Z2325 111),Z6094,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7128,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3269 64),Z7195,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z4440 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5513 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2364,Z6162,Z2364,Z2364⟩⟩,⟨⟨(R u1 Z186 1),Z3500,Z7479,(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,Z6449,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z421 65),Z3710,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1181,Z5114,Z1181,Z1181⟩,⟨(R u104 Z2060 104),Z5759,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2756 53),Z6751,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z623 u15 15),Z3882,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1370,(R (R Z5341 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u111 Z2226 111),(R Z5858 u120 120),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2955 57),Z6948,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,Z7297,(R u65 Z32 65)⟩,⟨Z899,(R (R Z4467 u32 32) u96 96),Z899,Z899⟩,⟨(R u79 Z1593 79),Z5557,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2398 u78 78),Z6226,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z251,Z3550,Z7648,Z251⟩,⟨Z1082,(R Z4841 u78 78),Z1082,Z1082⟩,⟨(R u68 Z1864 68),(R (R Z5644 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,Z6513,Z2665,Z2665⟩⟩,⟨⟨Z470,Z3737,Z470,Z470⟩,⟨(R u57 Z1239 57),Z5149,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z5777,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2808 53),Z6780,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z661,(R Z4010 u78 78),Z661,Z661⟩,⟨(R Z1415 u32 32),Z5380,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,Z5970,Z2264,Z2264⟩,⟨(R u121 Z3029 121),Z7061,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3386,Z7348,(R u4 (R u1 Z92 1) 4)⟩,⟨Z942,Z4650,Z942,Z942⟩,⟨Z1706,(R (R Z5595 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6294,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩⟩,⟨⟨Z310,Z3593,Z310,Z310⟩,⟨Z1116,(R Z4868 u78 78),Z1116,Z1116⟩,⟨Z1924,Z5670,Z1924,Z1924⟩,⟨Z2707,Z6586,Z2707,Z2707⟩⟩,⟨⟨(R u79 Z532 79),Z3799,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1300,(R (R Z5236 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2154,Z5801,Z2154,Z2154⟩,⟨(R u64 Z2864 64),Z6827,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4138 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1447,(R Z5414 u120 120),Z1447,Z1447⟩,⟨Z2290,Z6030,Z2290,Z2290⟩,⟨Z3088,Z7095,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3445,Z7432,(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R Z4778 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1763,(R (R Z5612 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u111 Z2487 111),Z6362,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u68 Z371 68),Z3644,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1143,(R Z4891 u78 78),Z1143,Z1143⟩,⟨Z1968,Z5722,Z1968,Z1968⟩,⟨(R u53 Z2736 53),Z6720,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3841,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1331,(R Z5281 u120 120),Z1331,Z1331⟩,⟨(R Z2185 u122 122),(R Z5834 u120 120),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2938 121),Z6887,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4274,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1499,Z5466,Z1499,Z1499⟩,⟨Z2348,Z6114,Z2348,Z2348⟩,⟨(R u64 Z3173 64),Z7141,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3276 64),Z7202,(R u1 Z17 1)⟩,⟨Z864,(R (R Z4448 u32 32) u96 96),Z864,Z864⟩,⟨(R Z1551 u78 78),(R (R (R Z5517 u32 32) u96 96) u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2368,Z6178,Z2368,Z2368⟩⟩,⟨⟨(R u65 Z208 65),Z3527,Z7503,(R u65 Z208 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4828 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),(R (R Z5632 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2608 u122 122),Z6458,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z3716,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,(R (R Z5118 u32 32) u96 96),Z1198,Z1198⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5764 u120 120),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u53 Z2760 53),Z6760,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z640 79),Z3886,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1375,(R (R Z5345 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u111 Z2234 111),(R Z5864 u120 120),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3001 57),Z7041,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3353,Z7302,(R u4 (R u1 Z36 1) 4)⟩,⟨Z908,Z4492,Z908,Z908⟩,⟨Z1597,(R Z5568 u120 120),Z1597,Z1597⟩,⟨(R u111 Z2430 111),Z6238,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨Z270,Z3569,Z7660,Z270⟩,⟨Z1093,(R (R Z4845 u78 78) u120 120),Z1093,Z1093⟩,⟨(R u53 Z1885 53),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2669,Z6520,Z2669,Z2669⟩⟩,⟨⟨(R Z488 u78 78),Z3749,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1265 121),Z5171,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),(R Z5783 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2818 53),Z6784,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z665,(R Z4024 u78 78),Z665,Z665⟩,⟨(R Z1420 u32 32),(R Z5393 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2268,Z5986,Z2268,Z2268⟩,⟨(R u121 Z3040 121),Z7069,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3415,Z7366,(R u68 (R u65 Z118 65) 68)⟩,⟨Z961,Z4668,Z961,Z961⟩,⟨Z1734,(R (R Z5599 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6310,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩⟩,⟨⟨Z330,Z3609,Z330,Z330⟩,⟨Z1122,(R Z4874 u78 78),Z1122,Z1122⟩,⟨(R Z1948 u40 40),(R Z5683 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2716,Z6610,Z2716,Z2716⟩⟩,⟨⟨Z546,Z3808,Z546,Z546⟩,⟨Z1311,(R (R Z5240 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2161,Z5810,Z2161,Z2161⟩,⟨(R u57 Z2916 57),Z6840,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4158,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1471,(R (R Z5431 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨(R (R Z3101 u122 122) u128 128),Z7109,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3458,Z7442,(R u68 Z168 68)⟩,⟨(R u4 Z990 4),(R Z4789 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1782,(R (R Z5616 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u104 Z2498 104),Z6382,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3652,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1155,(R Z4896 u78 78),Z1155,Z1155⟩,⟨(R (R Z1998 u40 40) u47 47),Z5731,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u117 Z2741 117),Z6733,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3862,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1339 u122 122),Z5291,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2189,Z5841,Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z6897,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z771,Z4302,Z771,Z771⟩,⟨Z1507,Z5480,Z1507,Z1507⟩,⟨Z2352,Z6123,Z2352,Z2352⟩,⟨(R (R Z3205 u122 122) u128 128),Z7156,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z7230,(R u65 Z22 65)⟩,⟨Z882,(R (R (R Z4454 u32 32) u96 96) u120 120),Z882,Z882⟩,⟨Z1566,Z5529,Z1566,Z1566⟩,⟨Z2380,Z6187,Z2380,Z2380⟩⟩,⟨⟨Z225,Z3534,Z7522,Z225⟩,⟨(R u117 Z1062 117),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5636 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2623,Z6478,Z2623,Z2623⟩⟩,⟨⟨Z440,Z3722,Z440,Z440⟩,⟨Z1209,(R (R Z5122 u32 32) u96 96),Z1209,Z1209⟩,⟨(R (R u104 Z2081 104) u120 120),Z5768,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u117 Z2784 117),Z6767,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z653,(R Z3986 u78 78),Z653,Z653⟩,⟨Z1390,(R (R Z5350 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2244,(R Z5869 u120 120),Z2244,Z2244⟩,⟨(R u57 Z3011 57),Z7051,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3372,Z7316,(R u68 (R u65 Z62 65) 68)⟩,⟨Z915,Z4562,Z915,Z915⟩,⟨(R u1 Z1663 1),(R (R Z5587 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6254,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3579,Z7737,(R Z280 u78 78)⟩,⟨Z1100,(R Z4859 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1903 117),(R (R Z5652 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,Z6542,Z2677,Z2677⟩⟩,⟨⟨Z493,Z3778,Z493,Z493⟩,⟨(R u121 Z1274 121),Z5191,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z5787,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2822 53),Z6794,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z669,(R Z4031 u78 78),Z669,Z669⟩,⟨Z1430,Z5403,Z1430,Z1430⟩,⟨Z2276,Z6002,Z2276,Z2276⟩,⟨Z3062,Z7073,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3422,Z7412,(R u4 Z154 4)⟩,⟨Z968,Z4682,Z968,Z968⟩,⟨Z1743,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1743,Z1743⟩,⟨(R u64 Z2466 64),Z6322,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3620,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1126,(R Z4881 u78 78),Z1126,Z1126⟩,⟨(R u104 Z1954 104),Z5688,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2723 53),Z6638,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3827,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1316,(R (R Z5245 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2166,Z5817,Z2166,Z2166⟩,⟨(R u57 Z2921 57),Z6851,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4182,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1476,(R (R Z5435 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2319 u47 47),Z6070,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7114,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3472,Z7449,(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),(R Z4794 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,(R (R Z5620 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6406,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3677,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1163,(R Z4901 u78 78),Z1163,Z1163⟩,⟨(R u104 Z2007 104),Z5740,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2745 117),Z6737,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3874,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1347,Z5302,Z1347,Z1347⟩,⟨(R Z2210 u47 47),Z5846,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2947 57),Z6904,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4372 u32 32) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1517,Z5494,Z1517,Z1517⟩,⟨Z2356,Z6130,Z2356,Z2356⟩,⟨Z3211,Z7177,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3265 64),Z7190,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z4432 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1533,(R (R Z5510 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2361,Z6150,Z2361,Z2361⟩⟩,⟨⟨(R u1 Z180 1),Z3493,Z7466,(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1816,(R (R Z5625 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2560,Z6430,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z402 1),Z3684,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1178,(R (R Z5089 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u104 Z2013 104),Z5755,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2753,Z6744,Z2753,Z2753⟩⟩,⟨⟨(R Z620 u15 15),Z3879,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1363,(R (R Z5327 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u111 Z2221 111),Z5854,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2952 57),Z6934,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,Z7293,(R u65 Z29 65)⟩,⟨Z894,(R (R Z4464 u32 32) u96 96),Z894,Z894⟩,⟨Z1590,Z5550,Z1590,Z1590⟩,⟨Z2391,Z6214,Z2391,Z2391⟩⟩,⟨⟨Z248,Z3546,Z7633,Z248⟩,⟨Z1070,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨(R u68 Z1860 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2660,Z6498,Z2660,Z2660⟩⟩,⟨⟨Z464,Z3732,Z464,Z464⟩,⟨(R (R Z1233 u96 96) u120 120),Z5128,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2091 57),Z5774,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2789 117),Z6774,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z658,(R (R (R Z4000 u32 32) u78 78) u96 96),Z658,Z658⟩,⟨Z1396,Z5372,Z1396,Z1396⟩,⟨Z2256,Z5958,Z2256,Z2256⟩,⟨(R u121 Z3026 121),Z7058,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3382,Z7338,(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,Z4604,Z938,Z938⟩,⟨(R u65 Z1698 65),(R (R Z5592 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2439 111),Z6278,(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨Z304,Z3586,Z7787,Z304⟩,⟨Z1110,(R (R Z4864 u78 78) u120 120),Z1110,Z1110⟩,⟨(R u117 Z1913 117),Z5667,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2700,Z6570,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z525 79),Z3789,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1282,(R (R Z5222 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2147,Z5796,Z2147,Z2147⟩,⟨(R u117 Z2847 117),Z6821,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z676,(R Z4040 u78 78),Z676,Z676⟩,⟨(R Z1443 u96 96),Z5409,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2285,Z6014,Z2285,Z2285⟩,⟨Z3076,Z7085,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3430,Z7426,(R u68 Z161 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1760,(R (R Z5609 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u111 (R u104 Z2482 104) 111),Z6350,(R u111 (R u104 Z2482 104) 111),(R u111 (R u104 Z2482 104) 111)⟩⟩,⟨⟨(R u68 Z365 68),Z3639,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1134,(R Z4887 u78 78),Z1134,Z1134⟩,⟨(R u104 Z1964 104),Z5708,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2731 53),Z6716,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3837,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1325,Z5266,Z1325,Z1325⟩,⟨Z2177,Z5823,Z2177,Z2177⟩,⟨(R u57 Z2929 57),Z6874,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4236,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1496,(R (R Z5441 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2328,Z6102,Z2328,Z2328⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7129,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3270 64),Z7197,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z4442 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1548 u96 96),(R (R Z5514 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2365,Z6164,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z202 65),Z3501,Z7484,(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),(R Z4820 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R (R Z5629 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,Z6450,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z422 65),Z3712,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R (R Z5115 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u104 Z2061 104),Z5760,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2757 53),Z6752,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z637 79),Z3883,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1372,(R (R Z5342 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u111 Z2228 111),(R Z5859 u120 120),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2956 57),Z6949,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,Z7298,(R u65 Z33 65)⟩,⟨Z901,(R (R Z4468 u32 32) u96 96),Z901,Z901⟩,⟨Z1594,Z5558,Z1594,Z1594⟩,⟨(R Z2400 u78 78),Z6228,(R Z2400 u78 78),(R Z2400 u78 78)⟩⟩,⟨⟨Z253,Z3563,Z7652,Z253⟩,⟨Z1087,(R Z4842 u78 78),Z1087,Z1087⟩,⟨Z1871,(R (R Z5645 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2666,Z6514,Z2666,Z2666⟩⟩,⟨⟨Z476,Z3738,Z476,Z476⟩,⟨(R u57 Z1242 57),Z5156,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),Z5778,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2809 53),Z6781,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z662,(R Z4013 u78 78),Z662,Z662⟩,⟨(R Z1417 u32 32),Z5381,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2265,Z5974,Z2265,Z2265⟩,⟨(R u121 Z3036 121),Z7063,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3388,Z7357,(R u68 (R u65 Z115 65) 68)⟩,⟨Z954,Z4652,Z954,Z954⟩,⟨Z1712,(R (R Z5596 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6298,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩⟩,⟨⟨(R u79 Z315 79),Z3594,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1117,(R Z4869 u78 78),Z1117,Z1117⟩,⟨Z1942,Z5671,Z1942,Z1942⟩,⟨(R Z2713 u120 120),Z6588,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z535,Z3801,Z535,Z535⟩,⟨Z1302,(R (R Z5237 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2157,Z5802,Z2157,Z2157⟩,⟨(R u64 Z2868 64),Z6830,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4140 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1450,Z5416,Z1450,Z1450⟩,⟨Z2291,Z6034,Z2291,Z2291⟩,⟨Z3098,Z7096,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3446,Z7435,(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R Z4779 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1764,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1764,Z1764⟩,⟨(R u111 (R u104 Z2489 104) 111),Z6366,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩⟩,⟨⟨(R u68 Z372 68),Z3647,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1146,(R Z4892 u78 78),Z1146,Z1146⟩,⟨Z1975,Z5724,Z1975,Z1975⟩,⟨(R u117 Z2737 117),Z6721,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3854,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1336 u122 122),Z5284,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2186 u122 122),Z5836,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2939 121),Z6888,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4286,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1500,Z5467,Z1500,Z1500⟩,⟨Z2349,Z6118,Z2349,Z2349⟩,⟨(R u64 Z3174 64),Z7145,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3278 64),Z7203,(R u1 Z18 1)⟩,⟨Z869,(R (R Z4450 u32 32) u96 96),Z869,Z869⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5518 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2374,Z6181,Z2374,Z2374⟩⟩,⟨⟨(R u65 Z212 65),Z3530,Z7504,(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),(R (R Z5633 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2610 u122 122),Z6462,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z3718,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u32 32),(R (R Z5119 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u104 Z2078 104),Z5765,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u53 Z2761 53),Z6762,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z641 79),Z3889,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1377,(R (R Z5347 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2239,(R Z5865 u120 120),Z2239,Z2239⟩,⟨(R u57 Z3002 57),Z7042,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3355,Z7303,(R u4 (R u1 Z37 1) 4)⟩,⟨Z911,Z4496,Z911,Z911⟩,⟨(R u79 Z1598 79),Z5571,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6242,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩⟩,⟨⟨(R Z275 u78 78),Z3570,Z7701,(R Z275 u78 78)⟩,⟨Z1095,(R Z4846 u78 78),Z1095,Z1095⟩,⟨(R u53 Z1888 53),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2670,Z6526,Z2670,Z2670⟩⟩,⟨⟨Z490,Z3756,Z490,Z490⟩,⟨(R u121 Z1268 121),(R Z5174 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z5784 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2819 53),Z6788,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z666,(R Z4026 u78 78),Z666,Z666⟩,⟨Z1423,Z5396,Z1423,Z1423⟩,⟨Z2269,Z5990,Z2269,Z2269⟩,⟨(R u121 Z3041 121),Z7070,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3417,Z7399,(R u4 Z144 4)⟩,⟨Z964,Z4674,Z964,Z964⟩,⟨Z1735,(R (R Z5600 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6312,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩⟩,⟨⟨Z334,Z3610,Z334,Z334⟩,⟨Z1123,(R Z4876 u78 78),Z1123,Z1123⟩,⟨Z1949,Z5684,Z1949,Z1949⟩,⟨(R Z2717 u120 120),Z6614,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3809,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1313,(R (R Z5242 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2162,(R Z5811 u120 120),Z2162,Z2162⟩,⟨(R u57 Z2917 57),Z6843,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4162,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1472,(R (R Z5432 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2302,Z6054,Z2302,Z2302⟩,⟨(R Z3102 u122 122),Z7110,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3469,Z7444,(R u68 Z169 68)⟩,⟨(R u68 Z999 68),(R Z4791 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,(R (R Z5617 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2507,Z6386,Z2507,Z2507⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3671,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1158,(R (R Z4898 u78 78) u120 120),Z1158,Z1158⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5734 u120 120),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u117 Z2742 117),Z6734,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3866,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1340 u122 122),Z5293,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2191,Z5842,Z2191,Z2191⟩,⟨(R u121 Z2943 121),Z6899,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z773,(R (R Z4318 u32 32) u96 96),Z773,Z773⟩,⟨Z1508,Z5481,Z1508,Z1508⟩,⟨Z2353,Z6125,Z2353,Z2353⟩,⟨(R (R Z3206 u122 122) u128 128),Z7163,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z7234,(R u65 Z24 65)⟩,⟨Z885,(R (R (R Z4455 u32 32) u96 96) u120 120),Z885,Z885⟩,⟨Z1568,Z5531,Z1568,Z1568⟩,⟨Z2382,Z6190,Z2382,Z2382⟩⟩,⟨⟨Z228,Z3539,Z7535,Z228⟩,⟨(R u117 Z1064 117),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R (R Z5637 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,Z6480,Z2634,Z2634⟩⟩,⟨⟨Z446,Z3725,Z446,Z446⟩,⟨Z1211,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1211,Z1211⟩,⟨(R (R u104 Z2082 104) u120 120),Z5769,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u117 Z2785 117),Z6768,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z654,(R Z3987 u78 78),Z654,Z654⟩,⟨Z1391,(R (R Z5351 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2245,(R Z5870 u120 120),Z2245,Z2245⟩,⟨(R u57 Z3012 57),Z7053,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3373,Z7321,(R u68 (R u65 Z63 65) 68)⟩,⟨Z916,Z4564,Z916,Z916⟩,⟨(R u1 Z1674 1),(R (R Z5588 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u111 Z2435 111),Z6256,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨Z281,Z3581,Z7739,Z281⟩,⟨Z1101,(R Z4860 u78 78),Z1101,Z1101⟩,⟨(R u117 Z1905 117),Z5662,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2680,Z6550,Z2680,Z2680⟩⟩,⟨⟨(R Z514 u15 15),Z3780,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1276 121),(R (R Z5195 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z5789,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2843 117),Z6806,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z670,(R Z4032 u78 78),Z670,Z670⟩,⟨Z1435,(R Z5404 u120 120),Z1435,Z1435⟩,⟨Z2278,Z6009,Z2278,Z2278⟩,⟨(R u64 Z3069 64),Z7077,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3424,Z7419,(R u4 Z156 4)⟩,⟨Z969,Z4697,Z969,Z969⟩,⟨Z1744,(R (R Z5605 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2467,Z6330,Z2467,Z2467⟩⟩,⟨⟨(R u4 Z345 4),Z3621,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1127,(R Z4883 u78 78),Z1127,Z1127⟩,⟨Z1955,(R Z5689 u120 120),Z1955,Z1955⟩,⟨(R u53 Z2724 53),Z6646,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3829,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1317,(R (R Z5246 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2169,Z5818,Z2169,Z2169⟩,⟨(R u57 Z2922 57),Z6852,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4202 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1478,(R (R Z5436 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2320,Z6074,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7116,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3486,Z7451,(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R (R Z4795 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6410,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z3679,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1172,(R Z4902 u78 78),Z1172,Z1172⟩,⟨(R u111 (R u104 Z2008 104) 111),Z5746,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u117 Z2747 117),Z6738,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,⟨Z1349,Z5306,Z1349,Z1349⟩,⟨(R Z2212 u47 47),(R Z5847 u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2948 57),Z6905,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4396,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1518,Z5496,Z1518,Z1518⟩,⟨Z2357,Z6134,Z2357,Z2357⟩,⟨(R Z3237 u47 47),Z7183,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3266 64),Z7191,(R u1 Z9 1)⟩,⟨Z833,(R (R Z4434 u32 32) u96 96),Z833,Z833⟩,⟨Z1535,(R (R Z5511 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2362,Z6154,Z2362,Z2362⟩⟩,⟨⟨(R u1 Z181 1),Z3495,Z7470,(R u1 Z181 1)⟩,⟨(R u68 Z1016 68),(R Z4806 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1817,(R (R Z5626 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2576,Z6434,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z415 65),Z3707,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1179,(R (R Z5102 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u111 Z2021 111),Z5756,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2754 53),Z6746,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z621 u15 15),Z3880,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1367,Z5339,Z1367,Z1367⟩,⟨(R u111 Z2222 111),Z5855,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2953 57),Z6941,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3333,Z7294,(R u65 Z30 65)⟩,⟨Z895,(R (R Z4465 u32 32) u96 96),Z895,Z895⟩,⟨(R u79 Z1591 79),(R Z5555 u120 120),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2396 u78 78),Z6218,(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨Z249,Z3547,Z7639,Z249⟩,⟨Z1076,(R Z4839 u78 78),Z1076,Z1076⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5642 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2661,Z6502,Z2661,Z2661⟩⟩,⟨⟨Z465,Z3733,Z465,Z465⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5134 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2093 57),(R Z5775 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2806,Z6775,Z2806,Z2806⟩⟩,⟨⟨Z659,(R Z4002 u78 78),Z659,Z659⟩,⟨Z1397,Z5374,Z1397,Z1397⟩,⟨Z2258,Z5962,Z2258,Z2258⟩,⟨(R u121 Z3027 121),Z7059,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3384,Z7339,(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,Z4622,Z940,Z940⟩,⟨(R u65 Z1700 65),(R (R Z5593 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6280,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩⟩,⟨⟨(R Z306 u15 15),Z3589,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1113,(R Z4865 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1914 117),(R Z5668 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2701,Z6574,Z2701,Z2701⟩⟩,⟨⟨Z529,Z3791,Z529,Z529⟩,⟨Z1288,Z5228,Z1288,Z1288⟩,⟨Z2149,(R Z5798 u120 120),Z2149,Z2149⟩,⟨(R u117 Z2848 117),Z6822,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z677,(R Z4044 u78 78),Z677,Z677⟩,⟨(R Z1445 u96 96),Z5411,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2287,Z6022,Z2287,Z2287⟩,⟨Z3086,Z7087,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3441,Z7427,(R u68 Z162 68)⟩,⟨(R u4 Z980 4),(R Z4763 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1761,(R (R Z5610 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u111 Z2484 111),Z6354,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u68 Z366 68),Z3641,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1135,(R Z4889 u78 78),Z1135,Z1135⟩,⟨(R u104 Z1965 104),Z5716,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2732 53),Z6717,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3839,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1326,Z5267,Z1326,Z1326⟩,⟨Z2180,(R Z5824 u120 120),Z2180,Z2180⟩,⟨(R u121 Z2936 121),Z6879,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4262 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1497,(R (R Z5442 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u111 Z2334 111),Z6106,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7132,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3272 64),Z7198,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z4444 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5515 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2366,Z6170,Z2366,Z2366⟩⟩,⟨⟨(R u65 Z206 65),Z3503,Z7489,(R u65 Z206 65)⟩,⟨(R u53 Z1036 53),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1828 4),(R (R Z5630 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2602,Z6453,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z424 65),Z3713,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1186,(R (R Z5116 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u104 Z2067 104),Z5761,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u53 Z2758 53),Z6753,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z638 79),Z3884,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1373,(R (R Z5343 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u111 Z2232 111),Z5860,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z2999,Z7038,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,Z7299,(R u65 Z34 65)⟩,⟨Z903,Z4474,Z903,Z903⟩,⟨(R u79 Z1595 79),Z5564,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 Z2428 111),Z6234,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨Z254,Z3566,Z7656,Z254⟩,⟨Z1088,(R Z4843 u78 78),Z1088,Z1088⟩,⟨(R u53 Z1874 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2667,Z6515,Z2667,Z2667⟩⟩,⟨⟨Z482,Z3739,Z482,Z482⟩,⟨(R u57 Z1244 57),Z5164,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2112 121),(R Z5779 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2810 53),Z6782,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z663,(R Z4016 u78 78),Z663,Z663⟩,⟨Z1418,Z5387,Z1418,Z1418⟩,⟨Z2266,Z5978,Z2266,Z2266⟩,⟨(R u121 Z3038 121),Z7064,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3412,Z7358,(R u68 (R u65 Z116 65) 68)⟩,⟨Z956,Z4654,Z956,Z956⟩,⟨Z1726,(R (R Z5597 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u111 Z2444 111),Z6302,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u79 Z321 79),Z3595,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1119,(R Z4870 u78 78),Z1119,Z1119⟩,⟨(R Z1945 u40 40),Z5675,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2714 u120 120),Z6594,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u79 Z538 79),Z3803,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1305,(R (R Z5238 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2159,Z5804,Z2159,Z2159⟩,⟨(R u64 Z2877 64),Z6834,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4142,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1469,(R (R Z5418 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2293,Z6042,Z2293,Z2293⟩,⟨(R (R Z3099 u122 122) u128 128),Z7107,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3451,Z7439,(R u68 Z166 68)⟩,⟨(R u4 Z987 4),(R (R Z4780 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,(R (R Z5614 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u104 Z2491 104),Z6370,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3649,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1151,(R (R Z4894 u78 78) u120 120),Z1151,Z1151⟩,⟨Z1977,Z5725,Z1977,Z1977⟩,⟨(R u117 Z2738 117),Z6726,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3860,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1337 u122 122),Z5285,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2187 u122 122),Z5838,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2940 121),Z6889,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4288,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1505,Z5468,Z1505,Z1505⟩,⟨Z2350,Z6121,Z2350,Z2350⟩,⟨Z3183,Z7148,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3281 64),Z7213,(R u65 Z20 65)⟩,⟨Z871,(R (R Z4452 u32 32) u96 96),Z871,Z871⟩,⟨Z1553,(R (R Z5519 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2377,Z6182,Z2377,Z2377⟩⟩,⟨⟨(R u65 Z218 65),Z3531,Z7508,(R u65 Z218 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1839 u40 40),(R (R (R Z5634 u32 32) u96 96) u120 120),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2611 u122 122),Z6466,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z3719,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1204 u32 32),(R (R Z5120 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R u104 Z2079 104) u120 120),Z5766,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u53 Z2762 53),Z6764,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z645,(R (R Z3923 u32 32) u96 96),Z645,Z645⟩,⟨Z1388,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1388,Z1388⟩,⟨Z2242,Z5866,Z2242,Z2242⟩,⟨(R u57 Z3003 57),Z7048,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3357,Z7305,(R u4 (R u1 Z38 1) 4)⟩,⟨Z913,Z4502,Z913,Z913⟩,⟨(R u79 Z1599 79),(R Z5583 u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 Z2432 111),Z6246,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3575,Z7723,(R Z276 u78 78)⟩,⟨Z1097,(R Z4847 u78 78),Z1097,Z1097⟩,⟨(R u53 Z1891 53),(R (R Z5650 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2671,Z6534,Z2671,Z2671⟩⟩,⟨⟨(R Z491 u78 78),Z3763,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5179 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R Z5785 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2820 53),Z6789,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z667,(R Z4027 u78 78),Z667,Z667⟩,⟨Z1424,Z5398,Z1424,Z1424⟩,⟨Z2271,Z5994,Z2271,Z2271⟩,⟨Z3052,Z7071,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3418,Z7407,(R u4 Z152 4)⟩,⟨Z966,Z4676,Z966,Z966⟩,⟨Z1736,(R (R Z5601 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u111 Z2448 111),Z6314,(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨(R u4 Z335 4),Z3611,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1124,(R Z4877 u78 78),Z1124,Z1124⟩,⟨(R Z1950 u40 40),Z5685,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2718 u120 120),Z6622,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z551 4),Z3823,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1314,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1314,Z1314⟩,⟨Z2163,(R Z5813 u120 120),Z2163,Z2163⟩,⟨(R u57 Z2918 57),Z6844,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4166,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1473,(R (R Z5433 u32 32) u96 96),Z1473,Z1473⟩,⟨(R Z2316 u47 47),Z6058,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7111,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3470,Z7445,(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),(R Z4792 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,(R (R Z5618 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6394,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z387,Z3674,Z387,Z387⟩,⟨Z1160,(R (R Z4899 u78 78) u120 120),Z1160,Z1160⟩,⟨(R Z2003 u47 47),Z5736,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2743 117),Z6735,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3868,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1341,(R Z5294 u120 120),Z1341,Z1341⟩,⟨Z2198,(R Z5843 u120 120),Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z6902,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4320 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1509,(R Z5490 u120 120),Z1509,Z1509⟩,⟨Z2354,Z6126,Z2354,Z2354⟩,⟨(R (R Z3207 u122 122) u128 128),Z7173,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,Z7236,(R u65 Z25 65)⟩,⟨Z887,(R (R (R Z4456 u32 32) u96 96) u120 120),Z887,Z887⟩,⟨Z1571,Z5540,Z1571,Z1571⟩,⟨Z2385,Z6194,Z2385,Z2385⟩⟩,⟨⟨Z237,Z3540,Z7542,Z237⟩,⟨(R u117 Z1065 117),(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,Z6486,Z2635,Z2635⟩⟩,⟨⟨Z459,Z3726,Z459,Z459⟩,⟨(R Z1229 u96 96),(R (R Z5124 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2083,(R Z5770 u120 120),Z2083,Z2083⟩,⟨(R u117 Z2786 117),Z6769,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z655,(R (R (R Z3997 u32 32) u78 78) u96 96),Z655,Z655⟩,⟨Z1392,Z5353,Z1392,Z1392⟩,⟨Z2246,Z5903,Z2246,Z2246⟩,⟨(R u57 Z3013 57),Z7055,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3375,Z7332,(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,Z4566,Z917,Z917⟩,⟨Z1680,(R (R Z5589 u32 32) u96 96),Z1680,Z1680⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6262,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩⟩,⟨⟨Z291,Z3582,Z7759,Z291⟩,⟨Z1102,(R Z4861 u78 78),Z1102,Z1102⟩,⟨(R u117 Z1907 117),Z5664,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2690,Z6554,Z2690,Z2690⟩⟩,⟨⟨(R Z515 u15 15),Z3782,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1277 121),Z5207,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z5793,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2844 117),Z6818,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z671,(R (R Z4035 u78 78) u120 120),Z671,Z671⟩,⟨Z1436,Z5405,Z1436,Z1436⟩,⟨Z2280,Z6010,Z2280,Z2280⟩,⟨(R u64 Z3070 64),Z7078,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3425,Z7423,(R u4 Z157 4)⟩,⟨Z970,Z4704,Z970,Z970⟩,⟨Z1749,(R (R Z5606 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u64 Z2470 64),Z6334,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u4 Z346 4),Z3632,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1128,(R Z4884 u78 78),Z1128,Z1128⟩,⟨Z1959,Z5691,Z1959,Z1959⟩,⟨(R u53 Z2725 53),Z6674,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3830,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1319,(R Z5254 u120 120),Z1319,Z1319⟩,⟨Z2171,(R Z5819 u120 120),Z2171,Z2171⟩,⟨(R u57 Z2926 57),Z6856,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4204 u32 32) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1479,(R (R Z5438 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2321 u47 47),Z6082,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7119,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3488,Z7456,(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R Z4796 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1813,(R (R Z5622 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6414,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z3680,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1174,(R (R Z5060 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u104 Z2010 104),(R Z5749 u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2748 117),Z6739,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z606,Z3876,Z606,Z606⟩,⟨Z1353,Z5311,Z1353,Z1353⟩,⟨(R Z2215 u47 47),(R Z5848 u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2949 57),Z6910,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4422 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1519,Z5500,Z1519,Z1519⟩,⟨Z2358,Z6138,Z2358,Z2358⟩,⟨(R u111 Z3256 111),Z7184,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33962 ok33962)
