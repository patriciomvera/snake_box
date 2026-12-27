import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s32062 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 6493947546356924235790) (lf 90117)) (node (lf 56628540203047) (lf 138547391594580) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167947789) (lf 8265069182209072152622) (lf 5167947789) (lf 5167947789)) (node (lf 13282128667113555558440) (lf 9372062999808240975958) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 3285391) (lf 747685503234785312) (lf 1006739467)) (node (lf 1071953480082866342) (lf 125351036813340) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134467) (lf 9150566944242804670516) (lf 14430134467) (lf 14430134467)) (node (lf 17114718383) (lf 1130494775464869902) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 100064484048940) (lf 14161207443) (lf 14161207443)) (node (lf 1482921) (lf 981897974504865820) (lf 1482921) (lf 1482921)) (node (lf 1794139) (lf 8043708259921224646714) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 1130506871569350692) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093878299) (lf 1008906381015384118) (lf 4093878299) (lf 4093878299)) (node (lf 1026930679425286276) (lf 1116994970222805036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510338129) (lf 9372081008709192351820) (lf 6510338129) (lf 6510338129)) (node (lf 3293449) (lf 1044959922079203408) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3408207) (lf 693635710636474388) (lf 1597579)) (node (lf 1384489) (lf 1008926172358901850) (lf 1384489) (lf 1384489)) (node (lf 52232238784583) (lf 8486511175887282241582) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150634525732254580904) (lf 9372081016405773746266) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 7231916400593078714404) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 1135002771930857500) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 8264979114614571089974) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023669) (lf 1022408384810631188) (lf 2023669) (lf 2023669))) (node (node (lf 10256777027746147745798) (lf 139647037456428) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126003273486450858) (lf 1026938369496236060) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8389353557) (lf 8486484160886587736122) (lf 8389353557) (lf 8389353557)) (node (lf 16712114393) (lf 1022435873809694758) (lf 16712114393) (lf 16712114393))) (node (node (lf 14966595727) (lf 981886982274367546) (lf 14966595727) (lf 14966595727)) (node (lf 8486430125394151096454) (lf 136347495596076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332287299617) (lf 9298140911126400680014) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 7969660049559096819724) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3277145) (lf 7674584206371291693076) (lf 581639)) (node (lf 1908905) (lf 1135030260326170720) (lf 1908905) (lf 1908905)) (node (lf 131406606491847) (lf 8264979113515059462196) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056395) (lf 9372081021903331885156) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 98965106622492) (lf 8191201142220318539824) (lf 1140973581)) (node (lf 11363716799950764785700) (lf 918834384642424860) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804250415255) (lf 8043744286519220420662) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1130506870629826582) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 1116988374025961518) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 1135032458745249820) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034775) (lf 9372080998813587701818) (lf 53332690034775) (lf 53332690034775)) (node (lf 139105000128748) (lf 1130511271226540092) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10625756950164750401552) (lf 1008918475643289676) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027399367) (lf 1035951066443415596) (lf 14027399367) (lf 14027399367)) (node (lf 1876195) (lf 1035947767908483156) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 720652910354235404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3359079) (lf 6125039693076896153626) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 1144040758250029158) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206735) (lf 9298086853637220974644) (lf 15101206735) (lf 15101206735)) (node (lf 16980484301) (lf 1022420478901846028) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026940557) (lf 125353251864604) (lf 8560262135479863541828) (lf 14026940557)) (node (lf 34638307581975) (lf 1026922976333217820) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 9371972910223507357750) (lf 66526963769429) (lf 66526963769429)) (node (lf 1135043461982748852) (lf 1022413883174158368) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14698111123) (lf 1026919680147488820) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 837768490630152236) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 9298122895628379537484) (lf 123710025162959) (lf 123710025162959)) (node (lf 8389599329) (lf 138001997414462) (lf 8389599329) (lf 8389599329))) (node (node (lf 8338730055520019054755) (lf 1035941172919189582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521035) (lf 9297969756748374245422) (lf 6107521035) (lf 6107521035)) (node (lf 9003074083391570215076) (lf 1144050653250650196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244337) (lf 7674692288364302270476) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 6936723447322287325198) (lf 286739)) (node (lf 88859811120685952419553286) (lf 981902375437156438) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323589) (lf 1008901980485746734) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835916005) (lf 9150593986731289870426) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9597722763) (lf 3424627) (lf 8191201133424225517600) (lf 9597722763)) (node (lf 1071952929991475342) (lf 810743593928343580) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 981902380672499858) (lf 8486511179185817124916) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15638077617) (lf 124804099719182) (lf 15638077617) (lf 15638077617))) (node (node (lf 46732801155093) (lf 8926167084) (lf 46732801155093) (lf 46732801155093)) (node (lf 2039961) (lf 1135020364117164060) (lf 2039961) (lf 2039961)) (node (lf 122610245066907) (lf 981886979388637242) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577650871) (lf 1022435873675477028) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537319477261) (lf 1035927978779656246) (lf 33537319477261) (lf 33537319477261)) (node (lf 47834058006599) (lf 1008918473160097836) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338137) (lf 1026933971449708622) (lf 6510338137) (lf 6510338137)) (node (lf 3244301) (lf 5460875833932270125068) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 6051252713483388846100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1117012563281772634) (lf 3288670245) (lf 3288670245)) (node (lf 43435743043599) (lf 8486529190285791756334) (lf 43435743043599) (lf 43435743043599)) (node (lf 109412288176133264657432618) (lf 9371972933313251541088) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112159850864772) (lf 3408255) (lf 8191201135623248773156) (lf 112159850864772)) (node (lf 12282405043) (lf 918833285130780700) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470487) (lf 8412634131997808754742) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007219) (lf 1130506870495608852) (lf 2007219) (lf 2007219))) (node (node (lf 12282175639) (lf 837765197128482862) (lf 12282175639) (lf 12282175639)) (node (lf 1126002723126591642) (lf 1008926169741606940) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389353501) (lf 8412724206189379584058) (lf 8389353501) (lf 8389353501)) (node (lf 1024123) (lf 124806381420592) (lf 1024123) (lf 1024123))) (node (node (lf 14966513807) (lf 1026922978682372154) (lf 14966513807) (lf 14966513807)) (node (lf 1646665) (lf 1008923970718318636) (lf 1646665) (lf 1646665)) (node (lf 123710025179297) (lf 9371954909019137376334) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 5903651734897633214476) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3473755) (lf 846758097967349780) (lf 1630343)) (node (lf 3959808043) (lf 1035953267547095140) (lf 3959808043) (lf 3959808043)) (node (lf 8781587041621250719886) (lf 918833285667848244) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941613) (lf 138001326563388) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 102263641554972) (lf 7969876248729490063420) (lf 2214731789)) (node (lf 12148170917) (lf 1008906378532012060) (lf 12148170917) (lf 12148170917)) (node (lf 135804653068439) (lf 8265123229802647207990) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566565) (lf 1022435872735952918) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253527) (lf 1144009971924451374) (lf 1253527) (lf 1253527)) (node (lf 138551150198964) (lf 1144040757645852700) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825498701911) (lf 963882476215369804) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 936852083230507068) (lf 2089087) (lf 2089087))) (node (node (lf 15100813457) (lf 1117004866700378188) (lf 15100813457) (lf 15100813457)) (node (lf 14564270277) (lf 1035953265466703916) (lf 14564270277) (lf 14564270277)) (node (lf 1876069) (lf 1026943867054456916) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 6125057699778824273932) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187973) (lf 3506535) (lf 7969714100451206758426) (lf 1187973)) (node (lf 34637904994343) (lf 1144050653854679160) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206733) (lf 1026919677798547508) (lf 15101206733) (lf 15101206733)) (node (lf 7449927727) (lf 1022425976460066828) (lf 7449927727) (lf 7449927727))) (node (node (lf 7674638256168252850316) (lf 126452897726492) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282388631) (lf 1144016568389681180) (lf 12282388631) (lf 12282388631)) (node (lf 136904298930391) (lf 9372080996614564446262) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 137999447212064) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 1135006071070359604) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 1116991671687872556) (lf 14161600707) (lf 14161600707)) (node (lf 17114603743) (lf 9150566957436944203852) (lf 17114603743) (lf 17114603743)) (node (lf 3227907) (lf 138003205521470) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 1144027564110495822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 9150404811357684154414) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798886) (lf 8486484176279750525014) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 972854491232059404) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 846754799432466446) (lf 1335429)) (node (lf 127005875314855) (lf 1026938371710943318) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062963875027697860) (lf 8043744282121173909550) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15638257833) (lf 9150612001129799385178) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403045515) (lf 3252619) (lf 8191291205416773091360) (lf 10403045515)) (node (lf 11879702673) (lf 927837185984806940) (lf 11879702673) (lf 11879702673)) (node (lf 5973385285) (lf 9298185932829023305780) (lf 5973385285) (lf 5973385285)) (node (lf 130857723101360) (lf 1022431474152505358) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 83418980840614172431630340) (lf 125353251864620) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576115755) (lf 123151745450012) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021967331803290) (lf 1116994970223018042) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8121131097) (lf 1130500274633703462) (lf 8121131097) (lf 8121131097))) (node (node (lf 1946329101) (lf 1135007170716205110) (lf 1946329101) (lf 1946329101)) (node (lf 98531217821732469624815622) (lf 113255335444524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338081) (lf 1144027563506171982) (lf 6510338081) (lf 6510338081)) (node (lf 3244303) (lf 5682263784414951669772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3490133) (lf 720657308400746516) (lf 565253)) (node (lf 11879653543) (lf 1144034161046044762) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929432590) (lf 9298276001523035996206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941707) (lf 9298276029010826690656) (lf 1941707) (lf 1941707))) (node (node (lf 9961593105863934074886) (lf 3539327) (lf 792724798043455526) (lf 9961593105863934074886)) (node (lf 12550856883) (lf 981883680853491740) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 8043708257722201391158) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 1022435872601735188) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 95666437783598) (lf 118209782145171) (lf 118209782145171)) (node (lf 68723570860085) (lf 1135026961187029020) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402701) (lf 9371954898024021098554) (lf 8389402701) (lf 8389402701)) (node (lf 2072827) (lf 1022431476434206768) (lf 2072827) (lf 2072827))) (node (node (lf 122056529330318) (lf 1135009369605242938) (lf 122056529330318) (lf 122056529330318)) (node (lf 7047028807) (lf 1144031961552699436) (lf 7047028807) (lf 7047028807)) (node (lf 123709958062240) (lf 981902372551442516) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178785) (lf 6936669403027247153164) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204817) (lf 3318163) (lf 882786895388983316) (lf 204817)) (node (lf 12550758563) (lf 1135032459483644004) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 9150503893848021368884) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 1022398488668962828) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436088337) (lf 113258757996572) (lf 8191327249606954909756) (lf 5436088337)) (node (lf 16443220149) (lf 1135007169977434140) (lf 16443220149) (lf 16443220149)) (node (lf 9076798002144061571222) (lf 8412724203990356328502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564533) (lf 1022413882771505178) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 918833288956182580) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672815) (lf 819750793317302316) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 1035940071327039564) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443678942) (lf 1130522266342981692) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2617548835) (lf 113258623828046) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 1135033558256893996) (lf 15638143177) (lf 15638143177)) (node (lf 107598678076771388835266596) (lf 1144037459110920276) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 8191093036038052151308) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3309929) (lf 747682204699901978) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 98959536521244) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206673) (lf 8043744285419708792884) (lf 15101206673) (lf 15101206673)) (node (lf 1958119) (lf 1130525561656688652) (lf 1958119) (lf 1958119))) (node (node (lf 1812127763) (lf 136348502523932) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 1008918473160097820) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930377) (lf 8043699252721969889338) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798679) (lf 1022435873407041568) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 837769595174993974) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 981884780365135916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587355) (lf 9150593979034708475980) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 1022439174357893188) (lf 3416479) (lf 3416479))) (node (node (lf 810740302977712260) (lf 119855827861588) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 9297996778346138517550) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 8412724221582542372950) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408183) (lf 8191327223218675843084) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 6051225691885624573972) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1135024762902249558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062962225558880396) (lf 9150566940944269787182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136904835899593) (lf 9298194960918998990938) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3449251) (lf 7231871364596804927524) (lf 1155085)) (node (lf 1450129) (lf 1008901980485435420) (lf 1450129) (lf 1450129)) (node (lf 5704818709) (lf 9298276004821570879540) (lf 5704818709) (lf 5704818709)) (node (lf 811091) (lf 1044959917650018318) (lf 811091) (lf 811091))) (node (node (lf 98966046916740) (lf 136348368306220) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178115550791936065562) (lf 138546787287068) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510305357) (lf 8265105217603160948794) (lf 6510305357) (lf 6510305357)) (node (lf 16712130793) (lf 137999849865254) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805797007) (lf 927843786745823290) (lf 10805797007) (lf 10805797007)) (node (lf 118211393151171) (lf 1135020364117164076) (lf 118211393151171) (lf 118211393151171)) (node (lf 794705) (lf 9371909873022863589454) (lf 794705) (lf 794705)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1613957) (lf 3473751) (lf 6125057704176870785044) (lf 1613957)) (node (lf 1384613) (lf 1035951068523839584) (lf 1384613) (lf 1384613)) (node (lf 131405666967751) (lf 819754093865517108) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958091) (lf 9298194966416557129828) (lf 1958091) (lf 1958091))) (node (node (lf 13892706443) (lf 9060057116) (lf 882796790993633318) (lf 13892706443)) (node (lf 12550824083) (lf 1116991671687872540) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 981884780365381686) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 1130494776001740822) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 1008901983103090734) (lf 1677910037) (lf 1677910037)) (node (lf 33538661785629) (lf 1117015860944044060) (lf 33538661785629) (lf 33538661785629)) (node (lf 5704884253) (lf 9298194943326812946490) (lf 5704884253) (lf 5704884253)) (node (lf 2072701) (lf 103360737296444) (lf 2072701) (lf 2072701))) (node (node (lf 10625756950164750401552) (lf 927853682350473292) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973352521) (lf 1117012562409111596) (lf 5973352521) (lf 5973352521)) (node (lf 827491) (lf 1135024762163740756) (lf 827491) (lf 827491)) (node (lf 3326241) (lf 8559982881516640485388) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598041) (lf 3424613) (lf 8191246162823429537812) (lf 598041)) (node (lf 33538393350181) (lf 1135033558256893957) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396644407632368042000) (lf 7896134304032744914996) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2072813) (lf 1022407284762116108) (lf 2072813) (lf 2072813))) (node (node (lf 11879456911) (lf 119855693643804) (lf 972886377069330494) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 102260219002908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 9371954895824997842998) (lf 1777753) (lf 1777753)) (node (lf 16712114357) (lf 1044959918455324698) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 981883683739484212) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 1026916379263352876) (lf 1450145) (lf 1450145)) (node (lf 123710025195735) (lf 8043744298613848326220) (lf 123710025195735) (lf 123710025195735)) (node (lf 1148555360443678942) (lf 1044959920737026108) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11476967587) (lf 981897977524863054) (lf 11476967587) (lf 11476967587)) (node (lf 5302214723) (lf 1144052852273938476) (lf 5302214723) (lf 5302214723)) (node (lf 130307497435301) (lf 1117019159478976596) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408175) (lf 792710504392294412) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646745) (lf 3441003) (lf 8191201130125690634266) (lf 1646745)) (node (lf 97318524510375) (lf 5637505052) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107603027) (lf 9371909858729212428340) (lf 6107603027) (lf 6107603027)) (node (lf 17114718439) (lf 1130485979371716622) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 139647037456412) (lf 12013707411) (lf 12013707411)) (node (lf 1499289) (lf 1135019264605519900) (lf 1499289) (lf 1499289)) (node (lf 1117015867454570648) (lf 9150503897146556252218) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 1022408385884373028) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025429) (lf 100064484294710) (lf 33537051025429) (lf 33537051025429)) (node (lf 125907840311491) (lf 1144014369366392876) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587343) (lf 9371972922318135263308) (lf 17114587343) (lf 17114587343)) (node (lf 3178761) (lf 1022439174492110918) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682362613892) (lf 125353386082388) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5167996941) (lf 9298077843139431333934) (lf 5167996941) (lf 5167996941)) (node (lf 9076843046387410583718) (lf 8486529212276024311894) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 666610814337318926) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 693632412101591054) (lf 90119)) (node (lf 88858040197222780681601030) (lf 138547525812308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 9298086850338686091310) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751456828358694338600) (lf 9372081014206750490710) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812045835) (lf 3482023) (lf 846764695037116448) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 136347495268380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 9298140896832749518900) (lf 14430134419) (lf 14430134419)) (node (lf 16040714415) (lf 1022413881966198798) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 102263507337260) (lf 12013756563) (lf 12013756563)) (node (lf 1482905) (lf 1008919572671741980) (lf 1482905) (lf 1482905)) (node (lf 6376087579) (lf 8265069188806141919290) (lf 6376087579) (lf 6376087579)) (node (lf 17114783927) (lf 137999715647524) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888187405) (lf 1008906381149601846) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 1135009369000722476) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 794719) (lf 963883575726997582) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 1022439175700070488) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3440975) (lf 7969687075554907602964) (lf 1335443)) (node (lf 2751782949) (lf 1026940570734198874) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 9150593962542034059310) (lf 44535523106831) (lf 44535523106831)) (node (lf 909411) (lf 8486529217773582450784) (lf 909411) (lf 909411))) (node (node (lf 79174300680324) (lf 3416479) (lf 8191147092427720228900) (lf 79174300680324)) (node (lf 3959840803) (lf 1144009971319816220) (lf 3959840803) (lf 3959840803)) (node (lf 52232775721031) (lf 9150422830154240180278) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 1022413882368851988) (lf 2056437) (lf 2056437))) (node (node (lf 84023517546404981246148614) (lf 810743599364210734) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126003273486450842) (lf 1117010363385823260) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6107602973) (lf 9150566947541339553850) (lf 6107602973) (lf 6107602973)) (node (lf 16712016089) (lf 1130522264866586662) (lf 16712016089) (lf 16712016089))) (node (node (lf 10403111055) (lf 1008908580038639674) (lf 10403111055) (lf 10403111055)) (node (lf 8486466154191170060422) (lf 138546787287084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510288929) (lf 9371927887421373104206) (lf 6510288929) (lf 6510288929)) (node (lf 3211543) (lf 8191020978444014092300) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171591) (lf 3342681) (lf 7969732111551181389844) (lf 1171591)) (node (lf 1400875) (lf 1135030260460388448) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 8412553066105004310580) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056363) (lf 9298276032309361573990) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 100064484048924) (lf 999895880608235568) (lf 2214731791)) (node (lf 11363716799950764785684) (lf 100061195714588) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122609976631447) (lf 8265105215404137693238) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131109) (lf 1022424877619511318) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 1135002772535476270) (lf 5972959257) (lf 5972959257)) (node (lf 16980091067) (lf 1144039658134208540) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034767) (lf 927853679062138956) (lf 53332690034767) (lf 53332690034767)) (node (lf 1139548161054703804) (lf 891816086956720188) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1319065) (lf 1026932874152804428) (lf 1319065) (lf 1319065)) (node (lf 14564270279) (lf 1117015860944044076) (lf 14564270279) (lf 14564270279)) (node (lf 1892579) (lf 1117012562409111636) (lf 1892579) (lf 1892579)) (node (lf 3326245) (lf 7969714092754625363980) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1253511) (lf 3408231) (lf 6493974574551758274586) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 1135043454465704056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448465) (lf 963869282075836468) (lf 14027448465) (lf 14027448465)) (node (lf 1957999) (lf 76972458229772) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 125353386082332) (lf 8191327255104513048646) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 1035930175722176540) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103971162662587912732344344) (lf 9298194941127789690934) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523817079) (lf 846764697520144416) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627467) (lf 1035926879268028468) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 98961684070444) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 9371909871923351961676) (lf 140202833862871) (lf 140202833862871)) (node (lf 1729451534465302624) (lf 124808529051710) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 1351717) (lf 1117005966212005966) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 9371756733043346669614) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 1144052852273938516) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 7969840193544191967244) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 8191102044336818536462) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 981902375571374166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 1116988373153251374) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608659625) (lf 9298167939321234718810) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403029131) (lf 3473779) (lf 999887084515213344) (lf 10403029131)) (node (lf 1450033) (lf 819750793317302300) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 9150593965840568942644) (lf 48933972369429) (lf 48933972369429)) (node (lf 130857723298000) (lf 137998239252494) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 46732801187861) (lf 117656670355500) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116992775226982552) (lf 1144027563506122780) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 122610245001371) (lf 1008908577555513402) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372063017957162926262) (lf 1130522264732368932) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2214830093) (lf 1035927978913873974) (lf 2214830093) (lf 2214830093)) (node (lf 56630687948871) (lf 1026932871938015276) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018337) (lf 1035941170838667342) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326221) (lf 5903597691702104670220) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3244369) (lf 6125039689778361270292) (lf 106501)) (node (lf 7046766629) (lf 1117012563415990362) (lf 7046766629) (lf 7046766629)) (node (lf 52232104501263) (lf 9298185929530488422446) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958125) (lf 9150621011627589025888) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3441023) (lf 7674728330355460833316) (lf 1171471)) (node (lf 12550840499) (lf 927840484519739420) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 9298077847537477845046) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 81370504740884) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 837765197262700590) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 1026940568519524380) (lf 1548349) (lf 1548349)) (node (lf 6510256205) (lf 8486511182484352008250) (lf 6510256205) (lf 6510256205)) (node (lf 1040507) (lf 138000520953904) (lf 1040507) (lf 1040507))) (node (node (lf 87971266216078) (lf 1035930177802911802) (lf 87971266216078) (lf 87971266216078)) (node (lf 4899528773) (lf 1026938369496236076) (lf 4899528773) (lf 4899528773)) (node (lf 123710025113761) (lf 9298276019115222040654) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326231) (lf 6051225687487578062860) (lf 3326231) (lf 3326231)))) (node (node (node (lf 139271) (lf 3490139) (lf 7231970434992514236436) (lf 139271)) (node (lf 11745452195) (lf 1035953267681312868) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297806) (lf 8043699249423435006004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501029) (lf 124807858315334) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 112159112134684) (lf 7969885255928744820796) (lf 3288473613)) (node (lf 12148170901) (lf 1026920777309929500) (lf 12148170901) (lf 12148170901)) (node (lf 135804116066455) (lf 9150566945342316298294) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566549) (lf 1022439171270885398) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 819754097153851444) (lf 14563877015) (lf 14563877015)) (node (lf 34638576148527) (lf 1135043453861691420) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 981896874993287244) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523735135) (lf 1022431477239513148) (lf 8523735135) (lf 8523735135))) (node (node (lf 1843361) (lf 1135019265209892940) (lf 1843361) (lf 1843361)) (node (lf 15638012101) (lf 1117018059967332396) (lf 15638012101) (lf 15638012101)) (node (lf 57731139018789) (lf 1035951066443415636) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 6936714439023520940044) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253509) (lf 3539303) (lf 8191075029336124031002) (lf 1253509)) (node (lf 26941189316623) (lf 1144052852743716988) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556881) (lf 1116991671688134708) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735119) (lf 1022431474018287628) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 136347495137285) (lf 1204243) (lf 1204243)) (node (lf 12282290327) (lf 112155823800348) (lf 12282290327) (lf 12282290327)) (node (lf 123709622509721) (lf 7600977394952135344186) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800679) (lf 1022424878290599968) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073868939) (lf 1135006071204577332) (lf 120409073868939) (lf 120409073868939)) (node (lf 8338874188302428700867) (lf 1135006070465789996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 9298140910026889052236) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260675) (lf 1022425980218163268) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 117656670355540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698537163) (lf 9297978763947629002798) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563297027211302) (lf 9150566962934502342742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 7305793435686459179020) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 999877188910563342) (lf 1597573)) (node (lf 127005875298467) (lf 1035945570965700694) (lf 127005875298467) (lf 127005875298467)) (node (lf 936861435992506508) (lf 8265105211006091182126) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712016101) (lf 9298185953719744233562) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476787339) (lf 3375481) (lf 8191327234213792120864) (lf 11476787339)) (node (lf 1450159) (lf 95663149137948) (lf 1450159) (lf 1450159)) (node (lf 7852466261) (lf 9371972909123995729972) (lf 7852466261) (lf 7852466261)) (node (lf 130857454665904) (lf 1022435872199081998) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 810731505810817156) (lf 125353386082348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665770) (lf 125351037141020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020317460381850) (lf 1135009369000935482) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8121032793) (lf 846767996055027750) (lf 8121032793) (lf 8121032793))) (node (node (lf 4093878293) (lf 1144014369836744758) (lf 4093878293) (lf 4093878293)) (node (lf 98531217821735768159698950) (lf 981897974504865836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510288977) (lf 8043744299713359953998) (lf 6510288977) (lf 6510288977)) (node (lf 3260687) (lf 5903624713299868942348) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3359063) (lf 7969714097152671875092) (lf 1155205)) (node (lf 1384615) (lf 1144034161180262490) (lf 1384615) (lf 1384615)) (node (lf 100949364644899552838074382) (lf 9372062977818008420398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941675) (lf 9372063005305799114848) (lf 1941675) (lf 1941675))) (node (node (lf 11745239183) (lf 3244417) (lf 8191147093527231856678) (lf 11745239183)) (node (lf 12282388643) (lf 1008905279020367900) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 8265069186607118663734) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 1044959918052671508) (lf 2056419) (lf 2056419))) (node (node (lf 14429905047) (lf 963865986829303854) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 1144034160575987740) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510190621) (lf 9298185936127558189114) (lf 6510190621) (lf 6510190621)) (node (lf 2089211) (lf 1022435874480783408) (lf 2089211) (lf 2089211))) (node (node (lf 122056126677134) (lf 1135009369739460666) (lf 122056126677134) (lf 122056126677134)) (node (lf 5436416069) (lf 1008926169741606956) (lf 5436416069) (lf 5436416069)) (node (lf 123709957996704) (lf 1008923970718318676) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211553) (lf 693631312589963276) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3342687) (lf 972858889278570516) (lf 335889)) (node (lf 12550758539) (lf 1144039658604183652) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 9298077846437966217268) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389500973) (lf 1022399588180606988) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 8926167068) (lf 891820483057057854) (lf 5436219409)) (node (lf 12148056213) (lf 1144014369366392860) (lf 12148056213) (lf 12148056213)) (node (lf 9076770979996205891734) (lf 8486511180285328752694) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852433461) (lf 846761398985261082) (lf 7852433461) (lf 7852433461))) (node (node (lf 1319065) (lf 927840488210939956) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 837765192095219756) (lf 1548465) (lf 1548465)) (node (lf 69825364418639) (lf 1117004865827668044) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204511772910) (lf 999902478013808700) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 3422904355) (lf 113258758045774) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 1144040757645852716) (lf 1663051) (lf 1663051)) (node (lf 130307766132933) (lf 1117018059967332436) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440941) (lf 6936723446222775697420) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3342697) (lf 792718200973688858) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 102258474057756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8265082710607389065360) (lf 8265105214304626065460) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089199) (lf 1044959917515800588) (lf 2089199) (lf 2089199))) (node (node (lf 3422740499) (lf 138547391594524) (lf 3422740499) (lf 3422740499)) (node (lf 1499317) (lf 1026932871938015260) (lf 1499317) (lf 1499317)) (node (lf 136904298930329) (lf 8265060181606887161914) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798647) (lf 1022439171941974048) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537319477275) (lf 837769595309211702) (lf 33537319477275) (lf 33537319477275)) (node (lf 97926681079912863791333380) (lf 1008906378532012076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699579599) (lf 9298167931624653324364) (lf 140202699579599) (lf 140202699579599)) (node (lf 3482023) (lf 1044959921273897028) (lf 3482023) (lf 3482023))) (node (node (lf 1026913085091496068) (lf 123154228576340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921925) (lf 9371783754641110941742) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394310) (lf 8486511197877514797142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 5903624714399380570126) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 6125012668180596998164) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1144031962022789206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062963875027648652) (lf 9298140893534214635566) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136904835899561) (lf 9371981937213971415130) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217805837) (lf 3473785) (lf 7305658340891777351716) (lf 42334217805837)) (node (lf 1466419) (lf 1026916379263352860) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 9372062981116543303732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811059) (lf 1022399588717477908) (lf 811059) (lf 811059))) (node (node (lf 98966248267908) (lf 138547391594540) (lf 98966248267908) (lf 98966248267908)) (node (lf 94905178124557991190806554) (lf 139646433132572) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402715) (lf 9298122885732774887482) (lf 8389402715) (lf 8389402715)) (node (lf 16712130777) (lf 1022424878693253158) (lf 16712130777) (lf 16712130777))) (node (node (lf 14966595739) (lf 102263507550266) (lf 14966595739) (lf 14966595739)) (node (lf 127008023044291) (lf 119852807913516) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510223393) (lf 8265123242996786741326) (lf 6510223393) (lf 6510223393)) (node (lf 3195157) (lf 6936642381429482881036) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122887) (lf 3490135) (lf 6936714443421567451156) (lf 122887)) (node (lf 15637749925) (lf 1035951068658057312) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 8043600170231632674868) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958059) (lf 9371981942711529554020) (lf 1958059) (lf 1958059))) (node (node (lf 13892968591) (lf 95666437472284) (lf 999890383050096678) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 1135006070465789980) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110881943) (lf 1008906378532257846) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 1022413882503069718) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 1026916381478387758) (lf 2214797335) (lf 2214797335)) (node (lf 68723570810925) (lf 1135030259721961500) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389304349) (lf 9371981919621785370682) (lf 8389304349) (lf 8389304349)) (node (lf 1024117) (lf 138001326260284) (lf 1024117) (lf 1024117))) (node (node (lf 1297089471455658008) (lf 112159112200268) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 7047094345) (lf 1135026961187029036) (lf 7047094345) (lf 7047094345)) (node (lf 843875) (lf 1144031961552699476) (lf 843875) (lf 843875)) (node (lf 3522851) (lf 6125039685380314759180) (lf 3522851) (lf 3522851)))) (node (node (node (lf 598057) (lf 3457381) (lf 8191291198819703324692) (lf 598057)) (node (lf 26941055082509) (lf 1135033558861054054) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 8043708256622689763380) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941709) (lf 1022408384273760268) (lf 1941709) (lf 1941709))) (node (node (lf 14026940559) (lf 119855827861532) (lf 999907975236206654) (lf 14026940559)) (node (lf 1499191) (lf 963872580610506780) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 8486529194683838267446) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549861) (lf 1022407286104293408) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738724379) (lf 981883683873701940) (lf 50031738724379) (lf 50031738724379)) (node (lf 12617908384) (lf 1135002771930857516) (lf 12617908384) (lf 12617908384)) (node (lf 123710025195727) (lf 8265105227498765598796) (lf 123710025195727) (lf 123710025195727)) (node (lf 8523849849) (lf 1130531062436134972) (lf 8523849849) (lf 8523849849))) (node (node (lf 12013838499) (lf 1008919575154917454) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 6862999539014284247086) (lf 6107553867) (lf 6107553867)) (node (lf 9003074085041039229124) (lf 1135033558256894036) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440943) (lf 8191147079233580695564) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646761) (lf 3457387) (lf 972862187813453850) (lf 1646761)) (node (lf 97318524510351) (lf 117653515894812) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 8265123228703135580212) (lf 6107619411) (lf 6107619411)) (node (lf 16040911055) (lf 1022405085873045518) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 95666437472300) (lf 14161191059) (lf 14161191059)) (node (lf 2039991) (lf 1144026463994478620) (lf 2039991) (lf 2039991)) (node (lf 1117012018962432152) (lf 9298077849736501100602) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130775) (lf 747687706351681572) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378261) (lf 963870384741597238) (lf 1946378261) (lf 1946378261)) (node (lf 125907840344261) (lf 927843783054671916) (lf 125907840344261) (lf 125907840344261)) (node (lf 9371954918371161194702) (lf 9298194953222417596492) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211529) (lf 1044959921408114758) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 126450682986501) (lf 1368103) (lf 1368103)) (node (lf 5436448837) (lf 9371864819434403758126) (lf 5436448837) (lf 5436448837)) (node (lf 9076870067985174806694) (lf 9298185951520720978006) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 7231790287708884205582) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 720654009865863182) (lf 155659)) (node (lf 88859811084653856798556166) (lf 139646903238740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 963865983540953134) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196222757233557544) (lf 8412724223781565628506) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1812062219) (lf 3359091) (lf 7674692299359418548256) (lf 1812062219)) (node (lf 1071953480082866318) (lf 138546786959388) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14698569923) (lf 9371927873127721943092) (lf 14698569923) (lf 14698569923)) (node (lf 16040730801) (lf 846754801915494414) (lf 16040730801) (lf 16040730801))) (node (node (lf 14161240211) (lf 102263641554988) (lf 14161240211) (lf 14161240211)) (node (lf 2039989) (lf 1026933971449659420) (lf 2039989) (lf 2039989)) (node (lf 6107586587) (lf 9298086856935755857978) (lf 6107586587) (lf 6107586587)) (node (lf 16577781975) (lf 1022424878559035428) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477269) (lf 1026920779524898870) (lf 33537319477269) (lf 33537319477269)) (node (lf 1026932878649892996) (lf 1144016568389681196) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510338081) (lf 981897974504915022) (lf 6510338081) (lf 6510338081)) (node (lf 3178765) (lf 1130525566756962392) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3457359) (lf 8191048004439824875540) (lf 1597587)) (node (lf 3288670247) (lf 1035947767908483077) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784527) (lf 9298167915131978907694) (lf 52232238784527) (lf 52232238784527)) (node (lf 909387) (lf 9150612004428334268512) (lf 909387) (lf 909387))) (node (node (lf 918813498284261508) (lf 3359103) (lf 846766894060372004) (lf 918813498284261508)) (node (lf 3959840787) (lf 819754091852234780) (lf 3959840787) (lf 3959840787)) (node (lf 52232775720983) (lf 9297996782744185028662) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 846758100450377748) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044238889312262) (lf 819750798618968110) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1126003273486385306) (lf 1135024762163740700) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389353549) (lf 9298140900131284402234) (lf 8389353549) (lf 8389353549)) (node (lf 1121531563521933528) (lf 1044959919260631078) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14966546583) (lf 1008908580172857402) (lf 14966546583) (lf 14966546583)) (node (lf 8486466157489772093574) (lf 139646433132588) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510223393) (lf 8412724217184495861838) (lf 6510223393) (lf 6510223393)) (node (lf 3227927) (lf 8559955859918876213260) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3391835) (lf 747678906165018644) (lf 1237127)) (node (lf 3154485291) (lf 1144037459580928096) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297862) (lf 9297996781644673400884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1663147) (lf 9372081023002843512934) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 100064618266652) (lf 882808885621538876) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 963870381587218460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 8486466144289054965814) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 1022425977131155478) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 1135002772669693998) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 1117019159478976540) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701915) (lf 8043708269816829296716) (lf 69825498701915) (lf 69825498701915)) (node (lf 139105000128700) (lf 1022425979681292348) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 15100813465) (lf 1035940071326973957) (lf 15100813465) (lf 15100813465)) (node (lf 15638012103) (lf 1135030259721961516) (lf 15638012103) (lf 15638012103)) (node (lf 1859779) (lf 1135026961187029076) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 8191075021639542636556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384583) (lf 3424615) (lf 6936696432321592819738) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1135043454599921784) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085556937) (lf 981883680853753908) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 124803965501452) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 126450682527749) (lf 8191327260602071187536) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 1116994970222805020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103972048137830297584074776) (lf 9298276005921082507318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147495) (lf 1022420480244023328) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111115) (lf 1035926879402246196) (lf 14698111115) (lf 14698111115)) (node (lf 14161584323) (lf 981883680853491756) (lf 14161584323) (lf 14161584323)) (node (lf 15101321431) (lf 8265123241897275113548) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 118753900298302) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 1135020364721520718) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 8043600166933097791534) (lf 13758980291) (lf 13758980291)) (node (lf 57731273252903) (lf 8265123247394833252438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 8191201122429109239820) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 6936768483318561112078) (lf 1138821)) (node (lf 100617059377319) (lf 1008923973201428566) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306155323533) (lf 1135002771931168814) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016103) (lf 9371954915616207143002) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476770955) (lf 3506547) (lf 7969885240535582031904) (lf 11476770955)) (node (lf 1369121227842846736) (lf 837765192095219740) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5704933445) (lf 9298167918430513791028) (lf 5704933445) (lf 5704933445)) (node (lf 130857723297968) (lf 1022424877082640398) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 83417800140907063963435012) (lf 119855693643820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 117653516222492) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868874) (lf 1026922976333430842) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2039929) (lf 1130525563267301412) (lf 2039929) (lf 2039929))) (node (node (lf 4093911069) (lf 1116992772072472630) (lf 4093911069) (lf 4093911069)) (node (lf 98530627489893313900199942) (lf 1135019264605519916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338129) (lf 1117005965339295822) (lf 6510338129) (lf 6510338129)) (node (lf 3162383) (lf 6124958620587021942796) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3260753) (lf 6493974571253223391252) (lf 172037)) (node (lf 7046832169) (lf 1135026961791287386) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465414) (lf 9371972905825460846638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941731) (lf 9298194964217533874272) (lf 1941731) (lf 1941731))) (node (node (lf 9961448974183116652550) (lf 3473791) (lf 7969876235535350530084) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 98961684070428) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 9371864823832450269238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 1022424877485293588) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 918829990421299246) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504365) (lf 1035947767908483100) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389402709) (lf 9150593969139103825978) (lf 8389402709) (lf 8389402709)) (node (lf 1007707) (lf 1022424879364341808) (lf 1007707) (lf 1007707))) (node (node (lf 122056529363094) (lf 1035930177937129530) (lf 122056529363094) (lf 122056529363094)) (node (lf 5436416071) (lf 1117010363385823276) (lf 5436416071) (lf 5436416071)) (node (lf 123709622460577) (lf 9372062995410194464846) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244315) (lf 6125012663782550487052) (lf 3244315) (lf 3244315)))) (node (node (node (lf 204807) (lf 3539291) (lf 7969840197942238478356) (lf 204807)) (node (lf 12550791339) (lf 1117018060839911524) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125265038) (lf 8265060178308352278580) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315693645) (lf 1022395190134030348) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 112159246352412) (lf 7969930291925018607676) (lf 5435957261)) (node (lf 99517816152213) (lf 1035927976698888220) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 9298140897932261146678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 1044959918186889238) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 837768495663366196) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705591) (lf 1144050653250650140) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 1008918473160163404) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523604031) (lf 972880880249536572) (lf 8523604031) (lf 8523604031))) (node (node (lf 15100813465) (lf 1135019265344110668) (lf 15100813465) (lf 15100813465)) (node (lf 14564335817) (lf 1135032458745249836) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280644) (lf 1117015860944044116) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 738667308863750156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3178857) (lf 8560009910810986151962) (lf 1384581)) (node (lf 34637904994319) (lf 1144052852877934716) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432081) (lf 1135006070466052148) (lf 14027432081) (lf 14027432081)) (node (lf 8523735087) (lf 1022435872064864268) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 136348368306204) (lf 1543675923) (lf 1543675923)) (node (lf 16577388711) (lf 963882476215304220) (lf 16577388711) (lf 16577388711)) (node (lf 136903762043081) (lf 918836584202731578) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800663) (lf 1022425977802244128) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983751221386) (lf 1144013270325116980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 1144013269854748716) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 9371927886321861476428) (lf 14967070935) (lf 14967070935)) (node (lf 3293443) (lf 1022431477776384068) (lf 3293443) (lf 3293443))) (node (node (lf 125906229436579) (lf 117656804573268) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698504387) (lf 8264979110216524578862) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777095) (lf 9298140915524447191126) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 7969876222341210996748) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 8191327224318187470862) (lf 1138823)) (node (lf 127005875364007) (lf 1117010364258517078) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707800064226900869260) (lf 9298122879135705120814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241481) (lf 9371972930014716657754) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 3408249) (lf 6936723459416915230756) (lf 11476885643)) (node (lf 11879702673) (lf 963865983540641820) (lf 11879702673) (lf 11879702673)) (node (lf 5973385237) (lf 9298194940028278063156) (lf 5973385237) (lf 5973385237)) (node (lf 129757943038128) (lf 1130522263255973902) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 83572884127876) (lf 126452763508780) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550665754) (lf 126450682986524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 1144016568389894202) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164312) (lf 1022420480646676518) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4093878285) (lf 1144014369970962486) (lf 4093878285) (lf 4093878285)) (node (lf 127007486189767) (lf 1008919572671741996) (lf 127007486189767) (lf 127007486189767)) (node (lf 794713) (lf 8265105228598277226574) (lf 794713) (lf 794713)) (node (lf 3293455) (lf 6051198665889813790732) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1220741) (lf 3408215) (lf 8191075026037589147668) (lf 1220741)) (node (lf 15637749927) (lf 1026943869269082208) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300615) (lf 9372080992216517935150) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958115) (lf 9372081019704308629600) (lf 1958115) (lf 1958115))) (node (node (lf 13892722831) (lf 139647037456389) (lf 8560081975002093977638) (lf 13892722831)) (node (lf 12282388627) (lf 1026919677798285340) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 9298086854736732602422) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 1022405086409916438) (lf 2056403) (lf 2056403))) (node (node (lf 7896026202252887867526) (lf 981880385204600878) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860077) (lf 1026943867054456860) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402653) (lf 9371972912422530613306) (lf 8389402653) (lf 8389402653)) (node (lf 2056411) (lf 1022439173015715888) (lf 2056411) (lf 2056411))) (node (node (lf 1318945) (lf 1144016568860000314) (lf 1318945) (lf 1318945)) (node (lf 5973286981) (lf 1026940568519524396) (lf 5973286981) (lf 5973286981)) (node (lf 1013431976446263456) (lf 1026938369496236116) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244321) (lf 7969687071156861091852) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3514795) (lf 999880487445446676) (lf 598033)) (node (lf 837765199679471754) (lf 1144039658738401380) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553310987325458780586000) (lf 9371864822732938641460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315497005) (lf 1022401787203895308) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 9060384796) (lf 972885277557686334) (lf 9731956877)) (node (lf 16443154597) (lf 918836583665713180) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061472918) (lf 9150593966940080570422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980582645) (lf 1022424877887946778) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563942553) (lf 98964972666932) (lf 14563942553) (lf 14563942553)) (node (lf 1548449) (lf 981880382318559276) (lf 1548449) (lf 1548449)) (node (lf 12913153249393756520526) (lf 1135019264605585484) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 140204511772894) (lf 1022439173821022268) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 87650737709102135901454371) (lf 963883578881130574) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5302231115) (lf 1135043453861691436) (lf 5302231115) (lf 5302231115)) (node (lf 134705812644005) (lf 1135032458745249876) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457325) (lf 747674508118507532) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3359083) (lf 846761396502233114) (lf 1646737)) (node (lf 91277957943850287122137102) (lf 112155286667292) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 9150548929844295155764) (lf 1728595) (lf 1728595)) (node (lf 1958095) (lf 1022398488803180558) (lf 1958095) (lf 1958095))) (node (node (lf 10134659219) (lf 138547525812252) (lf 10134659219) (lf 10134659219)) (node (lf 16711606453) (lf 1035940071326973980) (lf 16711606453) (lf 16711606453)) (node (lf 1117015867454570696) (lf 8412634134196832010298) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986667575) (lf 1130525562998865952) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214830107) (lf 918834388467810358) (lf 2214830107) (lf 2214830107)) (node (lf 97926681115941660810297348) (lf 1026920777309929516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038159) (lf 9371954907919625748556) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 1022431477910601798) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 123154362794068) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921869) (lf 918829987132964910) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394278) (lf 9298167937122211463254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473719) (lf 6051198666989325418510) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 6493947549655459119124) (lf 1204363)) (node (lf 8486322024707362447494) (lf 1144031962157006934) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1695823) (lf 9371927869829187059758) (lf 1695823) (lf 1695823)) (node (lf 16712016073) (lf 9298276025712291807322) (lf 16712016073) (lf 16712016073))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 8191102056431446442020) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 1035923578652311580) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9372080995515052818484) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 1022405086275698708) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 138547525812268) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 981902372551442460) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510305309) (lf 8265123232001670463546) (lf 6510305309) (lf 6510305309)) (node (lf 136905641238745) (lf 1022425978204897318) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805764239) (lf 963872583764852794) (lf 10805764239) (lf 10805764239)) (node (lf 127008023109831) (lf 123151745450028) (lf 127008023109831) (lf 127008023109831)) (node (lf 794657) (lf 8412697195586731589710) (lf 794657) (lf 794657)) (node (lf 3293461) (lf 666609714825691148) (lf 3293461) (lf 3293461)))) (node (node (node (lf 188423) (lf 3178841) (lf 738671706910261268) (lf 188423)) (node (lf 1450153) (lf 1117015861816655968) (lf 1450153) (lf 1450153)) (node (lf 122609439695047) (lf 8264961099116549947444) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859787) (lf 9298276031209849946212) (lf 1859787) (lf 1859787))) (node (node (lf 7600842263877932630150) (lf 95666571690012) (lf 7969885243834116915238) (lf 7600842263877932630150)) (node (lf 1482805) (lf 1144013269854748700) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1135007169977679926) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 1130500273559961622) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 1026916381612605486) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810909) (lf 1144037459110920220) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389238813) (lf 9298276008120105762874) (lf 8389238813) (lf 8389238813)) (node (lf 1024061) (lf 882808887701962812) (lf 1024061) (lf 1024061))) (node (node (lf 1297089471455658000) (lf 963882479369502796) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 7047159881) (lf 1144034160575987756) (lf 7047159881) (lf 7047159881)) (node (lf 811075) (lf 1008926169741606996) (lf 811075) (lf 811075)) (node (lf 3178789) (lf 6493974566855176880140) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014184452) (lf 3506533) (lf 8191327227616722354196) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 1135033558995271782) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448525) (lf 8265069185507607035956) (lf 14027448525) (lf 14027448525)) (node (lf 16980484325) (lf 1022413881831981068) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715085) (lf 123154228576284) (lf 999917870841004094) (lf 10805715085)) (node (lf 34638307680279) (lf 981886979388424220) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882133) (lf 9150611981338590085174) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549813) (lf 1130493677161185312) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404368996933625331722) (lf 1008905281503756340) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4765294659) (lf 1144009971319816236) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 8486466156383682871372) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523849825) (lf 107758783856702) (lf 8523849825) (lf 8523849825))) (node (node (lf 11476983971) (lf 1008919575289135182) (lf 11476983971) (lf 11476983971)) (node (lf 5302214667) (lf 810743596075876398) (lf 5302214667) (lf 5302214667)) (node (lf 9003074085041039229092) (lf 1144040757645852756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457327) (lf 846753699920838668) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7379454317793767374980) (lf 3506539) (lf 6125057710773940551712) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 119852807585820) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 8412697181293080428596) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 1022407284896333838) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 98964972404780) (lf 10403111059) (lf 10403111059)) (node (lf 16711606441) (lf 113255335444508) (lf 16711606441) (lf 16711606441)) (node (lf 9150593986187843141784) (lf 9371864826031473524794) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130743) (lf 846766896543399972) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537051025421) (lf 963870384875814966) (lf 33537051025421) (lf 33537051025421)) (node (lf 918844288368394372) (lf 1008908577555300396) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1843297) (lf 9298276018015710412876) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1022435876628267088) (lf 3227913) (lf 3227913))) (node (node (lf 56628540153895) (lf 126452763508820) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 927837186387722286) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 9298194958719975735382) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 8191020979543525720078) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286731) (lf 3547567) (lf 6125057700878335901710) (lf 286731)) (node (lf 88859811120682653817520134) (lf 139647037456468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 981880382318870574) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257893) (lf 8486511200076538052698) (lf 15638257893) (lf 15638257893))) (node (node (lf 5033385995) (lf 3391859) (lf 7969840204539308245024) (lf 5033385995)) (node (lf 1071953480082833550) (lf 139646432804892) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569875) (lf 8412724202890844700724) (lf 14698569875) (lf 14698569875)) (node (lf 15906513073) (lf 1022420479036063758) (lf 15906513073) (lf 15906513073))) (node (node (lf 7748434236364146507923) (lf 112159112134700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039977) (lf 1117005965339246620) (lf 2039977) (lf 2039977)) (node (lf 104576584825607806998102042) (lf 963872580610719802) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781943) (lf 1022431475628900388) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214830101) (lf 1026920779659116598) (lf 2214830101) (lf 2214830101)) (node (lf 1630279) (lf 981896874993221676) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 1008919572671791182) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 1044959922616074328) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3490127) (lf 8559982885914686996500) (lf 1597603)) (node (lf 7046766631) (lf 1035947770123173978) (lf 7046766631) (lf 7046766631)) (node (lf 52232104534087) (lf 9371954891426951331886) (lf 52232104534087) (lf 52232104534087)) (node (lf 811051) (lf 9298185957018279116896) (lf 811051) (lf 811051))) (node (node (lf 112159649513604) (lf 3383707) (lf 7305757420083579682852) (lf 112159649513604)) (node (lf 92484965266054652776169490) (lf 837768490630152220) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106488855) (lf 918834385179476022) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 1022420479438716948) (lf 2007251) (lf 2007251))) (node (node (lf 118207768879251) (lf 819750798753185838) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224218816401005428890) (lf 1144031961552699420) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107537437) (lf 9371927876426256826426) (lf 6107537437) (lf 6107537437)) (node (lf 2056315) (lf 846773493613166640) (lf 2056315) (lf 2056315))) (node (node (lf 14966546575) (lf 1026922978548154426) (lf 14966546575) (lf 14966546575)) (node (lf 8486466157489704943750) (lf 981902372551442476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025179345) (lf 9298167932724164952142) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 6936651388628737638412) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3440987) (lf 792714902438805524) (lf 1368199)) (node (lf 3959791659) (lf 1144037459715145824) (lf 3959791659) (lf 3959791659)) (node (lf 8191291231262545068174) (lf 9371783757939645825076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023323630321834) (lf 9372081032898448162936) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 102263507337244) (lf 1044938474622795836) (lf 5435957263)) (node (lf 12685058227) (lf 981884780365135900) (lf 12685058227) (lf 12685058227)) (node (lf 122609976533143) (lf 9298122883533751631926) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 1022431474689376278) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 1144009971790233646) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 1135033558256893980) (lf 16980091061) (lf 16980091061)) (node (lf 53332690001999) (lf 9298086866831360507980) (lf 53332690001999) (lf 53332690001999)) (node (lf 139105000063164) (lf 1130512370738184252) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1319057) (lf 1035940073407561804) (lf 1319057) (lf 1319057)) (node (lf 14027399365) (lf 1144037459110920236) (lf 14027399365) (lf 14027399365)) (node (lf 1859747) (lf 1144034160575987796) (lf 1859747) (lf 1859747)) (node (lf 3211559) (lf 8560009903114404757516) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646727) (lf 3457383) (lf 720660606935629850) (lf 1646727)) (node (lf 1433647) (lf 1144050653720461432) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1008905279020630068) (lf 14027432137) (lf 14027432137)) (node (lf 7449927759) (lf 1022424876948422668) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 126452763508764) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730988573316399126) (lf 1135009369000722460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 9372062982216054931510) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 124805307678752) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 1116991672560844852) (lf 14698373275) (lf 14698373275)) (node (lf 13624729795) (lf 1008905279020367916) (lf 13624729795) (lf 13624729795)) (node (lf 15101321423) (lf 8412697194487219961932) (lf 15101321423) (lf 15101321423)) (node (lf 3195139) (lf 124809065988158) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 1144027563976278094) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 8264961095818015064110) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798918) (lf 8412697199984778100822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391797) (lf 882782497342472204) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 8191147080333092323342) (lf 1204357)) (node (lf 127005338443943) (lf 1008923973335646294) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886822541) (lf 1144009971320127534) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257865) (lf 8486529214475047567450) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 3539315) (lf 7969930276531855818784) (lf 13624254603)) (node (lf 11879702697) (lf 918829986595848220) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 9371954894725486215220) (lf 46734814781461) (lf 46734814781461)) (node (lf 1071986469257216176) (lf 1022425976594284558) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 83418980732527781374738436) (lf 123154228576300) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638710399003) (lf 119852807913500) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126021967331868826) (lf 1035930175722389562) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8121131113) (lf 1044959919126413348) (lf 8121131113) (lf 8121131113))) (node (node (lf 33537050976269) (lf 1135007170581987382) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 1144026463994478636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332689952801) (lf 1135020364117213262) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 639588117061419020) (lf 3211535) (lf 3211535)))) (node (node (node (lf 303109) (lf 3342673) (lf 6936696429023057936404) (lf 303109)) (node (lf 11342766245) (lf 1135026961925505114) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465358) (lf 9298194936729743179822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056429) (lf 9371981940512506298464) (lf 2056429) (lf 2056429))) (node (node (lf 9961593089371192508422) (lf 3506559) (lf 6936768496512700645414) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 963869282075574300) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 927841584434233398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 972858890016981012) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 927837189810274350) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 1117012562409111580) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510256157) (lf 9298167921729048674362) (lf 6510256157) (lf 6510256157)) (node (lf 1007675) (lf 1022425978875985968) (lf 1007675) (lf 1007675))) (node (node (lf 122056529363086) (lf 1116994971095728186) (lf 122056529363086) (lf 122056529363086)) (node (lf 5973286983) (lf 1135024762163740716) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976446263456) (lf 9372081009808703979598) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277083) (lf 6493947545257412608012) (lf 3277083) (lf 3277083)))) (node (node (node (lf 204805) (lf 3244383) (lf 8191201126827155750932) (lf 204805)) (node (lf 11745452171) (lf 1135032459349426276) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 8412634130898297126964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693613) (lf 666609717308719116) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 113258623778844) (lf 8191291220809935880252) (lf 3288604689)) (node (lf 12685058197) (lf 1116992771199516700) (lf 12685058197) (lf 12685058197)) (node (lf 8191327264458147414166) (lf 9371927874227233570870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564565) (lf 1022405086678351898) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253525) (lf 837768495797583924) (lf 1253525) (lf 1253525)) (node (lf 69823216705583) (lf 1144052852273938460) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 1026932871938080844) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457101795695841518534718) (lf 1022435875286089788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15100813457) (lf 1144026464464650316) (lf 15100813457) (lf 15100813457)) (node (lf 15638077641) (lf 1144039658134208556) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076773038304280612) (lf 1135030259721961556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326247) (lf 7231862344203410636812) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646725) (lf 3211625) (lf 6494001596149522546714) (lf 1646725)) (node (lf 34637770711055) (lf 95660598984732) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206729) (lf 1144013269855010868) (lf 15101206729) (lf 15101206729)) (node (lf 7449731119) (lf 1022439170599796748) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 136347495137287) (lf 1812111379) (lf 1812111379)) (node (lf 16577388695) (lf 981896874993221660) (lf 16577388695) (lf 16577388695)) (node (lf 136903762043033) (lf 7896125300132025040954) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800631) (lf 1022431475360464928) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236565) (lf 1144013270459334708) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 837769590141796396) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 8412724216084984234060) (lf 14967070927) (lf 14967070927)) (node (lf 3326211) (lf 1022435875822960708) (lf 3326211) (lf 3326211))) (node (node (lf 125906229469349) (lf 119855693643860) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698504331) (lf 9150422825756193669166) (lf 14698504331) (lf 14698504331)) (node (lf 135805324288167) (lf 9371927891819419615318) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359031) (lf 8191237151226128269324) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 5903651739295679725588) (lf 1204359)) (node (lf 6715398561535624495238) (lf 1135024762768031830) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062963875027697804) (lf 8265123225404600696878) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15638241449) (lf 9150621008329054142554) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624369291) (lf 3424633) (lf 747687702258040868) (lf 13624369291)) (node (lf 1450153) (lf 981880382318559260) (lf 1450153) (lf 1450153)) (node (lf 48933972254741) (lf 9371981916323250487348) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 1022439170734014478) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 126452897726508) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 136347495596060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510305365) (lf 8043744288718243676218) (lf 6510305365) (lf 6510305365)) (node (lf 136905775456473) (lf 1130506871703568422) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805797015) (lf 918836587491065914) (lf 10805797015) (lf 10805797015)) (node (lf 127008023060679) (lf 1026933971449659436) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510288929) (lf 9298122896727891165262) (lf 6510288929) (lf 6510288929)) (node (lf 3326223) (lf 6124985642184786214924) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1351813) (lf 3424599) (lf 8560009907512451268628) (lf 1351813)) (node (lf 11879653541) (lf 1035951066443415557) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945543) (lf 6863008549512073887796) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056431) (lf 9150621013826612281444) (lf 2056431) (lf 2056431))) (node (node (lf 11745222795) (lf 8925839388) (lf 846767993571999782) (lf 11745222795)) (node (lf 12550824099) (lf 1035926877187244060) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 963870381587464246) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 1022408384944848918) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 1008901982968873006) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 1035951066443415580) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389304397) (lf 9150620990736868098106) (lf 8389304397) (lf 8389304397)) (node (lf 2056379) (lf 1130525564072607792) (lf 2056379) (lf 2056379))) (node (node (lf 1297054836503805968) (lf 1144016568994218042) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047028805) (lf 1035947767908483116) (lf 7047028805) (lf 7047028805)) (node (lf 123709555343520) (lf 1117010363385823316) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277089) (lf 8191048000041778364428) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335897) (lf 3375461) (lf 7969876226739257507860) (lf 335897)) (node (lf 26941055131661) (lf 1117019160351539302) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 927840484922605620) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941733) (lf 1022405085738827788) (lf 1941733) (lf 1941733))) (node (node (lf 10805715087) (lf 117656804573212) (lf 999906875724562494) (lf 10805715087)) (node (lf 16443154581) (lf 927843783054671900) (lf 16443154581) (lf 16443154581)) (node (lf 9076798001593970114710) (lf 9298167919530025418806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 1022431474957811738) (lf 16712114405) (lf 16712114405))) (node (node (lf 1777817) (lf 98965106884660) (lf 1777817) (lf 1777817)) (node (lf 12685025441) (lf 1008901980485435436) (lf 12685025441) (lf 12685025441)) (node (lf 12913288357932668993614) (lf 1144026463994544204) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 140204511707358) (lf 1044938474623098940) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 11208532131) (lf 981897977390645326) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 1144050653250650156) (lf 6107537483) (lf 6107537483)) (node (lf 128108474179749) (lf 1144039658134208596) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 8560036924712169029644) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384601) (lf 3391851) (lf 7969840201240773361690) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 113254932512796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 9298122882434240004148) (lf 5839167571) (lf 5839167571)) (node (lf 1958063) (lf 1022399588314824718) (lf 1958063) (lf 1958063))) (node (node (lf 10403094675) (lf 139646903238684) (lf 10403094675) (lf 10403094675)) (node (lf 1499305) (lf 1117004865827602460) (lf 1499305) (lf 1499305)) (node (lf 1008925627905540248) (lf 8486421110491804434490) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114800375) (lf 1044959918857977888) (lf 17114800375) (lf 17114800375))) (node (node (lf 15944730714125) (lf 927841587722567734) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 1135007169977434156) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587351) (lf 9298185946023162839116) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 1022435875957178438) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682161262724) (lf 125353251864660) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5167996997) (lf 8043699246124900122670) (lf 5167996997) (lf 5167996997)) (node (lf 8781695141208057757862) (lf 9371954913417183887446) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522871) (lf 6124985643284297842702) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 6936669407425293664276) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1008926172224684122) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139599) (lf 8412724199592309817390) (lf 44535523139599) (lf 44535523139599)) (node (lf 16712016041) (lf 9372063002007264231514) (lf 16712016041) (lf 16712016041))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 8560036937906308562980) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 1116988373152940060) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721043) (lf 7896044233139708969014) (lf 52232775721043) (lf 52232775721043)) (node (lf 111830139851395718072385586) (lf 1022407285298987028) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256632912558071889926) (lf 139646903238700) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916399583387) (lf 1008923970718318620) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107603021) (lf 8412697184591615311930) (lf 6107603021) (lf 6107603021)) (node (lf 16712114409) (lf 1022431475763118118) (lf 16712114409) (lf 16712114409))) (node (node (lf 14966595735) (lf 963872583899070522) (lf 14966595735) (lf 14966595735)) (node (lf 7896134315035445444742) (lf 125351037141036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510288977) (lf 9150566958536455831630) (lf 6510288977) (lf 6510288977)) (node (lf 3326229) (lf 7305577262904345001996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 319495) (lf 3227993) (lf 7231862348601457147924) (lf 319495)) (node (lf 15637815465) (lf 1117015861950873696) (lf 15637815465) (lf 15637815465)) (node (lf 113813078204559) (lf 9297978767246163886132) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859755) (lf 9372063007504822370404) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 98964972404764) (lf 846773491130138672) (lf 1187857)) (node (lf 33538661720085) (lf 837769590141796380) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1144014369366638646) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 846759199962005526) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 1035923580867362862) (lf 2214797333) (lf 2214797333)) (node (lf 68723570745373) (lf 1117018059967332380) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 9372062984415078187066) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 1022424880169648188) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1297089471455625232) (lf 981896877879017548) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13490512069) (lf 1026943867054456876) (lf 13490512069) (lf 13490512069)) (node (lf 811043) (lf 1026940568519524436) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 6936696424625011425292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1106053) (lf 3539301) (lf 7969885235038023893014) (lf 1106053)) (node (lf 33538124849165) (lf 1144040758115811430) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448521) (lf 8412643138097551884340) (lf 14027448521) (lf 14027448521)) (node (lf 15906676941) (lf 846753702403866636) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 123154362794012) (lf 1044953867785797694) (lf 11879456909)) (node (lf 30239992635415) (lf 1008908577555300380) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 9298185933928534933558) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 1022408385615937568) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627475) (lf 1026919680013271092) (lf 12550627475) (lf 12550627475)) (node (lf 5570650179) (lf 819754091852234796) (lf 5570650179) (lf 5570650179)) (node (lf 15101321435) (lf 9150548943038434689100) (lf 15101321435) (lf 15101321435)) (node (lf 8523817057) (lf 124807723647038) (lf 8523817057) (lf 8523817057))) (node (node (lf 12013854883) (lf 1026933973664432206) (lf 12013854883) (lf 12013854883)) (node (lf 6107521091) (lf 8264952088618760306734) (lf 6107521091) (lf 6107521091)) (node (lf 9003056068993060733092) (lf 1135043453861691476) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211569) (lf 7231970430594467725324) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138699) (lf 3539307) (lf 738678303980027936) (lf 1138699)) (node (lf 792729753094504590) (lf 123151745122332) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698602707) (lf 8486484157588052852788) (lf 14698602707) (lf 14698602707)) (node (lf 17114718415) (lf 1022408384407977998) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 98965106622508) (lf 12013723795) (lf 12013723795)) (node (lf 16711606425) (lf 963883575726948380) (lf 16711606425) (lf 16711606425)) (node (lf 1117015867454455960) (lf 927843783457488954) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783975) (lf 1022420480512458788) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946378253) (lf 981884783251111990) (lf 1946378253) (lf 1946378253)) (node (lf 8412634141899923931268) (lf 1026922976333217836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 9372062994310682837068) (lf 6510338137) (lf 6510338137)) (node (lf 3260681) (lf 1022439175163199568) (lf 3260681) (lf 3260681))) (node (node (lf 30239724199971) (lf 136348368306260) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436448781) (lf 8043708253324154880046) (lf 5436448781) (lf 5436448781)) (node (lf 66527500755045) (lf 9298276023513268551766) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 6125012664882062114830) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p32062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5c2f28f46927b261c31b893d047a187c34649878d5618dc351861d0d1625861e68724927b0c24745893d226a1ccc39b89611d2a0a6477491f1069e3cea4b0c29912c124f61848e8b0c6e1cdc348868d0c1a1c8c8f7893d060a261c7918c42930f0cc46484961860a258489b89a70662257a4b0c9a90662258249ec6430c6e0bec8fb91411e2e3aa40218a4b130e0a0c100893c9d533d4489b915d00723aa47a0849713ed47de072835aa3df1cd47098a4f14a201f4238846d1c4e14646bb514381ca01f289aca4f14a24792648cc91066e2ad2795c6ab0d46055c3924f2386762dfa788c03d0f460482774c293127a24ec8f24e959352269c8f24e8ba3de44d48fb82410c3a183439183091dd21cd439386430c6e1cdc1a982fb0d223a543ae8e8b228648041408a23134e292451a898512760d34124820124053a2e32186370e6e018423880db1e220a147958e8b043a307c1358f189d2b1ccc321863714aa47c423880db1c520a142d1821d185a3a547b4826f1e453ba618491f70c3a09048f791350e66190c31b873706aa0d4c17d8ee90d2247ec69a91f119c2036c1a58285185947ee77482fb0e6a1cdc3ae8f1108d211c48fd8a230a4a270a788cd29069a3342740ce811e2209b478c52038dd6199423484611386277c32883d70ee1480631b8643050201f48fd8043127a47fe7958f1904d63a2a8fed1010fe147ee399830923e21cdc89b91f513520d3c49e51f98efa224441551f78c6e47b28fac6430c6e454403e91f380860a228f8ca5314aa01f28f7c6370c2647b61a9868ca3d7036c03e51e782ae01f289ac7351c262d0489a851d1c4d44d65288a4f226a479a8f4c5511b2d479e39a8e131682149c6bb51358d56190431b86a308d21a443458417047e187406f807d09e6073489a51e585320a5c03e51e38cee0a128eec31723ba141a8f0c47f06d20e7a8efc2b9056e462a89dc7332275477640188071099476e39986ff0cf21d4a8ddd1bb0ea520de44c8836904f215441351d982ae08f48ebc0e700f947564038802a3a71fd48e8c88310cd473e2b490f6a39b0a4c14251778e5e0d348bb517d8b7645f28e5c63d0d72144a8e4c38b0bcd471e0d38288a3131cdc8c451c588ba11228c7c3cb00f943c639b90ef064e43c415b82b9231d470e3db877f8efe0172877c7370c8a094412990eea38317c431047778eee1f428dfc65b0d1546f639b8756a3771ac419051b982a60c2a8dbc6770d21212e1a1884aa36b21ec31447518ce61d42425c7370e8e1d14319884aa3671d14353850ca31b1cdc35e82b70572463428a51b1892a4372194c7370a1e1af419443258e6e093419251af849a191a8d6c0bb08951d5e3398756a357196432351a98e6e0ac419044f98e6e0ac419144f589ea01e427c51a78e6e0ca28d2c73702ce460a8d1c70902660bc226ac4610899133e26a86af099d468633a86468bd716ec2f5519f8e021d428cec235045e17728cdc5c30b8e086243ac77710ea18a28ccc5650b69465e39b8324a32b0a4c1ad51938e6e1d0c425c6a906411dd63ba884aa323228c422518f87de46361f68028a3170fa41f28028a2ff45fc455518985620ca28c3c5c50b8e00a28c1c47f0ada145243bc0bb049a0a123b8c5bb0c5221dc3b887d910c622a413b85eb08561d3a3b9c5bb0ff61ffc3b887730fb2218c43d8277230617aa8c2c6bd09ad460e2148628a30317a43edc7db22ff226443250f9a1f218a28bec38b0bd545ee4338883107145b63a7916d04e145e631d86370641447688e874ea2ef0a84189517584920a8418d517388ee12b28b8c47f0e1215b409984d6a2df220c3ee516d8fba220c456516b842e19f410d477f91021dfa8b4c3610741459e01b822f03ae07d28b2c79b22c722843d9516188fe143a07cc0fb01f21afa8afc2ab064143ae38390eaa2bb00d40a7807ca29717c41e2914aa2b701241b383e3073d10f621e8367073d455e8ab9159074a0e8c21b8361082145661df83c10821455e21e90e8a2ab055c1e89150a2a719ec1f18646a297011c8a55151808e08cc03e411381ee044a8a7c0f7029e044a8a6c3e70c8d452e10d80270745452602483c500f9451e01980f705a6044a051c03301451efe45087bea283011c8a05145845e011c0eb821aa287011c11991418436004403e513f808e08c410e4815913e205289ec7330dee44ea232c46500f944ee3408752a2731cc432e86db0e8544de183830900f944d62db872501c20c1c1849133879e01f2898c69f062644be44488990ff944b607a8118a20f1cd42ad9106a25701c427b512988ee136c25651278d06113a892c16102ca00a2891c8a70ff144860e181290361447e09981b2a1db43b428a50ff8caa43fa88ed103062d43ee2dc86d10c9e43ea88dc73706861d0c3198320a2330aac16c51178b82176a88ac7a511221e42889c7090d7d44460f1828b04c1443e39a83e70a2544363308746a2170ce40f2810b207544261e487248ad71cd423f856b220f0fac28651058e6a11fc2b583eb0a29440e454910191461fea87fc09b04c943f614f8312a1f707942e848298f1a227c41450f9914621da87bc7330ead43d61508318a1e70d841df86d70701229645388a4a1e3144c35e8326a1df144c876c485090e00a2875c5c30cfa08542fd50e986ce0e9a873c7030eb1) (ReplayFast.packedGroup 6 0x85a2f1c6a1052a178c53585690ea1178e36c896900721904527806900da01ac16d806f0bc64504006805f002600dc4c58943135a1a2c230893c935b250c034806d00d60b6c03785e32282003402f8013006e19d449ec9e5074202f448d82450c9e079449e47dd85b625f436c89690d42017c008806d052a262c10b8e8b14b61f746488a6a8fbb262c4a18201053a1bbc336835105c61fd43fb8883100e1f744588c43135a1a342a5867513c93a2e33885f492fb0a544be8a6b1d031bdc648c6730ea5310e332828b1316250c48d83510402091413849ad8e561d3c1a8898b128525f64be89e50cea1a2c22e8461139629042958a0092fb25f42a585531482285c37d84e90e4925f64be898b8cee0a4c346497d80721904527805f002201b448d897d14b61be433885f505f6085a4bec64f001a107402f8069017a250c008806d0bc608644be898b133f0bec4c7498b80de004c20e805f0bc60e8437582450cd61cac019803706a2080449e916d04b2096c7e9497d80da017c00885e3043201bc009841d07421bac3278943048a003403480bd0cd61cac01b832b05f6263c1a88201127a1dcc0f2917712d20d044d8493d8dd619ac39583510402401c84d84290ee119062e0864090cb219444c88228c831b5c30985da852b0a5401980390c82106439a897d127a28b428f8a00927b1cd429b893c930f220c42d497d939626fc290893c92cb247c3ae890e92bb25b43ae895c927b26ec29289ee924f19942f3477d91221df402e47b9905e06e440287b891ff115c8fc805c8c6f052403e4295927a259414a892711fe18dc34889871e3125ce25b84bf0361253e0df913f09c924fe17f807c926720f43d0c89f0f4124be279807c9257054c74548ff8c6e1a441a988fe922f199c37991c910c60b7c482c8a3110e1a7a47fc60d0e461ad402280490d56134c00c87330e6e0c1417d82931886245c499890511fe3d447a384a71d8124163998737136e24144b9894f12560d4419d8f3a924f0a544b2860d130e1a243918f0b226e0bec49348ff86620cd447f49278c6e011c321804305061cdc49389ad127e262c1a591fe924f1ad402286ab0092134c31b80470c86010c14187330e6e24cc4be894912563ba4493834d125d25f631b80470c86010c14186b5008a1aac02484d312661ccc39b8e81040226544b98f37069e24be2308f69125e3d82499c0470e661cdc50e899f12fa32444994e79837244d43d2479b91421e6a497c6370086190c1418045094e0e2c75e8e791d7209ac4974f0b9e160a528fac7b5037d458e5b68f8586622e127adc7b503813c2e238846d1e153cde4c1875d13293c2e77a87351e163c8e6de85371ac93c2e39a87330a621d746b64ef58a3614942908d4c9dd325243ae89389dbb03b40904d999dba15042a185451b313b7676e8da90a9a37da76ec54f0aa23652738cd9b0aa637926d1cdef0a8e368a4d4c5490a96364a3c3c7870ff71fec6b9851f1b9d1fee28b85191aa91e1e7058d6b0a563712393d1630f0d1ade238807c852b18dc14a8691130e1c9c17d86b70c8618dc3fd828501b644da3fdc7330e6e1fec4d48d4106a22fc24d4c34d069630d23fdc7330e6e32944d48ce88d6f1ccc35b86ab0e6e01140238a6d13660bc41a689908e4f25943918637052a1a44306861f0bfa24f44c3830506120bec2e481f90ff601f407287268ff72474774896a8e4f17240fc85b90e661c9c35a86ab00fa0384238846308da39c41d28edd0ff6047477a8ee9193a3c8c64a4ef597a23c8c5ec4edd8e6a1ccc76e8ee917762f642a88b989dbb1cd43998c9d190615446304e718d6a1aac738811d0ff614fc2668f5a8ff71ccc39387371dea3b747748c9d192a1bac3fd4edd8e6e311469781e51e16168c76e47fb9e1a091c39987271e6e0b943f887f71146201c3fd88b106260cb464e86650e9d3cde39a8ccd19ae14646554f0d853e0a8461f4ef597062f445bb8bd90dde0a84332874f05ca22ac3f9c8990fe539c639a87330d6a1aac8fa84d30af63c3479b8f851dea39c412d85a3178947d635a86ab0a7e13447ad51ef8da2222644c88890d3d1f9e45187e6907f224441f51e98f621e3644f878ca2f706e489fc83f226b22443da4f5b8e6a1ccc7a08e211b5e15347014f419e8247a46f64f418a9e154c6d0429592ca261c18482949e471bac33284d309a214fc1c3874f22fe179a14ac61f1e460a548fa4f238c1a3c8c39b82fb23ca44fc4d98a5d128a2644648c34f19213cae8e887fe9e471ccc5368f198612479278bc34b19d13c0e37884ad22f6179a780c8a10f0d3aa60aa8e8b81c601f24d4c34f17d5259649e89870d661aac31b87370d1a1a2c795823d01ce2594745807d22a201244d985f514ba0c141a9896b13520cb448e4e8b8e6e26c4182835312d23aa4196891a92cb1cdc4b28037060a0d4c17d82931d523a54745894d12063ba60f28f029d5300dc01c8f5b1e02172c7a04e8b8e6e3a2c74a892906a225c274ac335066223f2745c7330e6e247c19a89b492cb039c355823d1e561ccc35986370e6e01f48a88019009217d4182835305f6310c48b873d1351245e4d68a6112ca262c48b81e506620d348524c9184023c6249ec9870d6618dc3518309127a184c346868b0bb6177411e80e7007201f400c8c43847a0c140f849a99eb6)) (q (ReplayFast.packedGroup 6 0x45aa85cc0df014542c62e0919ca13b01248b448778d0621da84dc7312219426639a9182a12b1cd48b0507f8e6e457a21ec049087941f601a914ea0c308d48a54113806a044a82dc14f228d416604580a2842f011c10b4219808e086210dc0470435087e023821e874701241d143a780920e9a1d0c04907410e7e024839e874b01241d25007809243a23aac7330ea91d4e39987528eb31ccc3ac4ffd8e66439a10ec047043907ce01b81f28a231cd4288450f8e6a143a28ac7350a29143639a850c8a271cd428947458e621d12053c033014d07862e381e086d717141b54119806a046208ac035022902f602180bc8bf7170c2fd4fcd806a44b209ac0450269029601980a4815300cc0544117806a045a08dc035023517762e085dc8bbf17042ef45f98b8617e22fbc5c30bed17d62e185f48be7170c2f941f1806e07c20fcc03703f107d601b81f483ef00dc0fb437f80720dfa1bec03906f90e0e01c8382870300e41c0438580720e12190c73706410c8e39b8322864f1cdc19345e18b8217823a3c7310e8d1d0e39887428e831cc43a0495d8e522572320c6570c813f2639a91ca9d2b011c8cd4c43807243ca3b2c76500150da61d185c506d21afa51cc63f04a6094435f8a358902120c0144435886a42142cf9086886b16942d190cc86cf10d41b383a092ff1a9435687248507010c023828292e31b5c309872492cb193c0f2826092c70ac48d1495d8e5a1cac710494d8cd21bac3a748e78dd61bb46fe42ff85fe239a4a5c94b0a9615246cb494b9b4e154c6fa45db8dae44242ed492f922a16da492c3c307920daa48ac4f1125d1d463a88af91aaa148c6b5490189e616d247ec67507c6112a473c2fd00f921ee0c3818b1f45219e7e081912061216e27885b68ff3416c7fe842320b11dde022804705e11d463a885390a4e37123a8cb190a3e2cc22f1c67508ba1a42282c67508c61a42246c6750c3a117c345442780de01b4034806b0bc612344c5860d10b6109c1828776884f0c1414a806f00da01a4035848d052619dc348898b0c1a216c2fe913d0bc61ca401c864111ce194c17d8505134e26145248a53048e0d3437991770b7619943ff88031106201c3ae886710f622c451a89270c521d3c230842713bd1416034806d00d6262c306806f22820a4c33b885b0bfa44f414082430c8a23f4480895d0d9216e4329872903ca0a7c3a88fcd069a229c4c487f9110a1bac18c869f02b2141423a851312fd240636485b90ca61ca44c9896d14be0a7437981e51f9a229c3fc888521ea1a7c0ac850508ea144c51848fd8d9216e4329894d12e2079414e8f0b0b9d1d4612381e5053e1d447e648e7891a44f44b285e290b70a4c33b824d05020bec8a045e98b7619a437985e88fa7230c29d8978891b0a5424685e28bd308042f447779d2a253419d89028c971ddc3fc448d860a017c036801105f6085c79d8037006600e43208e810c9612343e9833b124625b44b183510402425c12f8fd48fa700d401b88fb123e23f448a83510402425c15f9044891b017c0368011042e00cc01b80390fa62404377848d1246257c4b1866d048a0d442dc82012172425c7ea85cb04b617a43ed8270891b017c0368011042e00cc01b848d127629241a88201212e42dc7ea825b06a642c2246c65303ca0a7436686ef00be01b4008821711ce0d4416085b90e521fac3f68883100e216c44785d10d3e123449848e7806e425c3ae88e7040224dc62188ba91cf28e462188e6920300d40198037128e25b45298a5f03ca080484a90391f9223dc0c1835520f91f4e01a803311f6247c48a835104023f548228191116d192e4c2894b13262494480864b03ca19b4122833b0fa60984492805f00da004410b8069001a00dc830826904da401c3a6875d017a42742b389808fa70794364864b0b721ca43e987d71132201c42c887f0ba218a43ae83f713023da44ba50618eba26044618c438396310a4aec95512ba14dc7b48950a0571f9416049659212259429b8f69120d3cee2e18f3a9f9b16e442b87d10b9e09842fe828b0d193eee3f587d591061f527b4c033007211a420d4f61a0c640b40bb8fbc89ab19d426a4f51849243f27a3d0611f7605dc8154f3b8c1a1be47454f378cea11843484f198c1a3bee338868c988700d401980371e3126b64d690c6904b220c41249ad8b9643124bec8871f7e05dc832488782de060c7d845e38bc6183452d85fd0072190452788870cee246c149913d14d626b44be86650dd61cac32785b90da2173c42b885910b6229c44c88830ff221843e987eb0bd207ec1408243049a26c414f832d1e6d221e2f1860d14b617f401c8641149e16e401a805f002200dc0368943043219a462182fb131e1bcc1008efb213240e42f488631146221c182860d14b6263c37980390c82293c2dc89690da20a7434f848f14013cde18c8265058a05dc4794f258e5e09241a583129e3340f483f81831f993c2e1608ee990b6220c3f54ec184c23af642c88990fa53ae631d8690933f44bc34f42758cd21bcc100918104e9178e4c580370bc6310c2e18a5b00be0044036894304323be4100899e988700e43208a4f123626b60f2897d860a25a249ec2231e491f7633a84610d151d4645387f90625178e4cf897d0d42017c008806d05b61f7452085e314b619c4745868d0526) (ReplayFast.packedGroup 6 0x54427b52a18c3e109c03e5271a4e20df2093c023003a049c920529f81f24a4a101c26f04054a760a487230e421c6c2fa82eb01ff04d408080ff0d7d4a6e1c68797903e1e5a94cc67d05014a5e0768110883718ac31c84148827106c31884128f7303443dc8454a52b0adc1288326a527053408a45d3829208cc175830a8813174c204837ea523054c06b918ea51f03bc0b7810ea51b0b4c08b528b8e464a2632b8620a50f1b7c2f04917903e1eaa226c91708994a1603884fca50718ac31c8416a503204c3cf527f82aa13f293ec7030ea946163848133230a468a93dc7070cfa08542fa4405880a10343235279828203b42538122a4ef27442a889eea4eb040c045831d02d949ce8e887e2a4e313dc22d839ea4df040c35f526d81da043a935c5d503e949a638b84bd09f5499e08680050139499607b8114a4c7175c1c0526181de05dc08744c7886e131c1cf525f811602923ccc10f0f321e8443f525d83d6496e10387c50f7949661b088a70c120e0291ac10d246a04823d6c36106f91e96078815d02421e943d6525787d615bc28a5255846e07d2929c23903e5463e01c918ea4a30ee42d080d111fd493e23d84771b89433637384df0a8212b2843d0d1219a163c843524d8e5a1cac70f524b81e2047a924c085015d491e7bb8f210bca3e1a302c77b10e21812922c47b08ee371a921d24319361b4c6f052438d8a1b1c6375241946a134291fc24904e5229e1df88a683cf07440f3523d9d660afc78751138e6e0ac4889523b82a2046a91cc2b9064d48de06e80a8a46b1e6c3d1523381aa02a2918c66d0e9d48be1a184f8a45b093489d86b1234d48ae3269214947328e41905229842a0bc2913c63b234d48960388114a44719ec382839d0be548860f286d10b9d487e14e8888a3931b743a15179868645e48e48742a43b1c0c89d521b8dca222290cc6dd068e1d0a90bc1e5058148561b785d088670f6c3378432a4271c1435f519f8cf6467a2fcc6d70bf1484637b8754a41f0224014520d868243dc31d907ea18b1b5c86244af89ba12ba905c7050be9482610085e923a7474c17152078b761bcc444520585560c8a493c66f124d480e1299196a40309348ce51c3a38606da8ffc07b00ee13fa8fdc1fb0bf547e61508314a3ef0b048f0c7ed0d3d4776119821ca39717f42ee51c98c5618cc44551798d421aa48bc8752a2d311dc8b451bb811a028a8dac15300f946ce1f3850c8bf31be42fc519f873a11128cec34120fd460e37f86798cf21d62415c807105517e630485f30bf218ac33e90b12306085a8cdc0db0509431637c86090e4a136418384ad070e17cc2fc862b218a460e0eb85dca3030d841cf5175907621e28b6c3d10be545ae11a8216a2d3137425651618cba1b6c3a046199066224a2edc6190bb5457e32f837b222d455e48288a8a29f136438a514b90b2211a8a3c285050e092c10d513f849a0c8289ac5ff1e071934781512f88b616ca896c7670f1d44763188740a21b0a44147807ca2131a0487b50fd8cc21d0287ac701227543ce3308742a1db19fc86350e9846e07e2815c5591ea311fc2864f0386de173276ec2490635253641188370959249e1228872922f18e422348a786c20e8a450c6d120551dc63378770913f16ec48b47738cde1dca44cc72f23b9225e2dd8f0291231cd487645db8b82176a13ac5bb04e9223e37891c8911b1cd48d9488b8e6646ea443c04922ad2216395894c9107061444348818e5e3d4243fc03d1db921f62dd892690c30d2c8ba43178e5e0c5a2e6c5b90b990436016810c8bcf16ec2f341e9805e07a20f5c02f03d5079e01781e686e700c41b9437180620dc21bac03106e9028601580a0813b00ac04e409f8056027a091c03d0245048601e8120824b00f4092411f807a047a088c02d022102b601d80ac815f00ec05740b1807602c2102c03f0409081e01f8206840700fc101420b807e082a104c03f0411043e016810e90ab1cbc87a438f80820e3a1c8c04107210e36020838c872701041c947bb914e1eea419c8a710c120b645388328fdf229c3f7476b91021daa407c881101d1f2e44087ca8f2722043c9481b910220b240cc88110351da64488768901b224440647c991221f223d2c8910f49201e448881883ab201c0ea47f7900e1fda3f6c8070fd91f5e40387d69077215441d483190aa20c2439c8832369216644c88968fd322643f4485391322162402c80510a5204e402881290a320144394843900a210a417c805105d207e402881e854f2144153487190a221c23e6c8510f991f0642887c08ecf22843b3480b9142202a3b2c89f0ec91f1644f87c48d3f223c34f4879911a1a7a3f1c88b0d3d1eee442869e8c5321fc314478390fa18a23c0c8790c510a9e3f182a683ab1eec0ea405d8f0601723bdc78100b91de63bd805c8edf1de402e400b8ede002a3b5c76b00151db63b6800a8ed31da400547678ece002a451c34f0cda1cac0ad82492239200e401880711621d3a422c8a91146211428343138e5e0c4a18dc72f06350c56397831486331cbc18c474f8e561d3a283c72d0a0d173e2dc85ce8ba316e42e8436780920d9a492c5c512493a063998e8099231ccc6484e8b8b863a2a47ec45d11f9178e32d85e29ed3196c7b442958e620a52873c04923c11d5e3998756a18f1ccc8cf50c5808e))) (q (q (ReplayFast.packedGroup 6 0x30404f53cb8cbe17729d2c421274915562c085030aa94f2600b800f02a20f3403e53c7878601f29e2c08526e94f0e38d872101f11c9e393809ea7830f0421d839ea77f1c4c27253bd82464eee48b8390901f125c1ae9279101e0dd2791c1551e454ee600e80a2a76f055c391830aa76b17c410d530da61a06e29d9c177274d4ec61e58380a75f055c39183d109f54eb606e80a2a7570d841df837ca7530f2427b53a78106027a9d2c3ad071939e609d8e7902414e8e120807ca743020406080aea73f184c32b868ca73b0f0c1cf539b881602929ccc4ab07194e5e1e685ad09f94da607b9368a72b003c00b807ca727003400a807c85ab03e408a42c985aa0b2435f5391875a108422a52679e02499a9c7c07100ea13fa9c6c3cd01ca11ca9c5c90510c617aa25bc3cd086e12dc1cf4005800a027a9c4c6fb0df20e8a9c3c2c903e94e16120862085af045c16582d70d7d4e0e33d85f4a7030d841be84bd114e0e7c37c845b09e94a3e09f928ea6ff0b3c83e408d811a023c323537d879a052c25d84f6a6f7175c1bf5379884a02ba931c3cb24c54dde13780aca19b08bc8665375884602ba9b9c07300f60294010837ca6e30d742f2838ea1db03540514f238066037403e45738ae643b23c3d3710f0d352e32b87dc8f0f1e1c791852d0a62352a9b8cef50f0d1d463a8937126e614ec29b8aeea6e74dc4587853d1a954dc629485210a4a2baa9b7c56f0a194db625381208143096c050536b8f9a081a9b4c151022944ae03a912aa6cf090411c85dc8f3304e4076817b0f314d96239827b8cb61062049c09304f602f28b2c187037245940875363877e110c8c0513381ce44ca9b0c0850159220e16b8ece82e7220c7c881731f353b362538ecca6bf02448c34ed99eb205cc76c535d81863a429adc13901da047a9a9c6ad0d760674178534fa69e3dcc1d98f80927b4d4c49e8f0e83cf0afc0f3535981924d5e041809ca4ab17042e39254a6ab051407a8114a6a708ac1138ef8a6a300c40178f04a69f0eec1db8f6ca69b03240688e6aa4cf1e6c933534b95ea17fc5795349811202f2981c3c326054d1e0ab83c309fd4d16775816f1da94d0e43987ff06314d060a6811a9aa3354c6a885ff1a9d4cfe060877ea67b044c0318f828e4f1c9c0dc533b8b82171c0fb5339a2461f9299bc01d01494cd62e58eeaa66704ec090480f901e1e9a998c041007a3b12997c5a31ded4cb658a85ff16254cae0a493298d5a1ae42e185c509a6134421b83a0a64f0f44310531f816a112a460c8c1263d4c962e085c7047607d2991ceeb0b4a3db2990c5c10b8a0e0298fceef0b3e3bc2981c5c30b8a12dc1d148c18b4616947be48bf917e230403e48bb917622f403e4f83806a4c7a767c14f02353a7674e8e5702ea061c72a93031ca13a760c5817f03223b3c9818e9c9ef305d499049618d5a1a941e789609ce31d246cc8e709d973de47c184a71d954c8676c818703163acc739931f81ee022c8c3531d8d4a1d0298dc54f0a8a346298ccd170a9234728e0c3c523814c5e315863305094c560a584bf02694c4e0a584bf26230f0c27d51c1846a4702987c3610701132e1f5844a898b131426586bea61b1ecc3cd810ca61708cc10d50cd83ae07c2857c26f215d3f4e23d90cc9f4f3f4c1708fa6a61307d48b3823b0be94c1e15b8251064145ae2fd916b0be54c162f0823b222d4c0e0a88112a6031bdc3a952ff81ca039c1ad50c19fca42a412d90c0a5fb037c073841486ef196c233837708294bee34386850c8d06ce022804303654be60b3918da31a4bc297bc3e70a214bc60b38891234d463635e918c91231914128825311214b9e23d8506a5934b248de8aa325ce2a6439f92f125de2a82978d2c9117622f497884f109e6479497b87230d254bde96492f109e222f445d8471226d4bc645d88bd25ea11c42379136951f11a49788a8ea5eb16d40e791370c3a4bce1ac8692a5e314dc549519f87c611748cf52ef8eb62a7a976c02303e94bae338860d0d1547263808c90868b19641a291c8a5934b2455185690ae22a6454b851b22f22a82964d2eb0abe2a5c9648a92a5d74b9c54c4695a3ca1a4e34a862b0d254ba632d84690d15223e2dd888ea5cf1d7c3ae8a9f15424b961a192e38daa1d12284c6bd0a1243bc8d3518d8a2a0fbc8c64f5b8efa3d6a970c3d508594b7e8d281670c8a469a96ec16706454b6e1a191a8a2a7170c8a952d987ce426296bc55921294b562ac91b2a593148428b8a99258b2a8439fc73f14df19643a3473fa5a61b6c54d85b90daa2a7c36e8a8915261a9c957832b0e7e4b241a192c514de2a34327824703ca4b5442b87d10b9e09842fe85ff05163bec54e52d58e5e4abc89187bb063211e423b8159152e2a542ac850ea5a719643a052d18c0e19c434552cf95464b3633991cea597071427585b4a18f19cc86352c98dca2a7437386e3152a2a8c2b19182a58f21cc3f152c5868e0d0c544829f15194b0e2ae8758a58308ec0fc52bf87960e1295bc29d0f7542b624a90aca55f4abc95b52bd868e1d1295dc38b21b54abe95d8aa10cba4aba95dc6cb15254ae608e82e4a56f2a6c3678a92a55f4abc90c8a88a56b1ccc38182a90d7d4ace1238312a563198490c52af8da62a4a956c24714dd4aae0eb8216a5530db420c52a7a2324a960a78114a547) (ReplayFast.packedGroup 6 0x157c8c6538b8dea16ec1c5938b10f20b8441d84b0a60b178498281f0a86f1b8c3768db6a86b196c33a83e311fa1114876930f082946b634191aca86709348d3543187c6196c47e90ed082d4a9e04580a68feb1fd407b925322311fd692992a684e30b8c138916f0fe9439e126907e887b49ec87583c521ce10f4289542f962e354c04d8ba0a85b17f41458692a857143c288848728530fbc014446b890a0fb4286446588d61192a13c6750ab6112a9a1c72f2685474e10091d3284b17fc2f45423a1d649ec1e2839ea5ab11fc96a488d8e8e18c4446541b865a506a7e5c09b06723f2a35bc46f0d6d50860e5835aa5670a7c19692b2a83f1ff4a0ec7e90581506e14f8247062650663fe93f78fd2485e36892168ee31cac3b8538b8b764e2a950c61d254128e639b8a38a7df04fc9f742d7829e0b5a8b2c13f22c949c61e09270a53b170c94e5251828649421b4c04906d14c6e1dc93f69cf303c473c480f875e203a98cd31b2631049e03581268f5b0f1c3d642af85420abaa03c3af280d006e1e3801a828f01140a353c5818e4f12050c0cb01414dd60639374a6f3031c9bc5371876e4dc29c0c3cd27014db609e936c83cf088c0f3529184824a42945c3d125154b2e2b292caa4b30f2c92c526987a249a20eac5bf03a919e637f8678a823052ca0853fb878a4fea0fac23b03e910261e7840888730f1421c526b847649aa9cbc155272d4e1e11c9386a6fb169c9be53b784824eda9bdc3cb26f54ed611a93b4a71b16b49c6536f87d64dba1bbc3e506ed4d660b89358a51b053c946488f8cce223a968c65725a1131e1e084c6a55708dc0f9487f827221fa43ec6eb10f921863978860951b4b2454650ed811243b2117c22f25554d260a6926481270364049530f877e4c3a8c0c0d5269118be1df918086cf0f041b342958c5e0a5284ec3bf21390abe123834d06250ab615782aca2bf18548af5417a75617caa0ac7070bf519e62bb8678a8270f4427f51e7847a479aa08c4c10269503e48287f105c5220e0a78882a7970df49e58380a81b0ee4069876ea81703840545409879a13ea441c88305a9501e25184210719501603d8079042e008c09a5403807a04f43be540183a207a29ffc6d70bb94ff62ba84cea7f717c41d053f9884a02c20fac5d703e94fde2c3842508a94fd69dc8114a7e7037c82c4829905211529f8c63b0c8a113a9f7c49922c94f26706875b1c150dfe0a893c902290d8e1b1837c803700e4070840b00fa006c1bf4b0fa0ba2ca4587852d16614fb637d84d6a7d7102c9d553e981b602f2899c23f2265025604b80950c8d17b61f893aa887317b421c83a0a73703849cd42ad855a00a29f3c0db08e54f8633a83e30cb6191a8a1d3390585051e0a39142a3fb0a8417391fd06254f6636a90fca50b0f041d051f5818647d2143c075250909fe143863b04fd103639a840d01163f2404653d5866a2b7a9e9c2b1227d4bc614991e281f7053408a926501f6144a94fc0dd20b1111e0e5844720bb4f4c28b851d0a362c62223c1cb20ba111c8d8cb291b7a124e29d8e0a888f072c0e18447202a0f9c9ef86af092646c429d93d70396237c46e929ea3630f9c9ef86af039646c49eb8dd0a363072c8d8875b1b9946c60e583e713e627d48d893dea53f072c59e91b10eb62ce28d8c1c727b6187489b4493a02a0f9c2495015a02a438e58890558a6e2bc280ac53d0a763532249cf5109262c4429e93d91a99124e29d853727b22bc2223c7350396070c5208b3b1b9e290c29c8d7307ce3d449ef8df50d4e11d435786b9253e111c29f819b0ae215bc2848e351b4e34bc33593d90dda124c66b835505f60bcc7188c8d09ba0cbc085904c89271cac150834d0e9e22ac80a8eab20a6124c444501582f6125483d44478e6a072c59d8dcf0a7235cc1f393df0d721abc353929f0d7a3d445218a410386071c28892f10332059469793e7088e01f417b8cd71922405471a834d2362415280acc9111fa1fe64a58e34888f072c59d85391ae6119c03d86af039637d459d85391ae6290c0e181c70ff245642088447231e369c9ed8e3109ba40544a587551c69405680a90e50846438a3fccb3b0a7235cc31587590896028c71a8da70826252c1df87f9032212547f8505d8396070c0e393d50a6614d42978dc51aaa1cd41f38f511b724f7c35386af0d724a7c9f0851102ca41749f3c4f7079a0f249f1c0a3082541760cc852f0a6614d46aa905d11fa363a82ec52f0a6614d46aa854727c64f6c6ef84df20ba064c1aa90d0a7c71abc5018a010386071c120807d231e4f8c1e78de3082218ac3ac53e187ce4f7c7a88a031402072c0e181c70ae2378c9ec93e300fa09049f053e58ce217ca9f1ca030386071c03d865b08ce10448c793e1a7b61d7c6ef53db8d5e1a9c39253d98cb64f629ead3d50a5a14ac5988af907ce4f6c35793df8a26066c28653dd871617fc44b53db8a5a14ac57c88f511e6071c9eb8b4f0ebe2d2c89b861d08ce4bca9ecc4f7079a0f242084f518ada3d429ebc5710ea94f565878b190a622bac1f393d70ae24f529ebc50d0d5e1d549eac75d16354f4e9e98b3b0a422c429e9c5290a46373a9e8c3b306ba10849cc526d827249b2226c44d114e4eac8ad867b08954f3e03d807709ed4e0e2818b1ca4df0e7c9c183a2820b041493753cd8102)) (q (ReplayFast.packedGroup 6 0x13748b39042aa1f19d422e9499261e104290ac43d0cb24864537874106561a9c90a950f2a36547429c8b88aa3b042c362853926720564a6c850f08ee15b46ad551b887a196490c85391899543e21e86590e821a9c537832b0dc61cac2dc86c507ce144c0ac950f02160a7c99c8f51175211dca8cc7bb0fca0b0a99cc29f048e079418c93390589543e21e86590e821a9c1f3850d0a7e144c35486a50d42486418687311ea231cc23b84dd26de05940d28c5d05e219ac9ee8c890ce248a410982552299485639585b90d8a29fc5599509048e193c0f28477163e15ac581866b1ea20f4c1f3887515e2215c90a522f9ade172421e8b290cb2486463d810b2a1e347496d922f0686094483e8bb32a2707dca88c1e5067240eaa87cb29087a196490c8c7b021635bc362832f2a172ecc14f82470c9e079416287eb130e1f542e794f512ca17f4703828b1df551a66b7843d2a1e51a4a5a884b1a6151a621e86c5296a196459e9219191e042c197829f178e091c0f294dd058a0f9c87e87e50d4e448ca3485129adf542ca888d6f2a25545e36d90fc9adf10f41a18d6f2a2b458469451b7852646da6b7c43d068e0cac6b74eafa96622a43a74d6f887a19648b08741166a2efc3538eaf07ce14e46b74eaf990e0a7c59a810b048e1b8c39586c50e1a144c0ac907d063247547a884f51be211dc26e8eaf0d3d544e21e91611c09544621e94b522c238a2a87d4b51c1954360b3922eaa1729bc21e5509865a5362a83c0bb0d0646b43228284a9fb1cac2dd8665258d536614f86e30e5647de2dc81e523ed52f636e8744a95b448c42b443d892652f45218a41087a34bca44816721dd10f624994bd296a38d4371872b0d8a1c341868b3b29b213d46fa847709ba0bcc646829f065e10f4612834f049244c221ecb3b191a042c6fa84770e5653f46d3894b295a12b441a89050b763abc716907d08795416335874eaa070cb489855018c0e1a32337c66f07aa21d2a5ec75b092652f4a7fc53b167944c67b29130a9070f6ca4154fd8ade02ec890811b06924132a7dc29304fd53e632b9116a9ef0de41b5542988d650a4286546f8b7651baa7ac5ff244153ce9e99307043153c6268934709ad53be059827e856b1c2423f81330ada1342159c2b3056953b6a0594510d2153ae0b394e4a9cf0faca7354e995e20dbc59a54e78ade1442a72c56d2129512ea2e944aa9c7440434d90f8a9c340546b994df8a722ceaa6ecd750a722cf2a6dc037006a0b62a6cc47f0ada1c240999171268e1342a0bc671282d535e2fe86071e0634a2a0bc607282e445aa6ac0bb04fd534e95f8385078e1a2aa68c5b9133d533e0b39432a9671cbc88094b2a99b02ec47e54af9f9252bc28954cb8e0e3a2aa4cc45d2932516aa63c66d298d093e4d1853f0aa2340c1f18683049d53260d881ad012202f2a63c66b1801531663d8c8f0aa231728d7c677235d124e82e8493161d530e1e484fea9831a9c26b448189a2133c24083a08d6b16ec1ed946e849f134426786b50d72120c2408049049d52fe0858ade82d705ac0b49186a97b1c0c9eb521f9882487c65054bb89ba2ea2a5cc8590e2922660ad8898a96f220461254b58e063242a29c57102ce514aa18c45d286152ce34d8904a963181c34754af890a121c127c24f0c8d516e32d845d28b552b61c3838b21d638b2a55c45d07c610528e5c1e30db6472aa32c09528c952a60c78fa8a94f0e6c8b552a981324aa2449c893256f1ba495b4f118ece04e478854a58af2460aa2ec039006e1782a25d44b28b94c360b7930ca9470e2c25644af88ee12baa50c4690cb60f9c20b549f8a6e14ec57d413187b621ca083c1310906041aa4ec60724f5486e2dd921aa22344442ee549b8d5a0ac48c481630eee057c8c35499a1da1122a4bd3ab222d525631e86bea5ef059c97b54938d961ca423b9460887b508c21e846a8d37189c34d8312a9230fac288548f8a4214ec599548d8d4e144aa45c10b12d952260b39188a90f11dc593445587761152a42c6f90be5520e33788728f971f2c3db54818bfa49eaa3fc047009217eaa3ec0af28f747a40dc4727810603240b88726a8f3197c88b530d81de04fc98654618b765182127c24f049600a2a3bc3eb235951d62af85108b9b193c2e654738b76199c439547188fe1afaa37c66710e94bde2af92f6a8db159409981aca8d7009c1bc9304856b0ad4014546982b20c62a2fc6c528bd519e34183eb0c8d5196082816ca8c7157c23554618de22222a2fc5bb0dca50e222dc3e308b53ff63408ffca8bb4a1ca2e85dc895f1b9c257545d87960df2a2dc3e3082d453632d914ca43f1ba490f5047813619541314fd9a08e41cc0bb8fd8a8b319544395457829e4992a2ac3db0a0d116e22d844aa8a7469c31d86450eb21abc28a4407880e103c323545181be02a2a27c62b289318e42085063a892061c831544d8df217d2a25c1ed0051182604690b88bf31b5c30485f90bbf17742ef83bf06c2197c1be5063a89205ec831486790ce061c0c58f9ca89340740ba902c873701241cd8028a88f258c988c233043145b627d931122d9511631c8514a887038482c5299842a4a62914c7072451510629c85231ad950fe022804303610ca619486450a2150f686685ef0bb950ee0ab84faa79700949e554398e5a11e4482518d82ce) (q (ReplayFast.packedGroup 6 0x17f40fd868b18bb17dc1e08472972b31cc62e84771a5117ee386838509ea093c1a682a10dc619c42e181bd0e5e1cc41f390fd229a29bc3538243065614348bb853f0ffa4754a9288b12a0a36521c2c24f069a0a843718671037a196490c86c50e1a1c141c29223073a17f42fd81fb05c61fdc44e871509b2174c9fe4385837a458436281bd049e196490c91db0dc60e148288b9508f2340a828c34d0542531462e952318f50e161c28671037a196490c843d0e1a54fca93856d073a346414b829906163d7609581c32991369639785b90f761a7c42b91d51e064acc5c44d298e5e2f7c5b38c87189a092432785b907aa4b1a68cc6710d1a1a443078611112611ca1c2c671037a196490c824f0d8a1c3414995010fce0e145ca847918f6340e7028b29065e042ca854b958dc606f432c9219049e1b144d28cf318ba3694a848b9499e70d3415085512a45269612782a10dc606f432c92190e5e1b1463d8e05165216e4197810b2a311f9e32c86711316183c1c2953f2a4e1f9a449c0710615093e0de824f1047324435092d2849f10f40de86c51a62093c4498823134a346423b8d2b0cca32841a88bed0e56196414989a32432178c6208d03053a154c9c548239a62224c21e8ca1049e0d445f681bd0d8a347423c8d2b0cca16ec3958659052619dc4d1868d0d22486422e953908a2487c68180ab104615441ed842e934b32841a88bed2a4e268e32c82930cee1a3434894bf2a720f3c05d84729127268c68e8d3108f210f4650824f06a22fb433e872b037a1b1432c829311261a3490c95010bfa310469485b9256e215c24885cd16f9268e21e8ca11a62093c1a88bed0e5606f436289a31a3211dc26e88938cfa1ba432c82930d1a4864a8085fd188234a42dc88930e29268e21e8ca11a62093c1a88bed0cfa06f438683852a7e549c1cb87e78cb253ba1c2c57501764732127cd310e5610f465086e9037a1b1432c921918820a744d18d1d08f20e141278d2b0b7619943f3940f134a2fb40fd8d03052653521c2cd311346347421e8ca1037a196490c8c41053a1cac374870d09ea346498c952509ba22ac86e851f0e9e15ec679866d0bc60a4c5f6424f837a196490c89a31a3a11e4620872b087a1b14382824f17da19b44d28d030aea488c8cf860f0c0e33cc1c28d2929ae0dbc7ae49a58e56328437485510e9e22ac90f85b92a29093e38286711346347423c843d194206f432c921918820a7439586e90d8a0a4c4c595010d2217f469484510b7250e4a0794d70fe2208444a81fb19e60b9438a827f0bf6178c08e84d901560e1c681824f0cd610c24d1c1bd0cb210f44d189a50e62414469587e717da0a4c33b898b0d220f3ca9c80db017611cc1f390fd295e1a9c0d3850ca97f01cc05991468fcf10f465086592432310414e86e90d8a08048e982e31a521fc489c87e7065652fc1615051887a32840de86592432310414e872b0dd21b14386867120a213d468c847709ba3d94482940f112a07ec38a85fd0d1a17d41a986a10e89414633885c3037a196490c8c410e621c3438295272a7e33cc9d594171a520dbc4418adf02164142a0bc6590db6505aa6bc43d19420a7437486c5256e503c42b81fb29ae3a2aa77c6710526262c34885f129de11ca0dec43d2a6a54b4aa381bd19ae10f443cc521199106f6a9a952d054254bcaa3872f10f21484a9541bb837601440de55498cae262aaa3d53b2a5d54c6333938aaa5f10f4a98834d1c6a0d34a7f552daa5e54eca96554588ba46faa97d52f1a5d4736341839d27e24732a9fc7050ada11fc26b84cd0be604aca095535892654d4a9dc5710ead54d6a9d843d2a7e5514a9a8cd6aa8b1c3427a872f0dd20a84aa18b3b1c6a37d4a9287fd2a8e0abc5e2553f887a54fca98d53119ad54fea9d84930542550c71a953f2a8a38b42dd86652a960c543ff856b1b4e549caa48d72aa831ba4aa0554baa8e2ceaaa2c4932a76550c71a82a10dd25512aa4d5291789551e1998bc4aa8b19c42e1847f0e6a53842b5953f07ce45346d3850d048619ac29f88030635550e3ad94feaa8308041714f2b90c23cac2f4553f82b25392a9ec159213154ee697853b15bd54e613f8235228d540632b9500aa6f0f3c2395535887a54c2a92c6c52a4954ce124866eaa631d6c66c552daa5a3472a97c75b1a6154b62908d2eaa5711e48ed8e2d28be20d48ed8e2d0dd247243ab8df50a7e1374256838b0af2369a43cd1db0dd21b1470391c90eae16ec6f2853f08ee137443c883b0af212b41c58d9aaa531cbc1239458aa4f0f9c7a8545987aa5162a92c47709ba3d94444552388f219ac3a788a929660cac3a351358d8a44d23edc7db04ed548611a821ca5f315c497c551b8cfe15e487b4d6f946a0e6c26994130be510f621e85231add544e191930720fa544a21ed51b087a212c56f551b9ade148ca8d47838c9e1e0aa8fc2930bc5546e21e8d6f08f252d459e951b15661b14537916106562cd4a6c8a7eaa3b02540b6543588ba50d2a8dc43d257b1b7495e4ebd9d7a2592a86c347227151a60fb910aa45f07949108ee90589485651a84d29adf35bca34922f242a10f4a8d951d2a1a14e4679551daa1a2b7aa8dd215087a0f9c33085c90e1a29bc90c90fd0686310435086a70d522b7c5be810b03ca144c286907d1ea2069468c84f505e2) (ReplayFast.packedGroup 6 0x19ac60145e98bd217de3ad8d248bd305a42f4875b0bed260623486928bef320c1a682a10d8a313460d8981166117a60b4875b069a1cac2f48b31189a10f66f682db183610f42dc85bb1c26386432b86df0c0e352c2ee8671222e08bc31785f68bd3072c2f44da5a36e196c6adc5391ad517a65178a2d0aca313460d8d030bd20c0c6ad4d038aca34a427585b08bd328bc51686e90d8a340c18183011ad61adc32d85b50d22136433887151c32226c8e885e89ab70c042fe86b70d2534a614b86b71a33159496585b509ce4792681ca2f145a1ba4362830306021adc2da869309b21c5444d898723a23c0c2f48e130c0e3862644c60f0e0a19c41cb85f2990f11a42d94c4d8526508260fc53b0a6e2b525e0c14502692dce32b86df28952d9e1f1950e9303042c1979143110117ee2e185fa86370c6c3a048918c0e17ca43cc10b065e0b0a21ec24905421ba4362847711121ff44308181062507de3389500837b291c3ad8a4282d310f40de816910f2335c56483430e8a0d1489c8b730d5230f40fb8cd090f305a40de843d2a8621e44c1898125f105a60de8169237a06f40b49179092615c40b44863847a45720b4c1bd109605a23f7c10b067241220fbc10b2a2505a682e816882d70c0c18091e500fa11b43484169a7922f0421e81bd03ee05ac5b386e90d8a1d6c5218a41191a2cec612829d02160d44336816906560b0c3f288a50fde1d3caa082e30a7e38b40fd86710c0e3a2c44886a110c5224633885c10e6e059c448914c82d31d6c6128351191a2cec0b4811920920ce45e24169857205a4191416b849a170439b8657052619dc0b5898b28ce54043488615297e11ca0fbd3c916ce07dc5e0d4ff1c6907de37481bd087a1d6c7138c8d16760a740858bc1184a0d448e98e2d0b8619c4a708c8d1c4e1cdc8a68bc504a207940fb8ecf20792f0659d816b0a7235ca0b5c29302d52d9e0de8b5786820aac96e49a5808a010c0d548638cae181c694416b8cb60f9c39b824d0cee0a0c14091af0b8e170c35d821b234e01b40b545fb88fe484a18dc6a70a19093e19982ae837b06f432c824f19221a843a0424f849e0c6c681424f849e1b140de831b0bf654eca6e45fba1fa26941c2c6a119210c6e21e81bd049e1b141c285fb037a4584127834d05420e14371843d037a0c6c32c92190d8a218c60f8c8918f6321c6268b6708f2193c1eb824729f9218e127834d070a1b8c38681bd063619644318bc1052619dc4c5869108ce4e12431c2a10dc61d2432c92190d8a322463d9051190e517c2f18863052650945ef4385887a06f418d86592432093c3628385187a334c5b9829f065a2b2408589a322c233424d1c5ff0c9e48ba1c2c6e3087a06f418d86592432093c36282a1069a0e145ab8d1922720cac4d1870d09ea1cbc3628c7316ce11dc26e824722613466127843d037a0c6c32c9219183e1c3427a8c731912321c68c84dd0bfe4afc86f4b578e1a0e1427a824f069a0a84371831b037a1cbc1f390fd14de1a9c19585130a1a056429f83150ffa4754a9288b11be619943a74385849e0d3415086e3087a06f418d86c52a4e356c89c832b070a268e4d18da50ffa4acc4408b569b4b1fa43f982c305c6042c59b820115310e1689c832b2a4e0d341508659243232245b382af0ffa1fccaa083849ab706f412786e32a4e0d3421e831b1ab6307e4d18bc185422f047118bbf183e4acc6bac2010ffa1fcc1714bc18542506c5e091d316ad356e0de95270636196490c843d1912321c62685ff226a215c41985e9070b268c5ef431ba3b60c6c1c28d039c1a148c59e4385887a06f48ed831b19b21ba433886592432093c362870d070a13d46fb847709ba26946ad8d7505421cbc71494d30b720dbc3dd90d510ae0d2c7818c27171317f44c549a58cb2486464783e721fa29bc8b086a7065638a42898b3d178e05643f3c10b26710e168ed952729b90c6e0de824f087a1b1418d83850bf7332423c85fa870b093c21e81bd06361b141c28cc308ee17ee32c9219187a29bc8b0832b19a253645b943858cb2486461e870d0e0a1f9c5f3834f2a4e505c5b9941b19a10c6e0de9161070a0c6c86e81bd23b617ec127834d05421b8c338865924321cbc3628f65134a22243fe8d032566369422e851f1711369686e81bd0cb21a2c2fe8da49a07340c28f82930bc6313286ec47908ee37926d2c24f069a3d9415086e31b4a26927b2c70d09ea16e47b284dd1be1369639786c52872222444a87fd0e2a4acca5d4d038e1a13d43718c7318f62f7ca92854f0cda22ac3a745fb8e1a13d4127834d0dc606f432c86c50af639c486e84dd1bca33cc6ca431b870a19c42e181bd0cb2486439885fb07d6191c1218d030636356e36d8607282e50f4694d4970bed0c6e38684f5049e0d3415086e3037a196439786c529a60c6c3ff87fd130e54946ad8df106de3c0c38990d48637093c1a682a1037a45dc18d832b02b21d1435392569a331c3427a8c73189a321c26e836f21a9340e2f18c5da8b62e5614c91ba8bf70e1433881bd0cb24864127843d0e1a17ec68c8299172a1b6c303941725a250f462e4b958e1a10f468c8293298e0a641a682a10dc61b145ca8d0308ee37c45d4d41b1751340e38684f505421cbc3628d031be2307c5df84dd0492540a681c2a10ce21cbc2dc8da5281e))))) (q (q (q (ReplayFast.packedGroup 6 0x122c5968b90823b1ba41318af50d32196423a83470e620cac1a687490e1a0a8418682db055e1ff48ea94190fd21fcc42c88b105820b940f1811d16aa11ec24586230b821b6c2ee85e121fa17f4303861527561c541be84d9004a009c15d86bf0e16133c29f85610e9e19946c5462385420cac15794190cb2098c3118b131b6a3cdc2b0828b06ae44bc5e88d4e96ab45846df46998cb20d1c195834d155a2d8c63282af08f6475463188b10d323cdc2b0828b06ae44bc5e88c4895eb098c3af834715ea319c1a6875f04c62cae5ce941b16552bd632c8af5165b0d4c79b4af586560a841a686e9296622a41a382630d322bd424591610c452bd619582a1069a098c3978b9b055e506c3fe8dbf24360d4c0fb8dc08d33315c2458c648bf717ec23a8699068e1d7c131832b05422bd46338b9d055e5064595d1611b912bd61a3826306560d34883916115ea188c5958a790396157c2d885b3236648eca058866965719ac131832b069a1ba415082af28321ffc8ea95291162353c74592d51b692bd63978b6318ae091c157866b0ffe516462489f983961fc62af8c868bf70d1c3af826306560a8439786590bf6319c5ce82af28321ff46e4921b06a607dc6e545fb86560a841a686e9296622a43f8834704c61cbc8b094630e821a9c35491070bf60b8c0fd86230cd61d3c29f850f0636056432283150ffa1fa444482c10b72078c4fb89f903c24492311c26306560a845c88d8928320aba2fdc2a10e5e2d8c63494d1055d098e13185118ebe05a221ec6752a890b0e32c898a84c70b0c131832b0d8a1d6c1a686e905421cbc21e8b31150a144423c82af11521ff4444921b0b72188c5a38b410e9e4b442a88461161110f61618263065617ec29186e90eb62cac57a84610ffa1fcc1a682a10e5e369421e8c1b0ac2550470c919f1ab52cae1a691f9055e056c5dd4af58a464754458834d1b4219ac3a7853f039616cc53ec4690ea117ee1618e228a230d34150910129660abc23c8a7c891719ac2a8874e85870d1c195834d0dd2196416184611e6e1f748db83570bfa122c39f866d049245dc3fe91d510b222c43a7853f0b6a13647ae448ba2c219641a6867508c216dc5b3923b29da219a161c659068e098c362832b0dd20a84397851118b20abc3fe87e910b217ec16182c103c6079459586db21fa17742fe86070e2a122c90d8af50a3e2cb2595cb0519e62caa2fdcaab19e62ac2288c32b04c60d1c2888659069a0b6c2fd91f9055e45dc0ad824916aa15940e5898b276e16c22fdd1610cb21b141a686e905421cbc3fe91d50fd222c443c85fb08d2313c2dc888908f2316c335874f0a7e317e0e585b2989f31f46798c5e8bf70a8439785fb111211e429c8c4a8bf716e463e851f189d144632c86c5069a1ba4150872f0a2217ec23b94b31152316415787fd1112188c3a7854f0aa62c0262cca7d19e629da2fdcb1d19e62bfa288c6590bf6458428845fb8d8a0d3437482a10e5e47e4157869b02b62d945d3887908ee4782288c6c5069a1ba4150872f0ffa47543f488b110f217ec62c8cf318e1098e3ad8eaf04c5143e28785110d4e4472757c2a1069a0cac1a38eaf25ae056418a87fd10b21fcc2ac86590e821a9c88386e9039616c42d984d908e23d742fe898b257253227aec6c50dd21c52757c6590e821a9c3549161069a1ba438682a10abe072c18d850f1eca19140ac816100ee01ac0318315285207e43fe81e10fe607ec17145fb88ee22242dc86230bf6317a745c66b0bf7154c3a742638bf6388c131855f0396321c0e590d5287e0c0c180846f08e201f43ecc8f30a72272a131c6e906561b142fd8e8b106a1f641a6828b06ae0a4c2af8c8704c611dc26e8eaf07d6118433a9427088a02ac1c384ad0e9648fc5ad8aa117a22fe2757c2631d1622a41a682a11a963abc3a785531eb9098e1318bae9ebb2e645e88d469d5f2c9458484770aa63aba745c34d05424404a5982af08ee2eba43cc6c5054221e22fdc5fb1c470c341a445fb839617ea5e8c247208e093a2fdd2d50ab21cd41a682a1287e3a2c5e882d1058e0c0c18088f30bf6388c35b9143236d3a2ea1f8293052e0a648a7846108de3d74745807ca29f4b2c68c8e8b9d16246a5e8c559287e4b543628303060214e437489cb171a1adc12786930b6a2f443fe51438d264a2c2da4d4b8cda352a2f4c75b0bd12f462fe84d9297117a62f4816917a2072ca108299052e0a4c16d870d0abe0c2c0ab81490b6a1184a6451319eca055c2d85117a056437631886390d19224e039889297a317a45e890dca1bf157c86f4263848e2c941318d60a08f192c82350df86063d9286ec1690e1a0c0c2af81cb1ec9435634993af0b69414632d91b69ecb16c4a0485b297a317a40b48c4d17a23d940e5891d123640f61818d289ecb4b541818e8b8396091c1458e8b049e0ccc3ff87d5208e27344e58d289d17072c47988f51a51098e32a809b049e0ccc325826297a305a496a8559069a0a8418183011d16072c37486c516b6247448d8b8d0d6e1a4c2da85fd09b2482438a8bd1113619c4a8089871e062f32745c16925aa15641a682a10dd21b140e58e23049e1ff442c8539139a272c35b86930b6a17f48a74e238dd21b1447988f515f22a8435b86930b6a17f426c92090e2a2d1c44d86712a02261c7818b409a97) (ReplayFast.packedGroup 6 0x8047eb514f8cb650cc35d91df225d444632b81f70c0e44426dfc65b1b7d45361eb8872a287193ca7a46b58e5a1ad2897c737235d449e32f946aa23b1cd48a65107818e4c6a87fc0c727f1049e03181268bd3195c2f44e8b8dda3a2a86fc6cf2455435632d94aaa18f18fca4d4f038d9e3c0a823c56f28ed3f7e32792209e17010c94841db83b64e1a711c64f2442079478548358cb61a32172c8351c460b9408e949e9ebb3054617838b1805388e6d28835aa7620d26d2c7e71b4a14bc0b44dc1865e0ccc5b64db58fd2216416091cb0e29369608e82e502d214ac57d47e7823a1f9c5a782e50a7236023f3c835257a29bc1958da522c20b94362811d0abe143c0ac85390fcd21ee43d903503223f126d2c83522c204741508b43157a2a1ca0c82470abe369418c4d75854235d43a5455d8aba36d43a0831b0d4218e49614db58aba18ac31892c30d5e14326d2c1590a1d2a2637f913a906b369441a92cd151136964118a8897131a843aac5690ea92a26172811d151235b429c8b329513147c172811d28822bea44ec135003a02f243cc24717b120d61728786872f1c1433892230d1a1a2c2f98299072e11ca3f6c3cd08e50b961728db505ca20d43f681690eae15c46d2882305c920d63f68dc08fe3092495647eda59a0b963f882e48fcb11a420b841325060f949d892e885cb20d4362811d0dd2388c172816909c22a245a7832f10f2196c3f287ed224622743a58715171230d2544c8350d8a047437482a10e5e14bc5999527290e2a22172ce23023a1c340e582e51c424b542af913085cb20d408e8eaf22c238545de82e5069609cc60e4eaf8abe3c92544d161151229ba711c72f106a1ba429184790d8a04741508b4f21364584544c32b168647dc5434835951236d441a4a89906a353c08e853b157920d66a786c50dd20a843978a891c463abc0b484e1239254ec41a4f2587ce198418d4835a3b631fc63885bb08ee1d5c482853f0af220d4a518c5a9d5f15a43aa86a10d5e43f48d98c829c472a246a786c5023a1ba4150872f193a321484d952721fa45841958c790d4e324c23b910f0b72056434f91d510aa091c5b64a899512370628b81689513370423c8d4f0ad2460c88485230d8a1ba4150872f156e2a242dd82010696503a6e0cd4f023a148c55e4dbf88d21a426a7cd4f0ec205a496687f09b6b1d846c5d2cd02d11fc63b08169023a072c3f8948e8c4f211c426888923aa189c18c4d4f9a9e05a46c592b10a2e1d5c2b88da58a5e2cc26c5cd4f02d204749588d5b8a5e2d3a6a7d2cd256204743868b4f0396148c71092d521bd33ce22e844498fb31f429c8537157531f6554853b18a5312e625851f0a722ac2625cc4b0a462aa2576cc7d0a7614dc5764c7d964a14e46b04c698aba46ca62fc14b299131661968bd8989f37b42918b2498932d3c2918e2097a31a048e7468f8b8619c4304868e97470564a3a4b8f8cba5172325c64b21fd2d5603884728fcf35e45c787e718a92cb605d9126965717f41614af586962f8a43ed1d506311f6e10087db2849200604287a48e970a8479245638ac6431a385c0ed24691a6612483128c4b19aca2c462388a64b822f4c67129610b9e01f803d05cd116e2dc864d07e71cbc336824910e50b9636182a103ca4acc196941e84eb13ec32d846907a20f24a2492e8823b188c3ad875f023a098e0b48dce823b188c3ad834d05ca04741f984690cb646dc55082630cea178c3ee828b0bfa159c22d80ab04ea50d43038b4684c70924336875b0c462cc41a686e905421cbc1318b09115622a41ed87f32a822d1c9688b41150a16e432790f887e71d6c31182e5023a2cc457c851f1631047617286230eb61d7c08e830d0a0217a458c42e585ca0ccc311875b0c4a0fcc2918ba28c4b0b9419986230eb61d7c08e830d0a0217a45d142e585ca188c3ad875f023a0d3437482a1061a2c6436285e908f21404a5988a90396098c18ac4610ace16ca172c69908d2196c8db811d0eb6188c172862523aa22c41a686e907e6148c18a4625869a47e48bb815b0492189234cc2e50c461d421f9c6230eb61d7c08e830d0bd23712172c75f0c46047418685010bd21d6c1a686e905ca4b54234865b1b7246dc606866d049245dc8ea88b11d161d3c6c7853f28610b963ad86230ebe047418685010bd21ba45d18d550e5e091c15782e50caa2f4404d87ff1b1e0a2c3ea83eb0ab619d423090ff284e11140f190ed2756430472f8fe11fbe1d2c1f98872862b3714606848b1146363c29f83148c4b313460d462394de04763af811c8bf7475445888010eea11ec2a7874f0c4a141a139c46920a1098e584848b1661047608e826306560d34374875b1b9e2e8c15791d5116209cc6e2848b1b1e11d62b3831588c2317a139c32b04c61d6c08e8ba3055e1ffc8e88b190dd20b946c786750ab611841f58445070e09cc361870f1baa21f49688dda84e704743ad82630dd20cac5d18b1905ca363c23086750ab6132c15787fd10b21ffc8b78247069a02ac23081cb017616d460684d90cda09cca16871485cb0abc8ea88b10ffe0d343358e8b1b724b546aa952917a216e42dd828b1baa07dc6ed42bb8cb23cda08ec11d0d824b4a08ec2630ebe0d1c2fd811d18ce0d34595411d84c60cac1a686e90542196408e8b9b14f2056c18a91d51162)) (q (ReplayFast.packedGroup 6 0x40f236cc3412456072c0b585cd04ee1b742a8853f039650fc3ad835b0606072c694831513c917360b5853f0db244c2288c2770ebe09dc3ad851104ee1b7435482f3197a047468985cd231a37122e6c6dd04ee32f408e8d13068230341a8866d140628040b5853f0fce1aa435085510a9e363c6dc8dd5233a4c1c0af8163048618eca5380291bb60e643ed80ab27e1144636e8b891a66373a1f9cd0b023a32ea0b5c2770eb605aa1bbc265019609820b5c5110dba280c50083f304ee1d7c6e7816b1a2604741798cbc82d7196c3548dd5233a094c1288d0302be4fcc31d802906ee05aa288c3f304ee1b7436f85cd1a7236848ab851096cf196c5b350d79a0a047465a4d398d4e0fcc8fb92208b9b1b7c13b85cd0a21249e08e8ce28b9b0fcc36e86a723ee072c2348a2d145e173469c8dec8b9b1a9c1f991f70dba09cc60d84690cd6196c13b86e30e561f9c36084dd08ee4f7470c867123c236fc2fe8bbb0532173444d87148b9b193c2dc86c10d4a1a8c4c389270b9a0f4c1b686472376105269ccd191a051b7e1f986df04ee1b74291851702d2455c58446df8a020fcc13b86dd0dbe111c28b816908d216cc2b28c4e9a07072c88e46df8fce09dc26e84790cd64f741f986df0dba1a9435185230a2e05a45a386710cb632966df86090fc92166295852f15f10fce13b875b05e648fc9158d3304ee1b7435483f317d604745f8918d24250fce179923f245609dc37187e70b721b74353866d10b204741a78cab0e9e193428f88ad199a0fcc2af83d30a19216691f8d0304ee137433682f30dc61f9c36e86c10d521a8465283510e9e22b4455928b106e21648b483870e2a17f469c93e515c534e636e86a9246932966528cab231a147c6664d0385e648fc91581cb04ee1f9c36e92831a720d44652898f1322340c6634d398dba1f9c13b923f05e64a0c3548d391ac2346c28f918d1bd934e636e87e704ee48fc17986e30cda1d3c456928b2456435c69c528ba3a2261ca129135195534e60e58d3914b6297468150d7a456159491f81cb0dba1a84338947f21ae272c6818cfaa1af19c413b86e30cda1d3c45689870fce1b7c350836f1e0617f486b85f2a50719b437185b9023a0d3c6558cc70e9e1934456898707e644d478183d519c617f49118cb4a47f0bcc13b86dd0d5248fa681c3411a0548fe3ad8cbd023a344c91ad18d0ea148ae91082770dba2e243af8dce996f047465b52218a2209da90fc4e102d1484e5fc851f183547ee3278926a3c319c4974516fa5aa2b6a5c4c75b04ed0b4660a927b198d09de13b82d10eba2e2271ec52d1bc12e2636c83851bc22e2413b42d18db238f4168843f04ed455e36f856728690b4635391f705a21b646e182770a762cba168c2770db20b425f4cbe9069a2fba71ec2770db2374e6e98b170a7a354a21fcdcd0a762ce2214c645087e0a22168c5210a522c5a13bc6dd0db209dc1c28e4684ef1b6436e82d1186209dc1a8921e84ef1b6436e8ddf04ee38f470e42778db21b746ef92130dbe09dc2b7943484ef0f9c36c86dd22ae34f41688c310cda47843958ddf0fce16e43508dab25ee46947188dff12962f5426d86ed08ee3a2c32788ad115621cc8b78837095a0e1c1c584291c8609dc33891faa437188434949ad935a4292904c6a70d42159426b51578dba1b6490f86dd0db2377c35391571b56482423c936f1c39482615086ef0dba1b641688c310e561f9c2dc86c10d4e22243fe886102b2495c70e815b1695455e15086ef0e561b7436c8ddf0fce16e436092091bfe11dc8ab8e8aa4131bbc36e86d905a230c43368ddf0fce1b04904874f0916152c70e8e3125aa484e6be85391695482615086ef0b7222b445491012872218470e815921320f4c1f3845b1af90b4636e86d91bbe1a9c16892091b5619ac9098e1d23ee38c42a5921b24421d3c377921ea4431b6436e9201244234f290dc8a92202486a910c34d243f0bcc672521b8dba1b649008d3d17aa0bcc672824f1695484e28b82731c614826a8f82d0a3f3118482342d18db21b746be8ddf05a231342958e30a3c31b7436c8bd5048e091469e92011861267e39582a1133e45da8c6c34125b94476168835a9c7b148c5a54dd38a6e14ec57b4b898a762d323f3c7e70dbe2e2436c8b3f0a76374a5c4cb890dbe1f9c1c2875b1bad362e33b911c9a6b48a498990ea97132e243f386df1a6a14ec5a14b899712362a6eac341064534ee33992c29a6f196c8974d358eb61f9a699c2d11899340e681835a97131d843f34a51897613d23f3c6df0dba1a843f38c911c811f9e36f86d90dba38f46ea85110dba1b7c36c8e3d1baa2e245288d330fce0bcc66f4a518dba1b7c5a08a51149e37548c685231c2534ae67082e51a6934861e183a28bb7195c309939f12e2176c8ec868a9a1f0f3c9d14cf787d62cb2571cae31a4247846874ae39a7634ac69b8eaf19ee2b8c29c8d0e9a77343c2978ae29a6f34e48fc8d2b1a7634e48fc8d2b0ec23a0469b51f99a1e47e42908d20a3f3343c2af81cb190e14dc67b51f78abe46ca8f0c52315c534ee3ae8d3a920b0a7436989048907120c0b651df803e008c0b651538cf61a8435185f522a609e611881dd04f2085a8e6c0810159435e98790d6a39719648d7c6d50e81467e39084b50d7d044e0a68112a3070ce47114fd78bfe) (ReplayFast.packedGroup 6 0x24fa948d3351db54a2e9418bd9065a3bfa941ce4103ca2f6276cc32b030a3b649b48eb285830a7c19882c0a47f3a8c24b8f2ca46b08d474a4d298b86171469452218b82171c9555215853e1b4412381e512ca3eec160521381fa4d7a33cc67906494826a4588f6a3d748d448f511b94ce29ac3b08a449adf0bdc17d862d0c7e18d48d483530d1a1a4464bc3cf1c65324e5a68c9b021637824b1cc9b192617fc64b42b1969a2d0c2ff8b48842718cc31d868c820f1c2415889630eee0e7417c8213020d1fbe064813f030606da109c1cb0aca08cc35b85b2820f0bcc1cd82fb073a1c2415887771d9e084ca1982b7234e041c31d8d6e84270ac48e4839b05f6258c11992df02be084ca7983430fdd444e27f9413218f0f3434947efa18e1fbc13b8678a18f1fbc401c75f02d21d6c6e747ef84ee200a33cc1691ba10e6e12981632311084e1ce90c712c6084c38482b10eee28d488981330736482401487ef0cf248a417d8d6f09fe18e44924679873a1c24158877712c604cc0ab867902c6057c3f74b0f879a1adc27f4919879a47aa33cc14f02ae0e744b182330e120ac43bb8133234e19e408382530fdd09de13b905d161e243e2978dc490ef05a419247ef8e12084c1cd92148cf350cc15b8218873b0bec3f78679073a43d443b852911ed21de3ad875d147a09cc29289c88fdf19e41ce93d321ea00d401982fb06860d4c1aa8a6b11e6298c43b875f13ca29042a8856510f519e61ce93d321ea0ac496f8a310cf20d0c51646798eb60bec514439d8022258c11982190cf201a4099839d0fde24645358761121e291248cc06902661d6c3af890f14811fbe1ce82fb0022258c11982190cf2484c03482b125be04cc5318a2914ce1d743f7890f83960c5448c439d921e0bcc17d801112c608cc10c867900d200d401b81330e120d0c88d913924420e7448c9235247223b44b389ff2216293291cc75f245548d60358069006a00dc03788f712da47c48858a04a45705a44f949198aca072ca64490f85f600444b18233043219e403481330e12247c48c875f0eb6243c48d85650396446ca64839d2441446e158911aa4431a9c035806f09a6482427f5213856204cca19832306aa01a40068e09017a06aa8fdc61d0c3e01f28d9c47f236547de033806309ed471633a804900860f8c8e2444587860f342224b2da35a463459651bf88d64494a15483b8c1a5212388c47b10d220ec2ca84ac8e1f1c3c38895308e1f199c1c588970e1e54c28dcc3c3262a12fc012839ea25b08cc10b511d86862232718d12d015d17360b394530d621af42e64e2583060204a3e4e098aea06b26eac049278d37361558dd49ae322ac3f4829f065a485a2fdc6ed0bf534b612692da9917026c7f24bc383063f7259cc75d06490b8e1a582a105c510fe23d9454864b10fc7188d7121fa44747048d71087e38c459c83251a5a1a9c360816b0db6443c6458e251b9a0564197810b26722f0a6b8cb391ae214e46e6518d87820e8a89fc6f1227d45f6891874aa2d71cd4a4a8514a2d31bac3a75157842650526bac6f31ae9439e95991031d1538ce2e185c10c4138ae4c38fde99ab0cd415747838b721cbc1238782984708cc8dc43259006439c9028324947f1aa41914325947e322c40190e7064a308c27c8cd51c56080494a821f1c662f0c8ab90b6a14b0904185423b847607ca51fca3f1c4a200c87392951c662f0c19191970d620aac31d930919160794852915786722ce251fc80321ce13e41928a3f147a0c8c15592950646465c35486b1057218cc31d8253260a45ac1b08028a1cf0d0c87342b7856e09448d351278d521d12401c7ef1005447688e8b388fdf2ce42948e31224e38cc5e183432562322c6e6907d0fdd44fe333917ca1cf10fc71850c987da0daa719cb391c6643247184e33868645e471990e718460d4466a82b125ba2ce4704911d8a4637326b7c1330e12511c17c8d6ea1cf0d0c9838a3f147a0934873913f064a1aa415c816302ce2ce40148e09223a449e2938d70a23b2ce46458bc3224e373488e94691c49447608c907d2471222e339888aa19314ec6e6480382ce382234ec73528e11a5e34e8697069e200c76e503d835a02440d84da39b32368a6d2d04d093243226adc66727b933ce1f18cf29a73331c1728d1a8dbb19cc8df45cda88a1d6213bc535161d05ae1c285cd02d61b746f182771a72355c3b08dd116361a9c29491f71b8d34e60b586dd0b9a1f9e3f38de29a6719c48b54d29878a0e82682c6690bcd340e2dc91fa996b1cbca994b8983b20952493c65b08d20f9c20845cd84ee17340b4876104ee17340b4816b0dba356a2e6c16b0dba1a9c4938b891c4247dc2e68d8097131b74493816b0a462d3a493c9270d4e47dc0b5948e924f05aca4f45cd82d61b7429b85cc8fcf14f458d47db9a82369467445cd8a722d3a288c6310c721a2a0b5c2770a221734353816b0a7e46cc3ad86a9231a1b743ed8cfb0a722b9a3edc16b0b9a1a9c29f91b30a2209dc36e811d05e62b4429c8caa8dbf249c57146d99a4a047466645cd84ee1d6c13b851102d61b642a281690aa2173408e86dd05e611d465a46d984ee173408e86dd0bef0bcc66645cd82d609dc36e85cd2456072c2fb85510eb60c5468245cd868205ac29f82770dba48ac0e5943f0b9a1b643ad835b145a))) (q (q (ReplayFast.packedGroup 6 0x494c7824203840606a47464e418446089478292211e59316616d87a318b138a624e85c30b8a12942558f6f1a423daa695c23d0b86171c10d8c8f85d60b6c62cd35b1d85311e01f82270ef130b601f803d1e360bac76149e986b23baa0e0c1b5264607024b7c0f52525258e1d48bc707624a547b54949811242e2490c3691ed523fe7b888b38eb21d3400d421f8b86171c133826f043e3c6a44fc0c3019e3a0a3edc2fb15e90bf62e085c300de0bf431047778b86171c118821a8ec71d8c02386350c7e47cc3b1c6bb113d0e0e01a85c70b8a024407b802885fb18b42134271a2c6350462c8c9c83fb3e0c0309058803709c40fe82fd1eb2006c1c183591dee3b6435d863f06421a9431687430dcb1b9454344598fb6378a17ec1fd0c6a18b43468459047a006c0ab82fd06161aec138863f06420a2c352862d0e8607f431a85c10d160a6421383cd23ca47c4536892125c225ba22cc23d04e2006c0ab81fd0c6a1aec2e0862d0b861a9418294db0d160a641e691e51c8247c21c1c62d03fa18d4346427183fa3c3a00dc6a50d5a07f439282fd0c6a18fc35d85c10c5a170c2e385c51e1e1a2c346898b0e8a0a2c14b80e7064207cc00d827125d211bc1c1894905b211647b987631f0d116617e85c10b861ddc459896313d2116495692b88037171c2e081fd0c5a18d4346829703e61aec787863f06420d6435287450d161ab439282fd11fe30b43bb88b3191e097c62389e925060c0c00d88ff185a172c94885a31edd323e95b8f4e988f395c2d18e6c985b4cbc7c3494985fa2bd48ae804912912f8e7768edf0bca3bda5e3c3b7077a3dba57ac5c30b8e4c2a52aca5516362d3c2968b3c94ab2954530cdd10a7638d252ac535143b14bc6f149e99a5638fa4cac3a11ed522d67338e6d092e3942459c5c10b8624fc6eb489f894250ca3b1cf590d761a9416c923d1d66125c637459fa5223bda250c15f02c6461a22ccf4f1e7e125c7534449a47e3cca11dcaf5188d07f622c857d04761c8c38685c305fa171c120821b0bfa18b4352859f0d1207f418482991f0a323a0fec2fd0d5a18d431e86b90b82170c0228043009222d44ca8a5514c2112426989e9143a0e2c7258f751e3a3a3c7bb8ec5077207f406384a12806227c45986c90ec5167e11d861d08b21c8c2e182fd0b8e090410d86350c5a1a4479b8d290b3e2f1c4a4c2fd0b8601144ca8a6112924ca41008a1d1e423adc2538f1c978f08ec182859f0c3a116431a862d0d2211c42e182fd0b8e090410d915d226e264c52f8947140a08049048ea08b3f18d42e182fd0b8e090410d863f0501116622c85c305fa171c120821b0c6a18fc149828088b308ec39185c305fa171c120821b0c5a1a941828309264a2f1c2cf83cf0d122f8c22c8e871ece3ca42d1826b1dce38a474444598b8230b44a3894908b201f407288fe9d0f1a2418487230c5a1a9413782691d0e3a0c714c35501ca010c647c74325412f8e2e085c304760c14992872305fa171c120821b0c7e1aec31686a517c63be41aa874306424a0c78a4bc785fa17042e18e2f1c52309c66c8c8f04023be40f28bc69d0f3b842d18f329257090449592be97c73c842d18ede8b3f08ec18293250e4618fc35d85c10c5a1a9446083550e860c845f192831e0e167c7844be39e9e167c7a548ff9e12168c76d445997c607945ae423b8b8617041208c9705fa188403c8f8506164af41e883c507524b2c2e3821b0c6a18fc35d862d0d2208ec1ac88c1064211643728bd9150e0cdc5c246e58dca350419f8ae888b34d447728f4f1e963bfc78a8f450286034401f822300ba23fc417842308b23a1c87692dc8dcb0cd41998b4e84e30c945e38e2f1a62309c66c86e50542091c3348201069609c217ec6a505fa1d14787824105f6325c7c252518fae09924dbcfdf295a4aca4b7c96f242a26da91ac0df2726028a8f6c3d11ea946a61208c969eab08fc71947778b82170c3bb8bce87ff18b431a868a864f399c1ff8f6c85fb0bf412086ad0c6a18fc35d85c10c5a170c17d82f30c42325c965933b078a0f449a88f8523520c9c8b18eff1e963d3c7a28041236e1a4491a83591e2a0bc4772822324a2108c2108e8703523d527c2c6350c5a0d4c348432785e6327499d863f0b8246a494542fd85fa0c9c7c282f31e1e4b7c7ac4f8585fa18fc1798f0f1eb246a48b14327864e3c3e31a862d23d90c9e17e863f0d7617047ac82f326763c3c7c2933d064e4a0e8b192831939458e8b192e186760cd46234f8585fa4cec7878f590c7e39cc12f8bd916da46a47c252dfa67648f464e52cb8b82170c12092caa5bb398479f83fd1e954b2e1e58620a58f08d410c52c387a238ca945d28b1a814afe31a862d0d214ae61968d40a52b170c2e284bf074538ee29685311aad35be31a862d0d190bf62fe86350c5a0bf4346477797ae17fc5e942fd85fa17f435686350d76170431685c3051608f417d82f305f20d4c14983590532258c3458d6f1d2a1ddc9568a531c764a548f88bcf0d6e0f3419d8e29248e4ade2d18ee4a55b4adc2ff8ae3255a2f4a95bcbd71a7e4ab619d9214a52b170452a8a5301ce08f435686bb0d66170c35283c123e2479c99583689c8329842ff8a68927f37742ff8de085fb17f431a85c10c5a170c7208a6d14d639142ff8e470d161a3417e896101ce) (ReplayFast.packedGroup 6 0x313e6e585ff1b9130b67c38ecd1ef52f1e562811d15b52bd6627853b0a422c72577c24122b927a63af8b1e935323c408e88c4932b0d3400d428d8c6a18b414683590d1920be20e854b1ce11e96734842b1cdd1e563e687948f17140c25587a48e4f0bac57a4383870605e40bb8e60870739440be8ea6846314741184327864e366c2948da6864f14d428e8da08407080c6a385291a89080e293853d1b4107f61a7801a81f726a473840af9d96027604e84a3094a3b1204ecf7709563b22044c089013a0f1c990409d81124c841e583fe8113080c0448ed5013a4da4756408981123a3410181fd0afa02bc2d485a726063bac7b68f6b02ea0c9c9e240af81123a3410181fd0afa170c2e28f71015e3bac0ba80fb079a0e0c20e842b13290e0e0619249064f1e344f440fb815e16cc0fe40af840607f42d680fa8113080c0fe857d013a3ab402183831daa2f1c0448ec3015e3dc42d48eeb02761e2c73383270e4d1e2e5e3862d0c7a104491940af8f1618b431e8bc70822010c04e8ead07063b540bf80ae8f17010c04e8ead07063b54281862d0c7a2f1c20886b90a2648cc1938aee81132f1c7b68043013a3ab41c18ed5040607f42be803501ea06a48c38f7100fe0224733832702fe033404f878b105e4e447b583c325292f1e10181fd0d5a18d42d387591ee2006c3a68f5e93d31ec40dd4203813a3ab44f48bc7003a03dc76a820302ea05fc7758e6701ca028a101cf6f0d72027475693551d8627a4101863d178e03dc2898ed5003a07f43568c2d1dd616ac7b884d12705080e24e84a7040530b60fe857d1cf202fc0648e6708d202925e3c09d254a3ab24f4c0fb0b6e07f207dc62d0c7a104404e8ead0d4a03ec3a0875092c71ab435c80450092134a490c043241d23fe1e684f683fb23fc775859d013a3ab41b486b90c7a144c0fe80350b8e171446f912491ff027447f8eac83fb0da431e86b90a2607f49ef8eea83fb0274756818b03fa399a47fc3690c7a03ea3fdc75f02d22c423f0c0f5230d1f7e3af875b16751f6e77a87fa8f2717042e1934a86d30da431686a50e8241721b4c2fd06d246c2359c5330a6a35aa1b4c27705fb18b498e42319bca2c7429a8dec843f16140c5813b03710826021838284073dac0f3c5c30b8a46320e0c4e3243e1392091c23104fa3a52057d2331ccd02760918f01015e080c79681e71dd6061c067809d0c5a1a941048741038108261018d6e838318d431f85c30482325c1e782fd05f644dc3ed828311d2231478d82011179027607080db1cce3a340e080810139079e0f386ad0c6a3d7c0cd88fe8407080c0c389e88407079c10193f31ccd080e10482030246488478283591dd604fc933825f0d65082606489e884070af499d8f05057e1aca0f3c2031dd6048c7808ed503ce399c0bb820906b23cb2104c0cb03824d5a101ced503ce399c0918f01027e4d643f081c106d23cfa0f3ced501de080c05781230f36079c7759345027e043415e933b1e0a087c104822904563cb43448f72843f02bc2e185c50752015410f828d1ee6258c1d887df1ed61e9c1d08793083a10ec9248e8c843f03840198f6f178e087c1d78f7302923dac1209148840700fc6168af51e35079e1ac8f2d03ce080c3f0c0ef02461e6c0bc810d057a0afc99d8f0483cf054c05780e10066048c3df814102723dbc76183cd22a2051c78d82391e0a0d5479f825903cd082676a80ef02461e6c7759345027e043415e933b1e0a0afc79f820906d30d4c7964209805a3bac09f80cf268a470a057c0af257d080e1aa8f3e838317042e3825b1c9502be4f482091d1a1f8473380810246070478d8369007e080c7b68f01005a04fc91081831e0a4f34111877d0f6a1e44057845303711f861a985c70b824aac78281230f363cfc15f90b901163b540778179021a04fc4f442099292070478d81230f7e48847828e6704121ace1a98f3e8413097c0f341c184063db41198e950382034c0638f2d04fa3a32101c3a9040507060e08af505d63b0c09c82331d2a099c616802d0efa1dfc3f087a71a56082479641c184663a5413385c10b8e07043d387930d663cb413e8e8d0162107421192ab1ed63c14694822b1ee51ace11985c10b8e08a40f98f0482471e8c09181c1991e2bd2091c7a3005a3c6c01f81c11d8604e472087df0ef2048c1b4c3691ed9048e0e08ec301da048c3d183cd07823dbc9b68f6a86d3034c06889e91e59048e78d81c11d861e8c35686bb0d66170c35281231ede4ca41b48f6b124249e2091cf1b03823b0c3d18157024612747148f710b4e13da091c0ed0272048c490c2e11ebd1f7e76185c30b8a0ea4101821f051a3dcc1d88f6b0746127443f428d84821c8c64b421f87521ab435d86b30b861a947b783af26522482101c5c10b86080c7b641c183823d7a101c3b9269e3dbc39193848383080c0e0821f1d1a0a3400d874d03523dc2146c6ad0c6a1d4a104c0d30519070678d81c11e5a089431a87df0d5a1d4c00d874d1ee206a474680c505190706356863503821d4c00d41c19e361f1c3d9863f0d76170c2e2874d1ee20d641a98eeb1e7e0c8409f81851c82070434484c704123dca0e0cf6d01a20702104cf6b0bca08241a68ae284073c6c356863518b23d7c10188fe9d0f03440dc42039ebe0b6c3e385c10b8e390410181d11c97)) (q (ReplayFast.packedGroup 6 0x79439586590b722b640f386910d1a3cdc6df84710bfa4b0456b8ad529a602a4781866b07aa0dbc42b8fcf2142095c43a41e78db62b84539864f02d62a9c0f286590e8e0cac56c86a50d460a2c30482930fca1cfc56a82451d82437a0e8cad90daa2b9409181690cb21b6c35286a30d4234ec3398add0a3e329456a41238daa048c572412d95be048e350875f19222ba2025c62d0d4a012a029c50d0ea1012e3a08446801709dc82e91b080130bf42238009017e4164004804b001606aa025c009017e4ee2005c0330b8e171449040098096032c096828d057e07440f380091e5e3aec0658f33094e02241ae80c11d06002c77086ad0c6a1ae435d86a500a6082476880f10342325c0fe8f3480a7032c0608e8300163b84044836d1d461124586817703323b42004c00b00120b6c3bb83591d6a3b7c1708ee68013012c060800b0012048c1ac8e7a80130afc344828d03a2079c005805100aa014c044838306b23bc476f8be31dda0d742538391277a2074004936a8707002c1ac8eb483a31ab435c81d109a50afe02580cb019a002c15f8eee851b012c066828d00163bbc06582bf86b23cc2146c28d079a012c06580c1001602fc044836d0b82170c73d8ee1008639c4344812317c6479c01b859f149104b602580cb01820334005808906da18f431685c3025a0afc1c185ad03ce169c75a8e7b1dc23bb47798689024612ac2008be3083235721c1c0cd00161ab431a8eef0b523dfc3ac801b0e9a3d8a15fc2bf0d5a1ae42d685a71cf639c426b42bf89ce13a431a862d1e623d54345412d8d5a18d435c862d025a134c26885611cce34a4345412d8096032c060800b011204b415f84690e1617941c18eb48e1702242e18ef11d263ccc2d58689024602bc92384011ab917962be80cb0182002c0288055011217042e185e51cf63b84776868902460d742538be3072235746fc881506de20f427145e581120e0e2d580af07050afe096804b01960304066800b1dde3b1c7ba8e911e623df409184a7057d0e0e20084911a910afe78f863d0d7218fc35d819926a63d8c8d38ed70a260b8464f8ac502b63302096c04b019a002c0f381cb1ddd012e0258e690016395c0969303034239340638e6b03ce07461e09328825b39bc356863511663992025ce530d5a1ae41c3804b1ca203b4096853f09ae0744255853f01120d741c3800b1cae1ab431a86b90d761a9464b87a51c9a06640fec75922d620bc00d41d1895614fc72880ed01120d741c3800b1cae0db464b84210f4a39ac72685ad033222d43cc8e54825b002c72b8e6f025a0684726412d9cde012c729812d0016395c0628e5d1ca201440cd83571caa39841c1870b057a0afc92a8e58825b031c7358e6f0016395c2d5849d094e39b40aa88fe8097394c0058e57029a012c24e84ab094e39bc73685a9025a393406388ff1cd5012e044835d1ca6012c73580c71c9a082472a80f103a239bc2108c9683a3031c726812d8016068472b404b8016395c0258e4d018a0d6472e404b8016395c044835d070e394c35686b90d761a941048e5501e2325c20e81a11cde135c8b5808906da18f43168419271a140c73684911b61002e02a80890192030c44f8727269a393434481231ce6396c7388e6906ba17940058e53025a3954078804b03a20e4448b933283a339c4734849d0956129c7378e6d0b4e0f34951404b8e4e03240058e5300aa4d340618e4d113e048c72d86891ce639c473485e5009602241ae8043017e394405b84a71cda0f348f3412d811239c4734835d0412069c7288e6f095602de9dd887e80170324393889f269a1a2473980c31c9a048c72d8e711cd2179402580432426002a025c0890b82170c01b8a490b963962005c00b006a1f8439380c9113e030c72681231cb64d343448e731ce239a42f28089244239642e586ad0c6a18fc35d85c10b8639948d38ae3035202dc3ac81fd1851002e06487271caa227c0618e4d0246396c9a686891ce639c473485e50086022435686350c7e1aec2e085c3244239642e5800b1492461c73291a715c606a40968759132a336a005c7270192227c0618e4d0246396c72c81d101124d343448e731ca203bc0b78e711cd217941ae804b00aa00c403f800b0ed6207c3d781a926e20e440ae854d1cdd1c9e393889f12923162393c5c7113e170495580c301121a247258e991cfa172c7448e8d1c6e011c3bb82db0e4e3a4c74781b5011239dc4078e751f0606aa71bc0c31c963a347498e891d1e022444f86891d32171c2e092ab1cfa172c35685c30d4a39fc2f28e950e4a38da74ac6890e263a62746c0c31c963a247478089113e1a2474c85c70b824aac73e85cb006602fc2e183cd1d1a39fc2f28a4b23cd3a3602391e6992f014402a8c969d13227c05f804903ce0f0473384371d12030c44f8e4b01121a2474c85c70b824aac73e85cb0782399c21b8e97252a3a4c2c58e9301123a3424b93551ce93a362e084611b913a2601986ad0d72479c2684e718876399e2e185c52509325e64b8120871b0d741c64e4b9292227a64bc7a710320e3244fcc9721da227a720c171274d323e6478727266138a6120918e843318d431f85c30b8e08cc10c915101ce466a6cdc1871d6135be01d8f5a8fc301143f04d2b8da248ba64bc0cf01923972647c041007e3c7262cc0d126b9) (q (ReplayFast.packedGroup 6 0xb5445f468187062384036806f0cb20b0c45b87410c4207943548d350fc10b561a382d48487090c3e8891a8487298c1ce880300da01ac034806f0d02090c5318a01006a00cc01c880f09ba285c2b28fa3092e3fba407c06d00d601a40378681048628040198039101e3fb47f7851f09f61564516480f80da01ac034806f0d02090c50080350066147c24c8a2d1f423e8c2ac84fa8d032804531806b00da1a04900830a8fc300d401b8039215a40fa3e8c09b11e51e963d2875b0ebe29023d2c3250eba298a3ccc6570bc11dde2dc91ee84bb097485146a3a0663f0c0bb9068873b0e7489e86a28eb317f44db46a3873a1a8c393ca0511ee14e49ec89ce8e1f0ce40ad93388d4723dc502839d084e196c224c539139d0e761ce8449057e0bcc2248a0514ce0e7415f86a3136a25b414f834912da0cac362838314a6482448f864f134648bca408a5e8d4711241ce82bf05aa26d4351806d123e281401a803311ee48248f58f9b0706026c88d8273139d1c2e7cd902f02e2407a351c32b05aa25b4196891e88930e74035801300de487422489ff133625e439782a117a213fc4f990f5221215c44f591db0a7e15e44f784df13fa0e8c4e8847b07161c3c86c444988921a8c5e883248d4711245e8816888934874035806f0afa13fc38587270d461d64172897708922a244c444498a8e11dc27084488eb311dc270921d1332151c8ed89ab0893356c3b084488d471a8c87a899c8d47487417286a28e4f15e4884470ba43a26340358069001e004c036806f221244ec8ed87012282295c1d18135142a136c2bc89e3071642f482f82e121b11ad61c591728d4743d44bd4681931e0b944d8444988920b942f2c9a7070626c2224c9850706263a1cec39d245a0e7490e824d0d0201ac034806d00de476c87b9141238d0e765028449049a4b6c1ce4449a40210a6036806b06150e76535853b11ed0afe4c98a0514ce0b944da42438a7e3ff415f807d048628141ce8243057e01f4214844913de153c4f544d5a62e46da240c5b910ea1f444b244498176004c29f904719ee0e8c93d8215089110a62f2839d84860afc03e839d24ee0afc03e80130d6a0e7412182bf00fa27442a989ea873b090c15f807d0a7e3ff45024243857e01f4009853f1ffa4e4c9ca82430d4610a41ce84ff09aa0e848b8848113ce29142a18a308903120450f854b13ad0e7629f8133073a072c0d6870b02d91c761d084d68e17004c35ad17107423d44322829325311a8e12185e58a7e02ec88f82bf00fa0e749c993950bca3d440b645e587d605b226ac72324f512062a2855113b510a6384813309a2120435e922884870afc03e8033007214fc7fe82430852179486a84d50d46279c5188547124e2912351c033007243542a4855313ae249c4ed45e5939e15242a78553138226fc8fc89b8885314fc7fe84291379156e7ef832d1d7910a650d80330072435426a89d51412152c4938a0c84870afc03e80130a7e4e4c9ca82430852156c1f5949d1659156e1c180390a7e3ff42ad8a1b142e19043ad8a148ab7004c1cf942307e214fc7fe855b13ce297c1c5838314d6004c01c891f0cae19045b9945d09f6299c4b686a909ba0ceca6783492195156e1c180390aa62794320875b13c510a629f8ffd085213545188a090aa6275a26ac4d50a9e15344f344d58d46286a214c53f1ffa135450d8a090a8a10a450644d58a7e3ff426a8a310a8210a452244d58a7e15242a78a1f0853527405d801307461352121c2bf00fa004c29f8ffd08520e8c2ad82430bca02ec35a85490a9e135450f46b58a7e28242a284d514191796121853f1ffa0afc03e84290ab6179450486a38aa22752121c53f1ffa0afc03e84290ab61cac00983a319ee17944ea8a1114260f54326890b048651bc42b913505f62852121c243048e52244ce45e58a7e3ff415f807d0852156c2a989df06de278400983a30072179425182fb09f6278c31085ff21c117961b780390e9a434a2adc013074600cc01c853f1436297c529836f0ab628c467b89e707163fac48f809b11ed156e29f854d0a82279c52280bb09a910a6009853f24f619f48758215284610a405d91ad08931a2413f42a98e1205ac154869c870b1d6c4ff43838db62e3a16ac16b0552536a144c0470086191431c8288857f011c02180450a7e09fc1ac81b0851b057c15c943284ef00ac01d933e84af48ec0b582d4841301dc03d811b022a05ac9e541fd90ee2c42096c11d15a1048e0918adf070a2ba40968ae50daa1d74573412d825a048e35081230eaa2ba2091c12315ca1b545738ad903fa148456e41fd94e6048c572820903fa2b5c0b58aa70daa2b9c56c86d715c209dc56d81e506760d2412b828d0c1a18749608ae3074a0e2c853428d8d260a5c0fc855f215107f636a8ae715b2232446384610a422b742ad81fc84ef13a446488c704ae159497a420982462b9436a8ae715b22324463853f04122b6c27492f504af11a460f42098a7e048c57288c9118e154c56b846103fb072c2da885b12021c7434a412382461d6c57341e78396195c2308d191e6d07463048dbe82471b6c57085b90daa2b940b58aa715b2048c0b481d115d21cac539864f03ce19d433b867115ae1cfc57182450bfe450c42b88330cde1ad44478ad522de2b720f3c6db15c229cc327816b154e) (ReplayFast.packedGroup 6 0xfd48f88a4d11c215747b48563138627dc508848909f6137420f809b1165107e1c189f7001a01b4035806900de47c401a8033007222d47d0810b12be05ac1a292b5101d0fd6121806b00d201b403783f51176090c31443f5801a0fd4533855d14523da44e4851f13fd0fd61fa800d1ed2281446989bb22f252d44cd890912f209241a5881e87eb00341fa88f71ed211221fad2bd083e0dbc28f855d07ea236220fc55d1ed2232c29189be87eb0fd40358035007201bc2ae856312b213ec504810b09ba415a1fac00d140a15744f7439d8cb21a4216ac64f0901003600682d51402003416a87d9001a196c2138f690f490e161a782491131003600687e1001a22dc29c8908801b0e0c1fa85e5001a270c4fb86810a46288a006c73f07ea1794122866d0e5600cc01c85b90c9e00344dd92bd0d0243544aa89ef13a20ce41ed8551290643e43c08481115a2084429828b1fbe17f441a86930ce211444fe842f04da2212006c73f07ea17943678731048600d4019800d002200dc01c8659257a0e1433a90d5073a254424781e506863a7c4cb82550e1e191c1f589be870b4af43678035006e0e144a989b902161a04a8889d706861c3c4cc4385a57a1b3c336872b0cde48e41c287eb0a46107c340839d12a2123c0f283390686189220fd2bd0d9e256451481e50672042c97182c506860a7c4d04385801a01a412180bd257a193c2dc8245006a004401b806d130e1f544399483070a1a044ac8a2903ca0ce40858ff512ca09ac17d821720710e160068069048602f401a803700de0e744a88473121a0794820841f070919be95e86590c9e16e4122866d0e5601ac01a803700de19bc4c3887329060f4c8d78f6913920e744a8890d137e0794389902b09f6410a337c7eb257a1b3c7b48a6f073a2544195834303ca1896162829f132d179646588d30d02236428b8f6911b90fd639f82450cda0e0c398872b048601ac0348033001a004401b803900da01bc32a85e511c2234c32c92bd0b720dbc45f808921f6079442b8fcf10ea19bc1e983f5119e42ac33a84610c8e48e412a92e511d9179632a873f048a19b41c187310e56090c01a8033001a004404d85e5061a0d3c12a881f13ee196495e895f2566042c3ff8e511c9e189443989df07a6468240fc64b257a207a325c33303ca192c959481f813600cc01c895506de3f9a2f2c09b05aa4af42f2881f0a72255240fc033006e079429c8fcb0686266a2f2c383006a00cc4fb85e512be042c1a183391f351cfe121806b00d201b403792bd124623ec39f89370ebe25049718343117624a44988383048624ec368810b0a721c3c496868112691cfe121873f0c5324c429c8f691259172e36a8742870b00d401b80391fea172c7fd42d5870a0b5441743f9848624c21fbc33b0ca216e40f283f921f60fdc20092510c510fe619d865110ae217c43a87d707f2099202fc05f001e00340098b728bc319c441d438585aa0e1416a8739084e196c4dd42d58bc21d6c39c803905aa14dc40f42d58f4a249c16a4833806a00dc0b583412231207e39c84270cb614ec46545e18e721d6c2908a29084e196c2f0481d8682240a3acc29d0eed178629b89be873b232c08589508487090c41985370a5a14ec465827311b9090e1ce85e102ce1d641218a4f073a246c41988f3240225a40f28035006e042c0198f952a2240640b88355205117863ac8833145a148c47942438eb2090c36b85e1139620cc29c88f28eb30e749728242891f00d401b8951120e442c465439d873a26c41218833118e14e49ec8996873b0e74247881f131d123e8e58242873b090c3ac839d25c6246a1cec833103a1b3c2dc890b073a1bbc01a8037048e216c4b4832d03ca267c44f848f2075216e9718242903b090c971881c8eb3090c42d875911fe20723acc32b073a0abc3ff89870ffa0a841a686ef1066090c39585b90d9e222423c8759084e196c4e5836f060a227a3acc83304860c143ac8681165624367ef8f0312a11d66121830512b21d64161490b860a090a47fc83304860e0c47093d90a72270a459c91b0706244244fc91b12d20abca5690fa8bc300dc01c865f0bc1216e12191cb123520ce121883323962802419c39d0eba27cc13989bb105f14f4469481f85f6090a40ec0390c82293a361c6f90c1a1c92121c39d04861d6c361480f93ee261417289a68d87090c4ff839d0e721e9413982d58a6e2722121c6c305aa090c3f0c90712121a044868523116d1b0e48d82d584860e7416a8a630d86272a3e8c6ef133d1a06330803300721a0216ac383048600cc01c82d513ee270c33088e10a46288c340c3e708310b5653782d5073a1f4434086c311951f461a382d503ca1f42340c34705aa1a043e8c9510d860e72340c34305aa0e7434089970d8709cc91c468186561b0c327839d023a0a7c34089bb12ea042c91789a30bfa49ec4e3468186860cac3618033001e003401b80390cc21a0420c83e7032205ec0b68faa8d0300d401980370d010b5601a8033006e27fc4e486cf2562259c0f282d506560d0c47689af02161a0699c817f1f290b56958896705aa0ce447642d593fe00d401b86812075090e12192bd08520e0c16a89ff13ee1b0c4698d2d13364af41618955121217f414f91828d03042c47642d580da01ac034806f070614e4470836f0d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1294090491b818251ec39f4919869e48c248ac3c108764f9a488c75d1bbd24363778ce2921719948b449098e6219c48d5490788c64c7a108c2110c22532a481c2f910b1240642c869091ff17bc8a248fba68248dc7d048f7838e070c03e48ed8e5a45320e4c0a70152007491241c5838a072403e48e58cca0e2c2a988968feb14fc2d9473b8dae184c4c0915f09630c2442c42dfaa6211ec2a9838b0dd61ca474587f511561cec41b920705be12c240fc351103d19fe33f91ce8da3239436889c491cb239429c89fa8da31b4451288ed14b223dc7578a3691ef239429789fa8da327ec29188e48ba300bc01886d10ba123ce1628fbb04c923b64fd853b11c91dc613687708fb71bc41c586670a9a0f6c23d894d085908663ed86b31c150036006821883cf00340f348e1801a24623b1c00d0ec5128600684a091bb003449548d9801a2c3a469c00d23f5233e0068dd4919700348df45db801a176a34ac00d0d29231e006914e9187003489248bb801a52ba232c00d08c91ade00686b6828f00340a342ad801a0ab245bc00d25e922d60069132916700347bc4509801a1422450c00d2481227e0068a389133003451a4885801a4432432c00d125d0bfe00682fe90bf003448a485b801a43ba42cc00d23c9214e00690f0907700348c54833801a4542417c00d22a92086006914880530034014407d801a01f240fc2010fe920765bd8b99066e29da407cbe906a20d3c65147f5a27e1fae8bf8e8a8fcf071448047e5890a11fc1d347e1801a0f348eb420988164dca0f7c20900ee01ec08a811b004a07bc1c047d98df6467a003c229000d192e123864a843f032410f47d78afa368a1f9c16907e51f4ea478c488f4b193c69543e38cea0f8a2adc2470ab50b0636682c08d67147435946978cda1a5a296c52d10b11e061a58d748cdf0cb4337410d827204321c6c3ab07191dc606193608e7f03048e642d982d60b62370c16b0dc10a3e0b5926a841b0a3c106827e8e4f05ac3fa470f8dd61dc2379c65b0fc90f8e1f194988dd31bcc8e946818da2388a337c6d1267119a61b092708c6f00341e8823f1d5118a69bc858f28f50436076810c84af0ff412b46259936324c5eb8b4d2a2238fa30dc6a10d4e134a2f2c9a911911756024804508fe4fb22aec5932121123e85c85e8891345ec0e044818aca4612159c00d0566468a224c65b0bc23cec2e182951e324bac008827922b64bea217c6111df507a6006913681430034687400784b6028400381e888530f24989930f27560d849c484bf1886186c32f90b124dd00ce019853d0a4a2cba213c35d07560dd2164c6bf059249ac2ea93850ce2455a20fc23905a64bb494643f9805603043b743f58e1204cc269438387163f4a15fc5e710ca10b2130c00d0d5e1c9412091b484af0324720424382a2095a058cdd703ca1b44327829f048e0cb40588fdf245e215c42f91230fae0c641328177163502c60588dd703ca1b446f182c10c9e17f4196824703ca1fac4c387d521f60984132836d051602642008d5704861a4c2f1898108ce18e4236936484870cb412381e50c9e1fac4c387d521f60984132828b080220d46ab40b18bfa0cb46eb80b1127e1964338868d05164852058c2fb197e0cb414f8dd703ca02c4450917d181d02c62fe82c301621f9c6ab40b18bfa196c4c5406f804200940b6406d827a0482035c00d23cd01a600691d880bf195c30993fe807300340228636806f031c21180b080672bdc2948d688023196c3388467001f183c345400d801a0fd402f82f300d6003c4da82a11325003e1fa806b053605aca6d835300da090c00882f3042e01a401c85c900be00cc01b806f23b6188400782a1125226bc40e8ae30bfe08047eb909f04b642d2007c3f505e61f4c007406b801e1cf4034800f00d60e0c3b0852d13fd01ae1fa82f3001e01ac7b489750a7a230a035c06b00d2003412182bf14ce25048ed834b1aea295a15fc06b07ea0bcc034805f001a0b941fc841f23b60afa20fc06b05ca1ba401c834b23a627f21fbd1db15c501ae02f88c7001e14ec4cd4069860a0fd201cc05f07ea00dc01c806907ee269a034c41f001e0fd401b803908524a1c48882f3066a26143a582a106961ff43f98069084e2932034c3f505e62614006806d00d601a403791f12a82476c524442988520fd4179805f0cae203c5264429801a10a432b8a52885318ac980441f87ea090c01b803912760fde32b928680bf20cc1fa400f87ea20cc0078243128626c420f898f08521d2c3ff91d107ee003453583f500be293c21786ff0dee296ca128a62885f003c0068c9114d510a600789b112360ccc4794427801e109a1fbc00f07ea196c0068a6b106652d44d88427131e298c6a78a0087eb003c0068429084e196c1fa94b514d6273c29b8a0487eb10a400784270cb618ac01c864107ee0034121806b00d20044036806f042e3cec980894714d6247c8f889cf07ea297a214c429083f0034a5a8a05001a52d447b800f0a7629aa1fbc06d00d600344b694b506160034740896c87eb1ca4122866907ed0e0e9158a3c806b060c0b78fae801f208c1c1800d14a64af44b683f514ce003c522891f03ca01ac01a803700de281427f84e12412410a1fac00d0e4d003e8e5800e8027080489f400f87061ce4006806b00d2003c009806d00de) (ReplayFast.packedGroup 6 0x24363ae88de8d333c341a7869923aa22c4485890d123129068e58a3f860a0d223b9c2010ee60aba51ec53715f517562b685d48e3b43b40d545f58bea1c7236ac6d509fd28e688a873e946f0eb405b4977875a25da51ac32502d23532518c35d07560e42516c58f037128a640a8390800b1ec43d987a11e02001409041b7827606da512c0f12665288e958923a9443030c0dc462981a218a2509c13f142527be0ba89ee8eab15a43aa49078cea241a48fc143123d0fe601d83f8943f04e494b49e781ba279a1bec3c706f924262e189089437088ca0043e587ca53da50bc67519e517362b885cc942b19746da4069879a01a215fc667057d284e0648e2491771cd445d4a118f4221fa506c89320b128260d8943f01fa00a2502c9f5148614845104a01835612ec0d749ff8d4253021f9c32507e619e225cc4b9098206c24fec737063a128435f49f39f1606447f9454393e6150c58585451601150e2a1854b166527ce59e8b030aa22ca24f2c26b1fa9278e2cd8e86931f0f4438b84fa92cf38b42948e06901f278c4f2853b0a523612367c80f0d9e34fc1a58ce68d9f203c619462b830e27ca2f2c5e511f115062a086cf1602154c58e4541964e2ccc2a68b0a850318ac3198280832704fc087418d831a2cf42a08b26831b259c2a0898e830327f40c9818d0302405a4fec193031a40ba4fdc9fb20d605ec81a49fb82ea061c81249f7a7e6270a459c8b31ded27ce0c58f9e93af275c4f78fa90322405a4f7c17f02f63e4a4f5d1bb232d279e99b929293cb278c6c785231b41278e57e8b090a422c023aac75521ee1ac4913497b884225ea4f0c3cd0825277e11e817c855b0ab416c4193832606340bd906493b7077410b4035806a3d824ebc18702ea062c7c849cb81be01aa4bcc59b1eb506360c3818d02ea407a32fc65f0bba51e44bc8406938f06344e34195830206547d449bb9376062c0c38f98939327244eb9026806b272c01a81711f31275e0c18fb893ab18b431e84108d6718b431e841883134c1c0af818884331acc10c853d0a5235924e8c0f517810d8e1e48362939f01d403884fa8e17052c4ce417d82ae0c2a0b9c1730e1605f4a549016939700d480e49c982de05c47d249c7831605d47d8423f847e24ca4e2cab316760cc456f49bb937640b2052d3e30149270e4e289c3032606547c949c5831a061c0c58f9a93873efc0c8902e93831ccc08285712a3926fe81b8fc702ee41b24dec3c3074926ee0c88fbc9373091c9a149b5858e1afa266c4cd09a526c61d983749267010c49949af808e01f24d5c04301aa01f24cfc3c7133d26a61ea9342933f03844cf49a788164dea4d1c049077e01f20efc1df228a0b624d0c13f036d267e9c9939a933b03f409a499b84d209b47fb499993160a4c98b45418a921504599438d893a0e324cbc62d0c7a10521c6c423278a1e5c1c64453819a1dbc3be878d0f124e84229809e859b05ac16686be932b06dc8f480ac93274a0421344cd834a13320c4d203005105ce385818902e525f614f832d0d0105f60bc817d1f251c2e4be870a931f151458e498d82da4324014498989d246624c2c15301ca0282470c04311c125ee1d6939892f307640f8497788464f143cb838e83b7175c0ed83650d7d25d606d804302ae02824b6c15509ed244e29c8d628af3408483381831f65086e2bc891283bf077c10d496986962b4a4b3cb1f0a9e2ca24afc6ef0dd61bb4662493f853e24fa4acc34b069e32b2489c913170924ee0bb8171206124ce06c807c84bf097c7d1817b1f6d097e0bf819120490976023823500f907e618381f884b3430412e825904be3f6a12ec25d1fa11b3e2a7855115fd06160c28fc12106063c81841859276061449945a58b4a168c87245cf8d9e173a4aac3511519254e90b8ee921f525461968333157a0d34552423b847630da4a6c0bb262d2526659834d1b51251e669834d1c5d02c66378ba501623452489cb5306a22dba2bcc5791225250e4a18d3119b20d2c613494392862fb41a88ca092870d3c1a68be681f7366407d4941a7264e540b647d78cd61d3c745890b0dde331207dc0fb0fae383249fc29d16dd244e5bc834b16b915e61a7834d16a1132e33a84ca839f073c17d857891b3070c0e388d28af315e45e78bcb1502073c489875f177e2e7c2918bb50396157c17c85b10b660bdc46c493b9786412249bd1810355073e2bc8bcf16ea073c5e5811d0eb62dfc4258bcc839f472c5e68b9f0a762a020e6c1cf039a07a4469846f25e51c46238846f03d115e63888b5921ea2eac49b85790ae22ed22bcc71116b215e45e88bbe8af324dc49d8579172d24ee3888b59227a2f2c26f913b0dfe2f2423d89370a7e199c28c838b17161f6c44b84510dbb17f436e4711a96a2dd449b853f0ad215dc2b88579177e2eac5da8b970e22476c5e447118dea08041c58711227d24de49b927d16e924de49b9211179524de49b8b7f05ca2e7a18bc249069e0c5a49bc84b179a24dc9668bbe926f1d847408bca926b0ce45c2415f8572057c1914933a06206247ce4931868628fc3a245eba3fa12ac2f5492f8ec235fa496c7611c011dde14f8776925715242a78e0a86cb0f2c1b28380847708ec1a6835117b50df6205837c925300ac065877e89cb04f4272893300d9248e2978876924305449d4491f81e2)) (q (ReplayFast.packedGroup 6 0x1cac46f88bb087a14fc59d912b279e2c445d28a9914fe19b412282af056e37345078ab3067607c4145805f166a415416a8b6707a62efa157ca7f15be2a2448c88a922020bec1578ac887c7207c59b437f8dea0a84444408f976a22ec4c1912b279e023c4eb892106fe104c5cf408f91762ed49e7912b23ee10f405480a30cb6231c00f808f0736085c79d888707c62efe284857a976b472c4c188bb060a48ec1a48180948b0d3c5228880973f37340548a47a476275a45dca4711762b7c0b38a489177291c59e8b1f0dda237c21e81590a7e2e7c45d8a9922562e961498a0e973f0a7c1508ab305ea2b22523ca471493472c0054a47a6d244ac8fb898302ce472c507829313ee4fcc1a4886705ea250a507ca4f03d124ee5078e8a9177246488188ba8af315e449d8fc102de3e7251dc70b2991283e881831684f70f9c13d49dd99ae2e7c6d3489d860a48ea21ec7232396227421e8b8e913b283c4c1815705f6277406c8293113a5322507c7231306055c18389dd11c21a4a4eec1af149206c227ccdcd09f20c2a4cbc26d04de42ca4c1c4f51273472c22348c3a0ea41240bb8fdc8e3f28ec5078983148e277440f89388a2702241b689968a13142428944e1847207c226dc71f09c2136c63a471f98c6137c63547198e322f643b08bd68e331d7c3ae8bd48c2b185c30a807c83b3076495546bf8e3e1c6435f45c598da136c63b408d811a1a943168743001602342e385c511863f22046ca6f01192e7e40f8e2c8ee71dcc1924b97a3d206fa046c08d00152df617d844884f336cc6e8854f1b79023613c808d08d62e3c1f3850d0d5e1a9c1f3865b16a61c944b8861f06124ec42d2841096a70c9452bc16914ad0236537808c965747a49244a89974a2816502833f066e2df2502cbc5066634ba4e2c9c5066e0cf46204853984e1d6c612408d811a002a3b9ca890a5b281459585291a3a0474664408d96a609e45cf8b8f221e121c1f3885307e6295439a865b0a5a02342248b97060a250c0c0833b0ee62cea5d5cfbf02fe41925cfcb5304f22e3c887848705f204540c082fb03f90236a2d845d01192e5e1828309022d2d4e5cb8b5300152e5e0058279172e2e7c2b78a5507e60c1483e89c3163e29fc56f8b0315922acc1a690e6973f09e45cb8b9e974b2cec9ea8a7e973f0bcc17d907d138607f25ccc6e71bed0cee5cc833b067e14ec5ce433b95660cec53f4b99978a2cec19c8c8c972f4fcc1ad4b8fa02a35cca6f8dce971736942488495209509e65378278880b03842024a3d947a2d3a202d40b237610125c2c75d0ebe37fa13cc279001529260a482fb1339254622f8a4891770d3c76e488395ce2aec1968a848d0f10340514599a4ca27da285c0e124bd09e65a98278891f0934978427984f21612046c65b0cea2d9c1f1808d091e221a13cc27908da119c0f4850a8a5b19dc45d450b84f2142c88786af0e6a14b444181808a5b29bc535450b84f2119c23681e908da515c5379059170909e68ca86870b3209e4537850b060a046c296450b8d0e166413c850b26aa045400e93e90355142e13c8a6f0a151a1e13c94e68a1706045354279a32a16045c5859924ca29bc39a853f0a1605945c782fb060a0d6c343868925f609e44fb8b891e764ffc4a8875d147b28f458d4951969e2a845738a8515762d0434c895128352e3e537940b17090dae1e383c106d52e2e2b78580970b270c5354b7f9b1e30346dc8cbd103e376a4edc23313b52dee17c82f700f92dd619f8b6096e70cd419d8aa696df33ec5accd7d023a32aa096cae7025a2d2a5aac6ed0dde330a5a9c16710a51dde397877696a331542958c6e965b1d7c63a46058eb60c922bfc8d30e4915762bf855c8b4b11b4233807c8b3301e45aa4531845a1812296c1810a5a2c642988aea8b0b16642ce8595211d16062c18b2c8abb16942ae90928aff15fc2c28581211d2116422848a965b16542ce9092965738342948b3c940b28146974a6398620d3c69e46bb94c62d3231fc63f0d7612848d34b1d8a3a14d436c4b0f986a3c5c6a0444ba1da029ca05808f08952bf643d905913f503a623680e895c32c5c56bc517165d04b60968b4e940b281471a4ac58e0a34ca53bca77206a3f140bb906a95132cf4564811d15bd279654489e504d209b47c649e593ca3e3a544c99b02ee2a06540826904da3ffa540d00304d641c24cdc99b208a09ac7fc495997f6256467e4a7794ee40940b88fa294ef060c0b78fb694c7298c58d47df8fbe2cf2535ca6b0ec21d7c5a74a6b96961d745a64a67949e486a531cae905ca2b4a488c9110ebe1d846f149119222378252fc08908020fec7354a5ba96e323252cc6772a721a322f9c6710c2217ca52bc8031ba1113e33a844e8db3387436c8e2094a70544a614a4f87a2431a4f0c3c913c1290604483b707563dea503c6112445281608e8cd68837196c20d44598ec2116231cc7231e1d17562ea8a4109de13b42b686388bab472c2ea8a4109de13b450288588c730d5ca1f88588bab472c52084ef09da18e42ea88588c73290427786fb09da324442c86390eba280c28b8a2e8c7328cc5368521140d18c631886390d2129363668c669493118c03e441b88361a42520ca4123961c8c86e91a50015291688189188ee71cac3ae8a7f15be2b2459b8b031532194c12386ef0ee5) (ReplayFast.packedGroup 6 0x257c34f853f190d1dde376880f0aa61a7c294871f8a76301a34fc3371146246445491010e961a6e29d8cb8825314a460840718d3e04a403889f91b0214e46f1407193f204a40388cfb0a72344a038cd4b13f21ddc03887e516b21a6c24f8d391bfd1a6e1d3869b06662ddc08e8bd48d37154c376891911524404456834f0d3654a438f43a797d6047461840718eee352c4fc855f00e20e9c6cb8c151ac237f41a785bb0fce0cbc3f547e78fce1fae1798c768fcf22043ff9529175d0e9e0e5855f0eee01c41d389f90fce154c3f5880321b61fe41c5832f05e63252401c34f0a7230323fcc5532116436c7ae817509c11fae2a98bf91af60d3c95d47e793f2363c29c8d468fcb435c6d547df86662eba38fc74b16ed04a64fc81290e3e14ec68a471f8e3e1dde2af8763839650fc38888b70fce13c49d786948e530be435b471f8a7a1c3e3ad8cf88daf1b5c626412982521a7e34f86fd8abe072c89846eb9b1a047465746d785e60d2234fca3f189904a6094855f0396321c33dc53d0a763522094c1290abe072c643853d0a762fd2270c34f127504a6270855f0396321c36b867a80e3072c34f80710252532234fc6710e0e51fc108869e8daf157c0e58c870eb6374a34fd16d0d6e16d2313c07d10b210ba270c55f0396321c17d84e10c4e19ee29d853d1aad189e19b834f1d1622a4880874b0a7614f465344e18a7614f46a143a5a2b20e92258c33310390e9e4de83a7200e0e943f2836b0b69127e65b8db688db153419d443d9e82320c1938c1a849f04741a68dab1d1622a4880824f17a9104e23d815b0a9a10f419d43e3993230c4193c32f14890bfe7e6893685bf14ec6e3405f811e017c74081fc811f017c411808e84c70a7c209408f811e017c740826306490a2686a88a7142d023e02f82890dee0c94a9d8529011d0a26648805e811f05a46de405f80be023c0fcd1cb03f907c633d944c80bf023c02f87df060a0c9202fc08f16762cf446f8ab303e20b7c53f82ff056e2ca42928af1118e2a643ad832505f6017c5be8ac9166a07e459b91dd05110bfe0478b3b03e20b7c59e8b1f11be539c581875b064a0bec56482ff118e11241f18a9885ff438c59d42df83e2023c59d8ab3167a2c7c3768adf138a29fc16f94e7031a2ca452285251532547c57842df811e2cf458f8b0321ce1d6c1a6832505f62b220f8c08f16762acc5c781f10fbe0c940478b1f02ce2ca423d818d0d9a2cf43958b7d05f6123459b8ac905be2c0a0f8cb8f02b2023c59d8ab3163e2b7c4e2829f14fe091c18c87df0ffa0c945be8b3729262c42047c08f10962984047884b08da023c0f88dcd056e127c1418b5300be0bfa141c24d0cee0a4c14188c685ff0bec31381f916fa477417f8c8d184a335c71682891c4d0bfe17f8529182d0bfe313852912ce31ec6648e05051308041a881e5212d07c60f8830516a507c6047846d093e0bfc24782892a3e02cc0cc937f03e10bfe5a9846d093e138431382ff0e562df424683271826305c5ef8c2518022f9c610847b0d9a0b7e14e82de891b196c8e285e3091a12c2193c24516fa0c9c6fa8de51b2a330c6f9865307b60d44100870e864f2df44ee8b7d0a520c9c4b3881f1991189e5e285291765138617d8b52893f1e1c236c08f02ce24c40478b8f10060c941788b7d05f608342b783e702ce1c7c284405f89c2017a144c763051a34dc983828910750bfe29f943101f50bc63b1824d1b150b560638829249109e698882f0841b059c194408f85fe023c68591cb10ed023e04782ff23960c9433c887705aa36cc6de827902b611ec32c92bd18ce0cbc14f86c7148a104c60485270a0e46dc6a683db08ba361a047c2ff011e472c19283f30cf205a416a89f51b66196424f8c09058646dc2fe83cf041a361c2a9862708da2dea313d1b708a2353421f83d51b9615ee1c582be893f472c1928169257a319c363829f065e1cbc1a78a45110214fc2a991d51e4a361c6a68675173a112c04d8e631fd2127c34f44a982ea141a21fc293236e43ac10a891504fd10f614f86c708271cbc313433b82b610fa17fc08f140a295c192833b1bea34bc6e784771c6a0bec66b834d05fe1b0c2bd42ff9c6a37d43768c2505fe1d2c0b586d70ffa32343bb8e2686770cec29d8d0a8677295c19282fb0826295414986c3110e19dc9cf833b060a2d5421e8cc318e637c41a68ba8887b1ca4254834d128e252465d8c3d0b7610f40fd44a9895214ec6c387eb03f51b0e14985e10c1a2df44cc89150d25104e5028a57064a0bec4a18a55060a104a254c53b1b95104e5aa86c30826330c60987811be5104e20984a90a76319a254c53b181232ec2548dca8d872df45c7420d8ade08322bdce351bea38b414988870ff2369c485917f03f50bfe3618e2d184a0bfc17a878119ad0bfe71a8c25069e1b0c71686eb0cca290c6fa8c8d0af6291437e853f0ff224ac39283eb0c3a241c17f48878176253452c41fb852644fc44781fb0bfa1b26140898a8d3318740f444a9849229142dd82010fa212a48fe45eb8cee0a4c9cf420d852602eca83820d224225422bdce2d19ae309452d824904021a643ff91d10bd510f623b829f24e5104e3658a4c86771b2c3648dc8811f023c27a42d58dc62e62157c57b01f627ea0f8c57b01f62bf2047ce812396023c59e8b1f0dda))) (q (q (ReplayFast.packedGroup 6 0x36843358f41145e0e6c6e2924f05f611a432d8e1d09ba0a1470c838b112e17f434985112172105a142c0110ce2240c6df421184221ca496842038066017c101828516ae0b1219fc4690cb6105a162ca33039646741a092011b9a0bcc319864504a60944180815f06b62ef4667830313b600a485c833f026a0b1404d8d6d08ca10541bc8726858b3e9c7ee4285840600cc02f8b570eb60a143ad81cb233a0d0490082f30c6618ec182830106b60c0c6f58c191456332c35b8859103e1a2c3078e16850b0c146cf42038066017c101843d0fa6371a101c03300be10f410182c5050a09cc38f42c5887a0a143ad8413058a31c45d38a0b1bd61cec38887630cb60bec6f3853f25d633046f4829d06a2242c9fb88aa858b10f4209875b08da0b1461d8c81103e112463f42c588d20b146658bb9103e0d4470b8e8b23c24b4445685fd1c563842162c6cd0892127c32982450d360a7440f8351144e3a2c39d88ad1156383c3ea87e903ca09940c882c4893f2dc440f8bb688db10f43ad82fb0a76370a142c43d0ea1080e02f8033087a080c5ff843d13b21d6c6cf8711091e0a4c18480b311a61a4a101c05f006610f46c986ed18b61b345c989d9050a19b4101875b1b3e1cec17d8d9d1962079414e83510ec614fc3a7941d1155080e101843d8abe0832209c33f067a2d92142cda1067e2e4a131c67d050900ce094803283a3159c1f58659063500ce02f92cd04c600cc02f81d11a2a104c2918d26882734542af8f250a7233f20e8c2630066017c8e581d10a4607446838cff1a22153c23d841322c234348b086f308d2072c2db84d9139e356c05191bb15c60fa448444138a4e33b20e8c1d11a0e345c2af8f250a7233ba0e8c4130e62154c23684770cb210f4757916105fa348c3798d1f09ba356c571867103a110f62a992bd087a14e4678443d8abe143c83e843c88db34242af850f1e4a4b4c0b0816b023210f60e592a710f5104e67f8d010abe3c9429c8cea84c7017c966803300be4af4131843d2396104c2368dbb0a4637ba236c2750a4628cc70f865905860b948db83cf08da333a209c263087a472c209849f0a4637ac505811d0cb20b0c2f38cc0893f27b4258849e8827098c21e91cb082617dc2918c8112b6047432c82c30bce30ea2fbcc6b12ae047432c82c30bce30e2209c263087a472c197829f0826148c08591610a720b0c13985fd1ace1e945c345e7a36e0f3c236c47116f5104e14f832f0dda179c2fb815b08da104c4268ba1048e21f22fbc9f11b861964161811d236e09043948cb88bcf274c37584b18cb212a617b8729236d10f68e586fc84eb31bc6f08dc71b220cbc21e42638bee098c13a8c1d0a46303a13ac4b10a46472c0e58c19023a2f9425484690b6e0be413a44b1980e472c95e8bdd065e179a131c5f70bf6098c25893d92562426c8b09243065609242918c851c2a2ef4379829f02160794327809911e512c6a2082639b2236ec6e3924502b611b42588d5727b243f4958909b1bc21b04637832b0dce098a2fdc5f70c964f641a792b12136458419585fb0cf6148c34f909b0656072c1a784e102ea05ec23485b7144640c22fdc34f0d2e056c29183170bf6360a34fcba71bce506c34f4697869e1a5c6ce941b1725192e2fb9161069e472c95e864b0dae19ec1958a6e8daf148c62585391ab2439c5c3467b869e50dc33d815b1b6231948738b9a8c97192c29185391a89192e62b8d891722192c6a1469fa57a31c234bd2bd18b519ee1a7831709c247546d888b1091517de2af81cb239616c47b289cf18bd179e5fe8c0b286e30142098bdc8963149c6e344a98952149c29c8c0689532fdc2918bf4887b1b9c20943a788c216ca1cac74d14ed0cee197833316d50b7e1ca8b7a849f159ca184033806604a623a805e80e3052407f403380be4b3402f8071025200cc1278e031b5e3504710854d0676056c42691d50dae33a4626832b10f22152127c24f05be09cc1d342df85be093a1c2cd71175d0b7e62682730dae0d24182852716b1093e6f68d25189a1b5c1a48305049e3332019c071006619ec16f8c4d04e60d2418285250e1d0b7e6268349060a1a7a019c529006601c436b8ccf189a0d241828e1f05ca371a019c071189a09cc1a483050eb600ca094c05f00e204a416f83851a490e9e2938cfa870b148c68942ff87b611ec74588a92322141c254815902f605fc81882ff1f810b7e094805f00e20b7c61a8e031b5e3884236815b109a47544308ce9074e0cbc1c243a782b611b442691d510c233a417d8e470dce104c1c2c2f319390b7e02f8f4105be056c1c283a71b2e30546ff83db069e1a5c3718844874f0e147a08d4b0dda11ec21e83db08da2124423877523a220dc4578e8b1232298c1d384b10422251417c8b5b0d6e1e0c9688c2a89633d7461784ad0e26179a1c2c15b1e8212c46cb8c1507b61a5c3ef838489631bb421e846d0eea22bc7458919069a0bec5f5443d980612c445142df9e8237b460d86ed087a0b7c70e811d0bed0b7e16f833317750b7e376891911524404124917705ea3332094c05f02520b7a219d13f04de10ca34fc75b1a450b7e294869f00e20b7a34fc52900e214ec3ad8dc2825304a402f467b8a52349a094c12900e214a429d8d08825301c4094852905bd04a617d807103961ddc094867b0892) (ReplayFast.packedGroup 6 0x14bc6e142718ebe0e5429782748157004432c91cb014e02ac2a38283046215f429982710a5e354c67686ed023a0b1421f8ca6846300448e580a70afa13d41f3823121fa1a9c88793df0b0a510c2ca859d1f86064481942838022472c05382830a5e37643af8ddc850700448e580a701560e2c297828305110b166ab832717e90a2629982710ebe354a141c0112396029c2be84f50cb2026c1f3823121fa0e94353910f27be1614a21862b0b2a4232055c0ab014e026c28e87570ae214bc6c240ab8136029c00891cb0a5e02aa118d07d0232121c88740ab9b221d7c6c640a78422004605580110136029ca9d848c830b433c2d090888157004404d80ab014e54ec11840ab8022026c05380ab030a14748ed80a705060b1416886c709be54eca5a8e191a4a333419782890f0217f42ff8c1b2a92384a168d53b1c390b162e6890e85131b9c44786190e290a0e37b93d7121d042e70b8ccb03f6004c60c40ab8136029c17f80110136029c3b0953b1d0214746cf40118136029c055801118ee1d7463c40118156026c0538289193a31840858011188a0b1432d8b7d192a0e2c2a486ed0b8a31b423b912911ca20dc2fe88ab131624645f04011993a0b14246896b002232541788be105f6207c61f410b813602ac14480a70a66314a055c0ab0136029c29789108157026c053857d0506042c05582891296365c68d82d111ce0c9c60a82fb0cee0a4c9cf8dfb198e0d341c287d685a3346c50c86f90c1a19c42ed8baf1bf60de4168834d28350de61a7941a8157026c053828302161d742a486ed07c619ac1f5832708260de432d852f1bb630341c581fb052619dc4c591b710d20beca9c8451104e02aa1bcc0a70eba0de429780a68827029c2be852f0d863032055c0ab08610fae053852f1a250f8e04d80a702161d7417f43958a5e3452141c09b0506042a144c09b0512042a141c0a7050615f4005428387c60a240538167072a0a0c17d852f16fd0e561ca80a687c71be414480a70ce251fc00883958a5e0de62998d5485ff14bc6c742898eba029a130c52f1b75042e04d80a7021628720c2c09b021714d405340118ce2183400888351206112204dd51b050a0984085809b165a31e204dc28505120bfc3af8549013602e628e8c80813715f42b780b9030a13d426d8c5101363fc217fc28505fe147464242ff817231bc29c8c5485132da43af8b6c8217098414282ff02160a243af851d1bd50a2628e8dee82170a141bc8339051215f42b78f2509ea0f8c3af8d5f1b6e026c0858185072a16242c888fb1f850f8e144856f1e4a244c6dd4379975a1d7c5d842ff84c20a2414282ff06f20f8c3af884b07d6152437683270a3a19645158c1905860a4c8db85fd0a0a117c4be8b7b1c22181c44343eb8a3a348a1f1c26105121cc400d841304c20a1417f844a86f30bfc14283790ebe14745dc43798a3a2ef217fc289050a15f42b78f2509ea0de419c82ff0ebe15240c283950a5e50ba1cacff11fca168c1aa8fc486f30a1417f875f0a5e2e8217fc56f1e4a09c2144c285058a0a2416fcb85125a380a162c4330eba1d7c64c4289850a0a2416f951f05fe0f8c16242ff8bc60a648e287370c7e0e549f042df85120de41424289850a1c6419c856f017208340c2834905121d743af8549191635f2144c285017215bc0c287190672105c26f8761089e36042c8858d01363efc7f093971fc508c62be8230817315bc0c283eb120e0bfc33a820d0e6a196c22e8a1711fa53342898289286a191c05c82df1712181c2f491530bb9123629a851d190511b628e8e1c88cb0cdc5ba444f8ade0a142be84f521a1112e299851d1ad911166e0893487c71d743af8dff1a7a1bb42a483e2886732743b08c9a882f35fc29e8e4684e314bc2998d5684c312348e5828504e209841bcc57d0f0d09868e594e702ce09843ae833b867a0cec622433d86720cbc19e8b8284e309c48e583788827178c62e93e0872b46eca2d4379858a0a12138c2850ade472c106827104c3472c2b7820d0692061433a856f07d6539c130845f088a132c0cc843484c315f41f5856f05fe539c9b7907d04c2270a17fc0430092113a130c6a7038e25b413042c58a6a1474710428d8abe4472142c1290423212c0194203872a15e20c2c67521da23f422541298252029e02f92cd0066017c0c282c5014e08449008daf1c06153410142118066029c90082c5030a14047a08033014e017c101c28d0396123c876811910f6069c4eb40a78066017c05381cb068237341ad83030b31029e16281850a02029c3e98de2814f0b140c28501014e2bd46dc40a7858a06142808f410066017c2918c0d0396140440782ff0a461bb41a880a7197a072c23485b709b20f6c23d8203107221242568507071605644d28210840720948e88203140608461428dda814f140440783db0396149c23d8cab0736029c10888490a0e05644f791891f9a18cc31d81ab01264fa4348421187b61cb441291d1040632ac5c689cd1af6340c1088d76858b14a40c24203871610ca0c2c03300be080c1629201058a10f47108c1b039646741a08dcd05e6094c1ad8ccd060642e41a8926503090b1621e82c504e635ac29c8dc4858b10f46418e211bda1bb46d0895d18360b1466683511d1622a46e2924f021624147678eaa858b10f46f687511c42)) (q (ReplayFast.packedGroup 6 0x466a4687408163266c0c3853a80eb1a4c9448690806b2dbc6c04011802224e401a4011806a054c03a801106aa072c0e381190e8a02c409982708237293c22784ce8233111c01a40b1806a0d640a9830b00f609040e381cb0162196428940b1806a0d5484d409b8312058c014408b8236098201ac03502ae01d400881190b66022c17b88e106f1022e0459161013604bc4e183430022472401a807510f6219c3a68119016216cc9db84690586149a097c0751f9a41f40d6409b811600d403a809b0021046601a801100ea022c8e58119068604bc0998709035a40f41f1848329e104be045803523960cf208cc01100ea00d404591cb02e2055c0e7409ba39643b429e83791419022e0088035011613b427485d500ea04644e1809b287e272a04dc011006a022c27485d506b5022e01a815700ea00440b8809b1d9e04bc2d9897511c2036c119817313ae3a744e1809106920c5486e808b017905ce876812f806a004403a817101363b3c273815706f20b14449830b106608e40b9812f138606c425c8973096a0d241068163063e27f418e86e103c228241f2875082e700d4008807502e2026c2d981af08d2142a0b8c157047a05f40998709020e06b40d8903d01b2233c8b8848309ad026e11d803481170a04897403580ea16c401a907d0022472404580750136472c43d88670e9a295204dc01100ea00d483e91c90116160443d88670e9a19e201ac011011601d4097804302ee16d406d809b02e206b409580a10a521c4c388817306a600d42bc8075040606b400891c90ba60cec13486c9186505de045801100ea05dc08c89d682ef022c03a801102ee29dc0b88275064a06b4389813302564294294417780ea026e7e681ac811701d42d890ed002201d404d812f20b24fcc953944300c2224c37d91cb07d610c417f84a101160d6a097c075035d026e0838413056a04ba03ac01100ea15942b6884b0015022e93a89710d2618c432d86bf06ca104203ac07502ee066c83e91cb069227dc1ad40758022159403a815702ee066c83e84ff149e0d4c4fb407581160d4c1a480110ada15942ba81770336069c03a806f0cb2026c17b82f901d245843a086a70d520fd48d1852d078247041cb83a081d303a44a0806708ce1a4c714841a813700442bb856507e615b404d408b802215b42ba8177033601d483e89c280eb477c037905927e6022c953944300ea0184449835b11320acc1fa834907424fec39886610d1d05de2ae8176839f134c3a2417782ee073c008856506b208ee0ab9112839f05dc1bd8a4682ef0fa40a9835906aa05dc27c91970482084a0bbc3e900220d541ac817705ee0c9c3a2844f0d4e0fd20bbc0110aee0dec1f4856506aa3b3c0d0835902a60c2c119827f0ada10cc89c8239082e0fcc0e7823b0d9e05dc3af832e839f09fc4618fd9039e0a244f2833317b510ce19c844b0a72230a1f4c37b1d9e275a1cac48710a60c921bdc0110aca15b4524850706aa48dc84d8507275a0374008856506aa27ac1ac923707d2005401081531d9e43b42bb8339072a196c219856f05ee2dec2d284110d260dec9d8456f8a72250a283c5070abb472c193450780220c9c283810711260d0c4f5453da1da2802283c0110aca15b42bb871d0266141a29dd08104d6401229cc6cf0ebe1d84587452d8d261a441e2867107410e56824817b20e909c61ca827113fd05c60b886a28a5327244df45278a722562289c6930d1a19d4239444f8092071c0e1882111ee0f043494327802215942b6800a839f0c9c0e7844f127e144c5eb435786ae29bc22345238b0a0fca289c75f16f22d743748bd28a0f026c1f945058e8a136e1ca84d3949e1b52265cce919ce1d8466c44b18c663ae220bc671082e482a0dec1bd0649121e2588487186112c63af87611869127e96c9099220a1236318953721b9121e3ae8c3288cb1a4434986712a41117e215924884eb16442c486a2813709d43af809a889f1d7c5dc85171741112e2968324889317c496344458316061c7c441198df6046221fcb1d0ee510ce8dd91e288631cdc35582fe882f1c14644947f0c2223da08dc26902350a0e85b90bf04d640420c2d08705060612209c13303550fae2b691b30aba2e3a1f1d1ff268e45c40be433b86763d1a1d2d3db09a50e660d98189232e0e649f843958d421a9c2684195938e06545d543858cc24a9a1bcc13303610cf68ff817c825f50fc0998709025d05c619e8fa102e2408a19ec18302de3ed219dc33b1f2e05c480d433b830605bc7d6412fa07a04ba19cc33b067a1192197c625243e02c2193cb6116c62da41728b5e82f3414c0bc907a8477086c199833904750bfe045812fa3be2284097816c85e313bc276807c82ef41dc7f1817720990b46985827e858b0194031830a85130ce419784450ebe2e02093c143129d046e13690088233046c08c923b024d0a0e2c58587210909c68ff88ce84c342bc8064231a0f2413c0bb8fe4842307943278264817315bc10640a78de21ad204dc51d0a5e371a008c0110422004441180112396026c05380ab9b6e15f449140a781361d7c130409b8022029c8e5809b015602e400880ab0136029c11891cb0a663142055c09b014e02ac118953b014e026c3af8b50815714742978c64813700444118011109600448e580a7013602ac13882758a3a) (q (ReplayFast.packedGroup 6 0x52d41b44407a3962a7a1b4c369080a2a649088571152e145c549436986d22a7a202d2c5080a2a548e483ff25de2a8a1ffc1cb0aca0ffa202d2cf258a4bbc17d86ed151a1cbc96492af15160e5c150811d153e101429f855f0ace2a5c548847b091622ac41b888928c216e454e90c51535101696281cb151e16ca1ffc4e90b610fee69e875f1a810d161a28447297a00421fac337066624721a2c3f504970044125834504a90fd600883f3860a073a1f5c7950e7d0fa60748b270dce2d321d1d4a50ae60e8a0c0c18111050f9627384eb10b1085614991b7042a0a021f1c397154625a45744397850e2afc1a78a8a870b4af4008428985122b521bdcad91586047458b409181224fa21b4ca93151a0b94545435d8de215ea19ec353064101c61a0835a80130024038433b80121afa166c00905990cc6004865e81ff002407f41db8012076a197c009080d0b2600482c88553002415442438012090a194c0090c110c9e004869c863f00243ec431d80124f8216bc00905ad0bfe00493c285fb002497d42cf8012131207cc00901f10b160048646857f0c0418186b685671d6c59741ed82d607b43cc42af86ba0e42144cac1023a2bda143c34d12a909d637186ef159d09c6319863b0d1509562be856502510866329865114e906065b98a73066229c204dd307013505ce36f8e4482a72b941a78a9e81d31b8c3768b22815f142419440a58076114a050c6c7142902260a1848880a7030c4ca404b93ee0602004c04b0011003651a8d530ec23552004c00901120db42e085c30b8e02840328047009203a40068be31dee292c0f99290801b02840b9800c803728a43b7400d8142018c0338053001213fc00d800d04aa165c4fa40a18142014c1b4808906da275435980e10c6a1a1a050c053014200242e085c304320294299852b02a602ba050c0a100a6002427a938f23fe09c477b82751f021fb42b582ae84eb002404483fb0b3628d2138c0092585054e2e085c3265902be0048b16814b0294297879300122bda050c0530012170c2e080a1058a0862050c0a100a600244598ef7051207f2050c00901120db405091a913a9028602982fd058a2e3a029c2fd015e028423485a700a502be1ff80a1001218d431691ed0d21029600485c10b863542050c5b10b6e157c53e409d91e21d8446f401b92c600240748049008a17042e188d711e2238c47485ff185900260508009013a16b400d409d81120db44ea809d00c2005413080a514be2332050c09d12c60124022800904c202241b688d7015e006c2d589d5050d006e04e82610d5a18d446f91cb0ea6006c47a409d8012027407280a1079a07a2050c00902a6027407280a112fd006e3ae801a813b0acc35686a50e4a002430e88dc801b0afc0444009813a227418282cf0c5a1a9404e8743063a08f4391815704c202241b6863d24aa09d497e89d5119e0f340068069191e290401c893d04e200242ce88de84eb0c7492a82cf0c5a1a9404e874304c25144143806904ea1cf452f8af880130bfc0048089006215f47ad431d8c5a18d434687230139014e31e86b900a50bfe09f813b1d350a1e04485c1050d0b4627485d4859f18e404e42b38e460ffa144c5971f0d0276159809d058a18b4130808906da18f4167841905110b3e4b0826101c2237c0f442c58b3a165477842b3813a02241b689d511820aca15fc49109323ac2159c26105110abe17e8786851302242e094e9162102762db830908a20984356862d0b861a9439289610bfa1a241208f3708e211a435b8e67007223a44b188d711a22334378809d07160f5415f428791c623541b788cc84eb02241b6863d0c5a10542e092dd1dfe2bcc55481e514e909c6044836d0b82170c7728be30b3e1cf471c4261860a0042088c497022109566cd8ef0849715f42b2803284770e143a141cf82ee4d540bb81a5011e06020bbc1cf0e3a05da10cc32502d2313a0b9c01702e5073e0bb93f3039d05de0478177032906f60de82190ec21d74534421994da1d7c5324177a8ae05da0e7c08f06b505de04789c281d3019c0328e32811f03a4047417380c60452074cf8523523c3a058c677228d02561f3848c811f023c0088347088d023e00882cf01d2023c399857702e602a4a0580b0811f03a4876801106820d1c04a93f328a242e414b81ab134a05dc04782f3087d023e2b6808f14a216120bbc68508ba1694206812b055d02c60bb808e812b025407482190cb643b40088341068e073c83181ab23c626940a4839506020bcc2d2856f08ca02c20e7c01106824164a2181ce843302a4a058011068e4e3c2c28b5281d3025400889d7034e08ec2b8834113ae0d1c1a98301060603a410c423b90ce0d041a3835305e6478c2b742038ebe116204ac6430c6618ec04a8609080a12c20e7c2f3271e148a0d7c4c913a104be14c863b0c66216430a868b078e53e2082c4cb0eba1d7c672409586a604140088341012a0b3c4eb40958ae218ec321863302d602540d389c123be0bcc37f82d104a9041600882cf0022275c0d38353025e219c1a3863b0c66190c4eb8095068205ac4dd826d06020bcc1098395049609fc8a380470bde0414a328029090a26d20d6c7611a7d05de143858482e719cc32d84050c121a420b8c75d1b55058e1d6838f1056115a097c44513e501e603c807b0615) (ReplayFast.packedGroup 6 0x196410a86bb051214dc09640758ce21844107920a80df019427584e709d2158c0238513012e01bc139867700ea0bdc35d81e10a3e0a2203ac17700e901be04b851309d6139c2b1806509d201bc0c785ad02ee169c0f382f703c1079e17b81e70d7509e62b083a683cf147c643828883c32b741728ac680df079c03785130ac613a41aa946d03c1079e27584e7008e0d6c12081c480df025c8ef92c700de144c2b184e709d24e140f383a10902078635d93b70eb64af4096409780ca144c36284eb09ce011c2b184e909b200542ac92d508fe17f404b81e10cae079c30b81c508ae05dc20384050c62198c28a815905760d6c19593b70e1245c409983870742009c13c829b062e2ba45a4837915f62c2c12485bb0ca226a218bc6e30e2a226c44a91d12202341418b8ae285770aa4096875b0d75078600a84e709d24e1204bc47f0ab2005427584e7008e13a415d92bd0a1e4b4c8b0846b0a1a1a84354932725820e843228097046a135c0f080fd0051144e27584e7008e158c2748b4515ca2d342dd86650a262bdc29185590a4e0aec95e888d0a1e2c1c55c9161065605641ea829f167e2a0c32689b88a4f13a42898dd31695148e274851315ee019428f8b2e8a2713a427584e7008e019496a8b2f0a420f2c5a543798ac62d3a050caf907ee2bea032c0650ac62c6a032c4e9162e144c53c92bd00ca13a458b86e309b22ab40e5837915b20cb4959829f0ffa506c0508b1286f3041c1a189df06b501962748b1709d6139c1bc8ac306f60a1c03294210686144e3ad8b1886f3072c2b284e7020e0de456c834f06d202cc2564365865a291200ac01506c9115e00a84568953005425442bf802a0afa1f2c01507c9101e00a84068137005404d4069802a01a2097c015025d142600a898485e300541784507802a23da27cc0150d31071600a81c489e7005431340af802a02ba278c01510c5138e00a857e811b005404644d3802a1692256c01516f50ab600a82ac831300540c4441b802a26320e6c01503990fd600a88d883cf00540f343f3802a38a217ac0150fc1098600a8f2283d3005431b41bd802a2bba0d9c01511a506c600a88ca831f005434a4177802a1ada035c01500d505b600a88b4811f00548c7407d802a227a033c0151131019600a888480c700544324061802a217a024c01510b5011e00a8858808b00548ae4029802a00a2021c01500f9006600a81e8802f3a040478756802b00540e58018802b005c00a873902da06f200cc01900ca00441f9943e803301940218045049606c200bd2cd0eae0054032853508350056032838500ce05b400a91bd00ca01140088dcd0ad2066c0bb401580ca018400a80a30086019c247894500920064536801116ae0d0451782f313220d4400b84ad158a1474094401780ca018c02380171faa42dc0c78115208905b6130806480cf0194024806702da472c2f089b3128a0fd427982f509a626420b6c4f1002e005427981b302da54ec53682f309c506ce03289a50366072c1a244f380220192278c38500c9138e4c889b3023a2992269c9b30f022972239c83508e512b64a28a5d0402264204ec54d08f612b2033c047008653ea032c09d11ea005c00a84e300ce0fdc8e5806511f223c44d2816d0abe134a033d43f00cb0184033806300ca138c04e88f507ee472c2f282f3117e23e4464804700860d641aa827f22720da4471834f283622e2271c09d109623d2269c75f11bd027604e88f9121a072ca1f84f10aca159c2af88d711a2236c26984e305f623c2269c09d11f2012427984d311d113ce462809d11f2207c45e852504e62332278c8df013a1d7447c44e3813a1d6c47c44d38bc21d6c478409d8ce63a048e7809c86770cec85244cf80220da2265c7610993004455c44c58ce210321b2c3e5222d0b362eb8365059912860ba8e7888bb03d409a941108b9043e4c9810e891b0eb44bc448b888218ba244c2d32199121694d92488907245c51244678276492a0bfc08302fe1e2a232c143077a162c7ad445d896a0b5a22cc0c3165628821e7c3cf04b910de21b862e88af19dc35b88850d2108de22b82370c3a187c391846908b207142db4459802a018405143298cb619d419485e288af08dc30986f287032b445a78b251612207c5a34237846e07344c084690a220cfc031806500ce48d211bc98108d2144419f85b709e613c411b8065246908de4c084690b6e13c4288833f0cb6104406f885f046e4ffc1c080212171114e24a84e2889703c4170811e814b020401d80c9005602947ad405384da014a19cc6830cfa42720c0c339030111163b08bec82d30c940b4841681f303e494685dc886703b424c810e88631094509441b8aee017a20bc4171ba210668e4805e882f1d2420c873916a6105c1828c668833373c20b92bd18cd105e15e80111621105615e8010868b023c1a243cba1fa11a46df86db0de6513c349867127620f2c010862100e6028a206c6590e6243f46df86db06521bca203c6b712010fde20694b523960fdc8ed840687ef10348bc83f6881b19cc8e5840d239e07f2206d179081a048c969440da396103458b8517082754ec597440da96a1034561953b0a2e2b1a206c2e505424af45568a6f22c20cac53c8b130bfe1a02203cb45159a0b9458a436986d22a8c2028a990eba1d7c2038aa086d3))))) (q (q (q (ReplayFast.packedGroup 6 0x37c7a48ee31d0a397c2d0818303df09bc48d411383763a9401681431e7a0bac789803f009e3d3416d804d0b7e16ec10387cd03de08e411f8f2704b63d241dc81130ef5096e1e380e7007108fe0f7823905b616fc2dd82eb1e26081c3e287b103763a9401681431e7a00fc0278f4d009a50347a483c7028e00e477180e10fde397a0f7c2db0b7e16ec1758f13040e1f1c3df81431e7a05240278f4d0b723bf450d81ef07720ef47a48f5702da0904793899f04b6397a105c7bf1e0216e49f593ab1cbe0fc400341ef85b616fc2dd82eb1e26081c2dc81bb0f9e21443e68ea5005a050c79e8149007e013c7a6804d0ef602fc1f98f570e26180a0ddc2eb1e260b6c2df85bb0b7203d47e6928d057a3bf4111925c8287050c0d9d3551d49050e0278f4d076a3ce40a482eb1e260b6c02685bf0b7a16ec24b813b1022202440987cd102a1e7c103820b044e0894133826f1eae3c9c742823f078a068c7a18ed3071e498420e91811cbd05061da813b8b7a16e424b83748227034406381131dc5013e02782eb1e25013e0278e490446089c09d8efd1eae1c2425a84bf05d20c7c1e882c88277089c09bd3af1ead013e0278ea5005a052c16d804d0b7e16ec1758f13007e081c3e287b1026e3b8c099813b1d0a030c3b783a909ee15f4026813f830e288209dc133026e3b8c16d85bf0b760bac78982070f8a1ec40278ea5029601340d18ed302de06a47a981391e920f3427b857d037504e60688a2c826f0b6c2df85bb05d63c4c10387c7007e013c752802d0b7a065c76980ef03de1d9a02cc5bd0b76127425f8f4307620e4202bc225044e3c9c0f48f5680a3052c2de85b906ea26c421383a9076e3d247a18f570b5a039425f81b324fd013e72482ef048501362df85bb00ae0134771813f02763a9475f804f05b60bac7e68f1324b60a2a027c04d1dc604ec75f813f1d4a050c7a681371c921172026c04d032e3afc09c93491d490136769804f009a16fc2de80591d4a050409c80ef1e9a3afc02882ed10da1d940f7c08502270674742405182723afc077811300a2013c02680570b7e16f42dc82bd033a3ce474280850ece1db43c787c126c24ddc0f582671e2608bc77e413d8b7616e430040598226016472485bd0b760aec40b813d1d7e27447e6849d02d60b2c1c882cf1e8504f6027804d00b2015c09b85bf0b7a16e409e80f11e9a0c5c14587bd0f861d94409808501063a1472f80d724660fc41b98f3d07923c2c0f78042862f0aec43782ed8226016402b85bb0b724edc3008f568577015c3df8ecf051716fc2dc828a8227015c2df85bb0b720b6c0898f4d028204f47528ebf05d63c4c10387c70f7e3f34145c2bd05a60aea089c28b1d7e04e475282db1c92044c78982b585da090a089c04f009a015c2df85bd0b76081c3e387c90f22044c74281991da603c43b3807f01064eb472f41138f7e04e475280570b7e16e415a808501023b4c72f811320b60af415dc1eb1df90ad602893771e710a2e16d805100ae16fc2dd8197033a3b4c79c8e85010a0bac78982070f2a4dda0fcc417051607e4249428b80be15b48d9841720aa0a2a158c01505690aa60e580150b610a6e2b281cb0b610a2e0fc8b3a8503140c0ba8b2884f312540c8926c849b2d0c04b8b3283fb09343b081fc849b0c9428d84128123024413c8b1f049a2c8a048c0911d022c9a13cc091259a2c9a048cadb01222c943ad8b230eba2c7c11b8aed16190246048865923964af45918aaf0ebe2c7c79b87dd051617f453d855b22c22c82048d2bd155e02448e58b2281232bfc3a4809106d20c3432c8bc7095227a2098c66b0261024659391cb164627a41868b2723962c8c5e383e9083a099c048854106ca29ea048c1cb2396157c2878f650b660244890415f82be026a126c75f0ec22c9c1fb8b2483c336b43b08dae812f00440f08097239614845a74097849a2ba455e81e1012e2a1c28087d30b92145c33c84c5056225f2126c01110962d3c29081e0849304cc704421587be0f843b2409783c2147c04b41e7848e0a7c33783190ffe261c24c90fa83c3004458d41c58686472c126920127a6464c1ad8c23050100ce2678033257a2fc2019c1c5088a15f401981e117e24b4c0b584ce83c307143b0875b17da158c5f941c597de3a045f981c517da07843ae8bf083c3472c5f741c58afa0714019c03306d107161ff8bee831f15942d8412985a213b4277872300324bfc0c74107a562004204bc01115f501c6008818c801b003495e8096801b35540838d5300e24b340064107801a0ffc2be812915d500366aa800d082e1d747408d56812f00445754075801e19c42798073080d003e338846f001d01c63ad8d5680c3073434985b705320a5c030406f8962142410940658ad216c200ac4eb09ce011c032801500de072c0838071276e29f40c7406f887a0052032c84b002b01bc27584e7008e19c46df80650c2210bc00a86590ea1019627584e7008e01bc3388dbf0ac601942748177073a025c0e2853700ea04b20e2cafb0eb62be203ac06509d6139c023806f03ee19c40bb839d0d2617f42038649038a01d420285630a6e2b9c5a78b41150a1cbc124866d069e16e478189b710ae2aec43a8cb505520f5c13c8b00812f2bdc29b8b4a80eb13ac273804700de19c46df856300ca13a403a845702ee) (ReplayFast.packedGroup 6 0x8e40480011d7e00f42df85bd01e21d9404280831d0a43b472f400380023afc01e85bf0b7a066c0d08ed31d0a03c40a14001800600044b78ea48003000c0cb8ed300023cf401885bf0b7a03bc0ce8e85007602143b2880902823d3424c80508007000479e80310b7e16f477180231d4a000c7a981a9034a3a14769803b01860214077816f0eca1ec44d04023809e392407a89d100063d4c0d784c305ad000e00185911dc5000e02780371da6008c75289d1004a12740018f42804700dc76981a31d0a000479e80231e9a0ed4771804d0276202c3d9813e806f000479e80231e9a0ed477180371d4a125c09d9281251d00de0008f3d00463d341da804f0b7a16ec2dc89d1093a00947a182af102e202c017c49106e9009602789d11c923f340b582cb059d008e0a5804f005e26747698ee313a23a940b7813501d6008c01280011e7a00c402680371e8646e41e1841d08b23a149e080b501763d2402183b301a208847ad803f225a3c4a01bc04d0b721264087402f82963b8c0008f3d0b76127425d84c1097e3d4c7a183ab055e201c3c8884f00063b4c0178e851e7200dc3a68556806f3ce47698f430b7610847a488e1192217cca7285030e9a386a017c0c308bd000e0008f3d075616ec15788071dc601340d191f51d09000601c8f2700023d24069804d000600bc0cb81a3034a3b8c7428f391ea606141368b9721fd00be0018f4d00723c9c0008f4901a60134769802f1ea6067c0d48ee31d0a3ce42d08b970ee100be76980011e92000c7a683b90b0e00bc7a18037033a3a1421285ed05a900de769802f1e8600047a480031e9a161c29f8039009e3b8c2d78361077e3d241dc8f2701a6013479c8189037e1ed441f81c1093a18bca8383a3128500be0008f4900063d342c3853f077200e479380d3009a16f4a03842109462054242883d1d0a07040ce85ae800700bc7698003036500be0008f4900723c9c02785bd034a03f438581a31ea64c5479c849d1d0a3d0c13693a50f2e00da001c02d005e3b8c1e4814b00723c9c0008f4901a601340b78041000602140418e851cbe26ac11091c3075a10a47a1404181de00bc771816f005a0f240a580011e92013c02685bf0b7a014c74281a91ea604e43d88765008200fc7a18f13237210a405a89ae80a705bc01c8f27009a014c79c402f80023d2401c8f27009e16fc2de85bb032e067c0ce8ed31e723d4c742897704da00ec0428f4321fe4c543c780eb01ea1d9c0168ea4800300e479383c700023b8c0a3819704420314769400180023d340a583c7005e15f427b80011e9a12ec2c88f52805f06cc0178f43008200e479380cf00023d340a5804f009a00b40c381b90f6220543e2937d1ea6016409a899d01120094769837d0106397a02cc14b0b7a16ec24e805907220e4c7ab805b0856039c7428f13046a2382017c0011e9a052c25f866880030f1c03b802f0001006e2de85bb075e006a017c02d00563a9472f814501c2010a000c0011eae0ef401c8f27045a01dc0898ee3019e0f1c02681eb1e860d842638f530b1600bc24e812b0086038406d8e5f1d0a09dc01d88410ef2119405287bf02c500be027804d13a24f047528e85030e35ba000c1131dc600e4793804f1c9202b40008f1302923d0c01781eb04523bf40eb828f11fe076a017ce490b7600b401786d103763a9477e85ef004e0b340fa41eb8082033c027804d0b7a16ec3bf876f0f6e20541c8849d13a23a940eec187134106ee017802b1dfa269c72f414986c210e420481488003089400040ad80723c9c0898ee3019e013c0268e4900b60ebc7a18361098e10e42048f530b16052478980ad01cd058e008828b1d4905269da85f103ba0d9c16240e78b7e16ec0b1407780723c9c0898ee3019e01342df85bb00e601dc11080e71eae0f3c7898001075e3d0c1b084c70291058e10282691e71039e11083bd01ce0006067804d0b7e16ec0008e85035205267a98f390b1609a410280ad8f9606fa000c03f0b7e16ec13582050f8a1f243b78791000202b20a1c0850ec9044e1e38147032e3b4c11080391e4e03162df85bb033a3ce474280c504da4d843c887c9040a039e1198f12807300e411e825a814b0134229408f81ce13c2044c5bf0b7a04d407587650f6206e201cc149047a023c1f9803913463d5c1e48f4301120d647714089847a00e41d4804f0b7e16f42dd85b901123a944e8849d1f9a0e4415e82d3102e3bf43df822b03d502267a68f490b42034411e8039075216f42dd80891d0a108c0b140899e9a3d242d080d1036a06a40d18f530b5e3b4c251816f0111023e7a4804d01c6036406f8ee31d0a397c04081431e9a0ee4089808f1d4a060c05241438292013c724814308ba3a920a1c0810292013c0268e490b7a16ec0c186291ea6069425d8ed3026a25dc0128f431a424c4c245929c811f016c06f8e5f01b23a1404080e31dc602fc11e81491e92013c2d0808f1e26044c75284311ea6050c18582911e72085c8ee91db00464c1c4a189890269050e15e81a5261a3b4a089c04f1c9216f42dd89d1093a3f340b582cb059e3d0c1c8879726e9023e1118efd011e3a9407a928c811f037c72f80d91d0a038c771804d030607bc79c404f809a013c7a682eb1e26052479c81431e7a06ec75281130442089c1128f571e4e023c0b680e301b2)) (q (ReplayFast.packedGroup 6 0x3cf40178f4d07923d240008ebf007a01342df85bd02aa001c76980f10072397c01580cd01061d9c3b28785009e3a1406b8043044200ec3bc8ea5075a00c49d9404f80023afc0788050807716f42df80011d7e001c76980f10072397c015803d01061d9c7a480cd00063cf40178f4d0792013403982210ef206f41dd8f56807300bc7a6815501ba00e49fa8ea48073000c79e802f1e9a0f24130937300063cf40178f4d079209840038ed302aa103c01c803b0b5225b427f92d90b96002a01dc17b00063cf40178f4d07923d240008ebf009a3d4c281887f007620043d58f431d0a20141b0930f0aaa10749ce9181213a12cc25e83390c16083c2fa403982aa000c79e83c900023afc24e896d09f616a47a984ab1e864c3c6219366800f000c79e802f1e9a0f240008ebf000e12744b685a91ea612ac7a1862f03321132003c0011d7e4d2475280ed005a00f42df85bd10fe1e8c3d38767000e013c72f80810071013e0018f3d005e3d349a48ea5005a0f247a480011d7e00f402682610332088474280c70efd001e0018f3d00023afc7a4802f1e9a4d24752803b1e864eac1f8836110fe1e8c78087a90f8216e41dd8f5703d2498c7938efd000e4a7c72f403b8b7a16ec51b403983323a12018c3f127563d0a017c02f1dc63d2401c8ea500023afc01880f1007500c67a4802f1dc60ee40018f3d00023afc0278e85006201b43d38819006e3d0c9879139088d00c60008ebf094a00c47a9404f9e9200bc77180391d4a053402780510056397c06e93f480a3031c0018f3d00023afc01e804d0b7e16f43b380410f46107421181211e861274317404f80723a94042803ba6923b4a01cc0031e7a000475f803d005a03b401c8f530076127425380311e863a1431780c7083a0104042819b1da501062df85bd1c6100ee0008ebf077221fc3d588430b26029201cc0011d7e03b41dc80031e7a16f42dd84a50b0e21fc27280b70f4e3d0c9d5881b07e2441c74287131e163d5a017cf4901a216840178ea5092a000475f80ed22c900c60018f3d00023afc24e84a726c63d0a017cf49036a136401785af005e168406883b900063cf40008ebf009a00c40dc87b1102a00dc7a193ab07e21ee420e85650c5d00de2de85bb094e0e42018c18b02ea397c769907d02d608ec12a402f8b4203441dc8417243e0c9409380031e7a000475f8e49093a129c7a183bf06c24c3c62192592712177c2ec80f8800716f42dc800300623d341da802e8063000c2de85b900723a94018849906e900c601b80011d7e00e475280ed000616f42dc80310afa12649f7805506e900c601d8f49079a00c40008ebf007a01342dc815700d213fc793870d0e46033c7ab83b70a6100ee01c8ea5000616f42dc8499136100e600180310b7a16e401c8f57076e0dcc1f8803b1dc601047a483fd0392397a020c0011d7e00f402685bb0b7201a4793822d019e01744288600807716e42de800300723d5c1db837307e2279c2008e5e80730544724803b1e8600e47a4824302da3c9c02685bb131e1c5c24e9413146215f42d688151dc61ec406781be807300ec7a185b90b7a000c01c837307e2054472483fd1cbe4994769923304863a141c6898e807705447249269048500e602d83b307563d240118f42806f00e47714023804625d4742402382a205b479383d1037a16fc2dd80e11cbe008c789826b07d60812011c0e11cbe000475f804d08c617c49fd89bd004e12749da844905b6099c51c812480072024405878d0f66000c7718023075201541d983b707563d247ab8f43006e3c9c0ee8ea5037a036c0708e851cbe1cfc9d0826704d6107478993fb004e112201bc023076e3d5c1d986891e91008e0018ee300463d3401b80cf01a23c9c0348f48806f00dc75280311026008c7a680011d7e00f40268e4900ba00ec7938225045a08a47898f571dfa1c8c41782d3056a224a01dc0011d7e00f402688130062017411080231e9a00dc752815100063b8c40487a1102a202c17a8f4900763a1406c8933119e0f447a18f5727a2311c1158f531e263bf40d3827d045e3b4c16d84668077008c7a680371d4a05440018ee3101a1e244048815006200fc7a1803b01be397c12b93691da500fe2de85bb08460e3a01bc0031dc6204c3cf80011d7e01340c38432804b08b409b402380063b8c409879f00023afc02680231d4a03b40888497082a064a011c14f0062202440980031dc6008c9328ed280471e840008ebf007a01342df85bd144a03c448f849d094e047c3b28f531e860b6c03f808501063a1472f844301aa02f479c844b1e2609f48308f271eae033c116805c800700c401280031e9a125c752814d24ca008c76940038072204c404803100023afc01e804d0b7e16f400180bf01c6035c06e805d1e4e3a1472f8057045202047898efd0eca12240768ea4800700dc7a481550072202440a803100023afc01d8f4327a2000c7a9403b9026000475f803d009a0f0c467822100ba034c0358f26806f0554408803910e216ec2dc80e5079a16b402184ff04421c34301803680730ecc1db8f49006f14247ab402590261e7c0008ebf004a3a949368415143d009640487a10062000475f803d009a16fc2de814d252603ac07b87651da6021474280d70006048408f8f531e7212ac17084a51e863c4c7a68233119d) (q (ReplayFast.packedGroup 6 0xb7407981d3054e126c3ce810c80bb016455d86590abe0c6a029c05915764f6426483e70cc24b4c029811880b7016455d803f00aa1d7c55e405980aa2af40278057955a1ce463e8055157a08dc3ad84c880ab015433991cf03f101561fb8abb1d02132a029c05500a62aea02ac70d07ce0fdc55e875f03f20cfc9f983ca80a71a9c3ad8abd18d21d840fc405195761d740fc823718f9013e3ae81f8809b1d741ff81f8808b0b4437d84d1032e16c418280110b0207e2020c6fb08fe15b400c804102521342020c19706b500fe8e584c8807b42ec861826b20250066740801880771cbc1bf403986ae113a01bc5750731006614b829906ae00e403182990032187401c82710a220c241a980370642465c35486b10d7a040c2718925013500de01c829900320c241a9803705f60a4c1ab803d007602a430e8271052a0c748c0808d0e361c8407f93f3035500f61848305052a045c17f808c80770a6400c861d060a0d4c01b82fb0526472c1ab808d009627841e4818103f219048748a3d072e1d744d68b4080730c241a98037052e0d5c0bb82f5011900de14b829923960d5c1ff83050df60bc41a980190612187427193db0d5200dc26983c70782186c7e6804b03f228f401c8181099a0c8a01ccb8b0eba2c6201bc6fb05320a5c178830909c61aa400c861d06a60c141ff91cb06ae09c41908011030210d40fc40318cb61042017c761159d00b6312801102a500ae008802594d607e2011c1e10ebe05c2010c3fb0eba06b200dc10519ae181466c4007a57a4d02002c1731c85000e2c181f8800300147a6802d00023afc00d8ea501da00ac00380031e7a00f42df85bd00da1e8c3b3802100fe4e6c72f4021800a3d340008ebf00363a943cd8278800b009400d8ea5000e008c77181870042397c06480051e86000475f804d0afa169c0dc8f530f6212ac508402580363a940118ee3030e16740fc402380463a140028f430042397c0008ebf009a066476981a102fe3d4a011c5bd0b7e000475f801b1d4a03b4015803d0042397c04087670f461d940028f43000e0134011887f093a0e241fc8025005d008e0008ebf00363a94076802b007a00840118e5e800b008472f80011d7e006c75280ed0056000c79e803d0b7e16f41b08031273a12740028e8501023c42002c03700063cf41b080211cbe001c25b8f5300624e7424e87ad07e2001201bc0211cbe001c0018f3d0062392406580c10f5a3c9c742840301260bf2002c01b1d4a06440008ebf009a21fc00287a3043e3c0477193b303323b4a018c0011d7e006c75280ed0056001c01e841d08763a14011c0c101020102010c0031e7a001c1be8021000e000c9cd8f3c8037000c79e8007078e006c0a880231cbe102c07093730085008e00d8007004600be0348f268047008c0018f3d0036001c724802f1eae0ec47a19381048500be0018f3d003605440158007078e000475f803d0b7e16f40de80db1d0a020401787910ed203ac08a402f800e036c742873f04da3ce2011c02f003600ac0018f3d000e0f1c0008ebf007a01342de85bb006220543c680371e4e032c3bd887100723d5c0de80db1d0a008c9d08f4308560e447a9849d0b4e248201cc02f027900de00d8069000d00c6017801b0056001c0018f3d00023afc01e804d0b7616e4436876f0192032c7718f270b5a07a45298f570e1a180a017c0031e7a006c0a8800704420bd4793822d04523d5c77e85d7083d006e7a6802f0036397a017c02d000e000c79e80011d7e102c9f589e70a163d0c7718ed3075e120c01b401b80363bf41698ece8037000c79e8007078e006c114808f1e4d006e00d85971dc64d240178ed2803700b4026801b1eae0ef40188841277d00c601580031e7a001c1e380011d7e00f4026877f125202fc2788f26803700b401580031e7a001c1e380011d7e00f4026814f0a1206f40b68ee3017e3c9c0c5801b03723d0c10587b2805f00b401580011d7e00f42df85bd01e2020c3b387a300d900b624e800700063cf40008ebf094a129c7a984371e8500ae0018f3d000e00b4752802b1cbe03841e382090089001e0018f3d1c9216ec0178f4d0792001c01686d11d4a054412186f90e0a13ea003cf49000e3b8c068802f1e9a000c79e80011d7e01342de80391cbe00fc7a9858f00623a94076818303721ec43db88150f42206c4bd93331e8612740274031807600c201fc03f034e00c201ccf49000e3b8c01880031e7a00fc2cd802f1e9a4da4752818700023afc07680d1009a278c3d887b70f42206c999849d00723d0c027c62f275610741f88455026d00fe01880071dc63d240008ebf1d0a00ec75280ed00a2020472f818700023afc07680071dc63a147a480031e7a00bc7a683c9009a39244f187b10f6620543d0879b2666043424e82bd007e3d0c317804f089a159c27a403f875a00fa027c62f114e4eac9878c4324b2113422081f1081e42c4198403b805e4da47a640319e92000475f8ed301e200c4742808500a100c60038ee300023afc7698f4901a2000c79e80310106397c0ba859b0942127401c8f4326c618bc7a994910b660a0201ccf49000e3b8c02680d100063cf40178f4d0792000475f803d091a08840ab89aa8063001c77180011d7e03c401e85bf0b7a1d9c3d98175000e3b8c0008ebf1e9203440db40078006) (ReplayFast.packedGroup 6 0x1324195802b07ee2c5c5418ae5165e2d3492686d308f20a7c123802d02b2001c0fc90fd03961b6c59f85b90c9e1f4456782f928da3d941f485670fc604c458340078056009c8e58b2f003a212c57292b109920cac1fb8b4d005a0564003803701d200cc13a40378a8a2914a8f83688067000c124402d95ca2a0c58b90fd0db6079c59f402b820e0072013c01d1096472c95884c90cc2426c87e83e706561a9c36d910f02b200440918a83167e091c14f83190ffe261c3ea90fb2552084200ec01d2396212c1c28ae4803b0e1401392bd23960e1458b801d09920a7c1969161167e0dbc4a9401da3962bdc20a801c804f472c541401da57a1322003d1cb000e212c5724007a396001c58383f7169a19ac58b88ef11d64af4264829f003a2bdc84d90fd06561a9c36d910f15062cfc0ac82470b72079432783190cde26e43ff810907ba261c3ea80510b9e43ec4b283770f120edc116877c803b472c2958b16800f472c5704003800e15b4019801d000e15b48e483550006072c1ab81c30a0a00aa00ec041000f000c0e380070df60fd418382f100720e92003c01d2392072c1ab81c3038e001c01582f3005a477401381a1006500b664486710086097450384730d25001e00e8355239200dc00181cb06ae070c0e39139257a1d1400391670022012c26d812302d209340d0875f004e2a0c59f802d283500761aa91c9006e00748e4835503960bcc8d19127005500de0e5884b00ce00aa00ed1c9039600740b4875f0eba00dc2368a6a806f4af40088ad706f500768e486bb002200740cd8032803b072c8e486bb00220d5c0e392bd003900ce180800306ae046c283402784fe01844cc401d893e10fa001c1cb06ae065c0ce803d004e09fc00e8133006600dc8e48003002237341a383050add00de019801d026606741ab802704fe00f40cb819f039601743ab83e3041a00dc2a1405d832e00446e6801d026606741ab802704fe00f40e5830523924af42b74033803a04cc0ce8357004e09fc01e8197033e072c0e3805d06d200440b58dcd0066018c18291c90ade43cc10d80a906660964169823080c7065c0ce8357004e09fc0cf803d00ba0da40088dcd003a04cc0e58347060a47242b7401d8396017c0ce8357004e09fc01e8197033e0074034806306d201ac036818d041a02442a4835515d20c3c045406d833e49f2031c063003901ae540906f04de4002034c01d033a0d5c013827f007a067c02e836900c70bcc008401d833a0d5c013827f007a065c0cf81c3038e018c02e8369026a00744e880a304bd018e0e181350202072c01e8197033e018c008874d0eae01a45934063832e072c0ce8357004e00f40cf8063060a1d5c6e6816b00be09fc03586ce80c7065c6e681c3026a04040e5819d06ae009c01e819f038e0d1c036921100c501b63ab827f0add009e1aa802680d3004403481f880c30f3c26a402785d6018449c822f0466174c10b8027003e4d5415640618386071c030883280d301c42a4854724ae2c2a030c19d06ae01ec03680b0807b00f40348011038e01841aa819d06020bcc1ab935503be01b60378c8904c6501201ec0690022071c0308305032e05ac1aa819d033e072c1ab935502d21d5c13f8745090e00f41418a4f0b1205e2035c745040501a60348369033a0d5c0e381c3033e072c0fc806b0b0600f2035c23310660bac10e8c89280901a60e581f9033a067c1ab81c3038e442413f9317046620cc175806900d60c14535406b80f20fd44c54069a3964864185406380c6495c2f1878680c703ec04a851480b7018c66f805b00d21d74670406980c6337c02d8e810ec2337202dccd100b6092c565405b99a2016c02b8cdc80b71d5c670805b00c74af40088aca80b71d6c66f404780b6011c258907e80b7016c0a792652409016e155816b05b20cf4181812f03b1011e031804700b60afc046806786ae01bc83f406186060182031cc9111160c0497f86af0c8a0c0c021836b02bd011e83f825304a2019c322815f06d60c0c02380e500c30c04021405d932e402c134900e808f094c12880670c8a057c1b58303008e0d6a02dd20526d241fc31d9307079a0aac0b582d902ae01a411c804302ee23840f980e5273e13f425c807c809700440074045950241ca018c353008a0a5c1ab804b02a2011c17a83c907a2144402d803128a1016e022835700964da40ca404580320d5c022824b039d011600c83570b6216040b440418ada425423f856d008a010202bc1cd07fe0c24183805702ee4ebc2db4059a93e2d3a02bc30902ee018202ac7611d022a0a029c32928b501461bb809f04c900fe3b08b2e801f2ab40288053154e015455e800f156200fc555855107b61cac2908c4b157608dc2069161099219dc55a86e306d224644568d0314e1014e4258059157500fe33a800f1562016c0fc805715761034554851f1559003e02a8abd007e1d6c0078abb03a2014602a8abd0ff600fe264803f23962aea01fc055157a132439c80511559003e02c8abb007e015455e87fb00b22aec0298aa90cb2015455e92d30d421b0436d8aad156a01741f6800f00c62a9c08e82b11549018e02c828d1575003e1b7864d0b72015455e86e315560f54335872b155e154c23b84dd1ab62adc007839f27ca17f4781885710ba229441688750f7620c474584af0622)))) (q (q (ReplayFast.packedGroup 6 0x18400086bb000201845438085003a0184569803f048e003458d803b00b21ff4a47885507ce2e8a00ec00100c201da000c061000207e402980888003014c23a86ed00c200fc022845108d20074335855300da1d6c10c8a8315ee0cd400087ff115a335403f8ace80030f5401f8a83048e1cbc3ea945928e616e40008b45167e01440b5911080db154c33586ed00c200fc397806701020154123807f0caa0f54456882528b251cc21685b900ba0e1c02486710e0e2242022c06108ea1bb401f872f008a0074335855300da019c0408055048e19541ea807f115a5164a3985b900ba4b44024407f807e24641b48c4d05e60142036c75b15ee14dc58b40458e5e09cc1b487f1069e19b4022875b11de23ac5418b07066a194c74584e111524404a71831307b6021c1ec82a505461dac3d7815c808b09cc1b4834f0dda019c02d806b0aa63a2c45688ab106e01b403487352942249c0238045065e1374053867100b901b639783db1a0601240e592d10b6e017426c838b01390186339805300c2473c0fe4061aa36016c8ed805d0716199c96681f90a8e014ca9d806b00d2137c23d87db0a32225c22886dd00a9014e02b805300c200fc182800f0bd60124740800d05f601941a6941b00cd0186740800d05f6019437781f9007e0da4182800f00c202442a4807f1489018602080690a2e011a00bc01706d1014e02b80531d0201da029c057009d00fe029803f00ae07e202fc015031d014e572803f03f201843ad92cd15d100fe0298ae5007e3a0457440538ec2018201fc75d00c100ce02c8b1a805f2c8c0558284805732440178755006600bc33f87030dee1c042b4920d0056072c4498a3a80672f44017d53b0dee00e40088419005e00fc0178039002201a2017c6f70072004420c851b00d6106401c8011005e146c396805f0dfe1ccc036805d0d8e0a7428c803300aa014c02d402f8dee00e400884190e0600bc38180390022019202fc08f0e024b3402f408f8dee00e4008808f0e021d84591408f8e0200e4008806280772b4c1508b1b08ee003436587e90076524c2dc8b49168617e40f182c1060a003a046c0190176221c3068998811700649cf404387a2055c02140098e6a15b400440258abe06c2003c00700490016003800480b3001c02c4089800e29aa042c0070dc9008600380208047001c0114083800e0e02040c007025901fe0038180806b001c01a407d800e1b6203dc0070729006e003801a80f3001c16f4077800e2952005c007001501ce00387d280e3001c3c3406f800e1d42036c007157501ae0038b4a80d3001c5984067800e2a12032c00715a1018e0038b2480c3001c573405d800e2d1a02dc007161101560038af880a3001c1a44049800e2d02014c049056e02bc8d383ed07de0ae4014404b81b623842714047800e2c62022cb95096100e61a08046802f15f401c803d00960144022834b0e961ffc8e881fd2a3647243b0857d2a76476c00b815b1bd6042c6cf40178eae005c0e7819b20e90116025803d00721d842be8267159e00c4a9d87571996005c8ed835b02b647740d0819b00d60112028c03d066e0cd402a404b9d0200f601e87610eba38f201ec019009619c430688350079012e182875d0072012c00880510f022b4a028c75d060a00445a4404b861a0c148b1403d8eba38ea01cc75d0ec214d417d94b5169900de336824503ca193c2dc872b053a1bbc1a8874f0a2e22b445588b1130e23b443987f30eb217447ef90fb06be0b9c23e83b706e2202410a81ff03a900ce23d86e70b7645d41c14007a57a001a00ec01d160d00b64728b44803b2c2c3ad801d161100360068b4e8057072c03240278ab24b5423f8003041a0ffc2d884eb002a0f9400892d702ca05840138705097a00ac1b1902a8057106c0f6830102ee299a013c559000616c400a801107ca05ac19382c706b5001e008801d004e0da4003800d0dc64af4007884b0056426c79290fd065614fc52281228057007442592bd001e009c1b48007001a1b8c3a4873125a629bc0298123065629140158542803b009c1b4801d001a4af40078a7510962b541a7941b22c22bca013c007001a1fec00e800d239619641398293038a12a4144401d800e0034371873125a61a9c354816b001e196400e802d109629bc091832b004e29141b482c30abe00da013c007001a4b4c00e802d1096048c08e8a6f0656009c32c816b001e1b6c35486a70e6214fc287831b02b20f4c0198369058600de0e584a90b62055c19d4033869e22043ff845b160a016c27082b1164100b65378007001a4b4c4258123023a009c00e865902d6003c371874923960cac0158a4506d212a41bd851f158d00ae29f82a90a81009e00e8659000e4b4c0b5800f001a1b8c79b846110960a4c1ab812306d229bc19587f51489007600387fb001b0e144118b1b22c22d0c006836f10960e144118ae9257a003c14f86590e8e2a1c1958952801b212c013801d07ee0044003950d25620bcc6548cf505ca003200ec02b004e35e432e873924320072015c027020e545c5a140279096009c4118cfd1096041c574402790464af40138011257a025c32c800f16660a7c84d83e7065604645438159048e0c643ff89870faa43ec108836d013209ea013d2bd0e72007600880a0800f00743308747004e007442591cb2562) (ReplayFast.packedGroup 4 0x94031808303f60da200bc001004a1fec0064007804a007a001c05300220bcc0404001800e013c0138003000e000402b81cb0eb600bc5978acf08f6149417b82f915ee05dc32d824f00a216dc03a8b070bfa1364016400180ae005c16d8003000200740e580390a4a2bdc0288469276e16da00bc027002d00763ad800680070074001800700be00a200ec04d000d005e1598007800e4b340fc801d007e000487a8016803b00ac003c0070061002600c8693008a0bec1068167232e469c35486b1060e0c241aa8009009606aa003c027000e010400e8000802b005414d4027804e016401e403380325082008c01100024724019800100a6017c003406f80720042036c24b0689018617d808c80b315f4142405180322602022c0190425010e1208042807b10f400040138dea004c100886b0fee0b8a018c073163500660188019004a001c018835700be000401c803d00320a5c0be83570062017c000803d00320e6c85c804513c250ea022c03106ae017c000843d00dd00f6018835700be000421e85b708d201ba01dc07b007a0082019c003000100a63ad8b38804b47240158000803b059c01440018122018400e8001003f07e417d80888003007403080011636003424e948f006609cc2af82fb03960c5401285b31eca007c9f49120803b)) (q (ReplayFast.packedGroup 3 0x94006801500c6153c07480190bfa002c4498471096216dc8c484d902b21c548a592e6801717f40008007004e01a4004805b07b6072c01c800f004a003400a80630a9e00cc195801900ce010c2db845108de0d74256805d00ca07dc14e86810091002623a800780020094006806703f2001c032801700d60c1400780090cea02e4030808b00d20da40248545006d0026000801700d60094006800700ca1bbc0fc801900b619ac2a5800b0e9e0a1c33b848f016613e4004883500e1002e0008025001a07e402d854b0cd6005c0358007115a20948e8800b003a17845be83870c460152005d4eb00150076000805d00b6) (q (ReplayFast.packedGroup 2 0x1ec01d8671000a14740098f2b00fa54f403c400782d2002c003400d82d2002c00883030602134c003c0090a66001a005c06d0ead00261798010800f00d4014892e800701bc000c0250002000c0008007004e01a4004805100aa147c02340098002001c01380690012016c1ed805700d6072c01c800f0d8e) (ReplayFast.packedGroup 1 0x403780030022072c002400380220014001801104960afc2d94005860a002c00c800d0d2617f43188009003605a401080070cb6178c82886910046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32062 : (runProg 6 (evenMask 217) (s32062,get4 s32062 0) p32062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h92 h95 h96 h106 h120
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32062 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z6920,(R u1 Z4 1)⟩,⟨Z935,(R Z4582 u106 106),Z935,Z935⟩,⟨(R u46 Z1942 46),Z5261,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2689 u56 56),Z5815,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z176 1),Z3823,(R Z7414 u95 95),(R u1 Z176 1)⟩,⟨(R Z1177 u95 95),(R (R Z4762 u78 78) u86 86),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2123 121),Z5394,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2847 117),Z6052,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4130 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R Z4851 u78 78),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2295,Z5534,Z2295,Z2295⟩,⟨(R u121 Z3037 121),Z6364,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u46 Z662 46),Z4342,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R Z1762 u106 106),(R Z5112 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u46 Z2456 46),Z5707,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3357,Z6666,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R Z7059 u95 95),(R u65 Z30 65)⟩,⟨Z970,Z4624,Z970,Z970⟩,⟨Z1982,Z5293,Z1982,Z1982⟩,⟨Z2716,Z5837,Z2716,Z2716⟩⟩,⟨⟨Z251,Z3868,Z7504,Z251⟩,⟨(R u57 Z1248 57),(R Z4782 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2193,Z5424,Z2193,Z2193⟩,⟨(R u121 Z2930 121),Z6118,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4188 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1495 u95 95),(R Z4870 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u46 Z2354 46),Z5561,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u92 Z3094 92),Z6430,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u79 Z740 79),Z4390,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1814,(R (R Z5154 u86 86) u106 106),Z1814,Z1814⟩,⟨Z2472,Z5730,Z2472,Z2472⟩,⟨Z3422,Z6743,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3729,Z7089,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u92 (R u68 Z1016 68) 92),Z4666,(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z2020,Z5333,Z2020,Z2020⟩,⟨(R u117 Z2749 117),Z5862,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3988 u78 78),Z7649,(R u4 Z335 4)⟩,⟨(R Z1310 u28 28),(R Z4801 u78 78),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2225,Z5473,Z2225,Z2225⟩,⟨Z2946,Z6196,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),Z4242,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1527 96),(R Z4892 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2402,Z5586,Z2402,Z2402⟩,⟨(R (R Z3205 u110 110) u128 128),Z6540,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4486,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1851 68),(R Z5173 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5763 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R Z6784 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3784,Z7294,(R u68 Z160 68)⟩,⟨Z1098,Z4708,Z1098,Z1098⟩,⟨(R u120 Z2064 120),Z5371,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u117 Z2787 117),Z5990,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4026 u78 78),Z7810,(R u68 Z373 68)⟩,⟨Z1358,(R Z4820 u78 78),Z1358,Z1358⟩,⟨Z2254,Z5498,Z2254,Z2254⟩,⟨(R Z2998 u106 106),Z6302,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u79 Z638 79),Z4292,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1689 65),(R Z5074 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z5678,Z2432,Z2432⟩,⟨(R u64 Z3276 64),(R Z6576 u95 95),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z859,Z4534,Z859,Z859⟩,⟨(R u53 Z1891 53),Z5206,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2611,(R Z5787 u106 106),Z2611,Z2611⟩,⟨Z3547,Z6842,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z6961,(R u1 Z15 1)⟩,⟨Z942,Z4590,Z942,Z942⟩,⟨Z1962,(R Z5270 u106 106),Z1962,Z1962⟩,⟨Z2694,Z5820,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z202 65),Z3837,Z7450,(R u65 Z202 65)⟩,⟨(R Z1181 u95 95),(R Z4768 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2131 u106 106),Z5398,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u120 Z2904 120),(R Z6066 u95 95),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z456,(R (R Z4150 u86 86) u106 106),Z456,Z456⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z4857 u78 78),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2334,(R Z5543 u106 106),Z2334,Z2334⟩,⟨(R u121 Z3041 121),Z6382,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z666,Z4350,Z666,Z666⟩,⟨Z1770,(R Z5131 u86 86),Z1770,Z1770⟩,⟨(R u64 Z2460 64),(R Z5711 u106 106),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3375,Z6713,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7068,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z4638,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1990,Z5298,Z1990,Z1990⟩,⟨(R u53 Z2736 53),Z5842,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3882,Z7528,(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1265 121),(R Z4787 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2202,Z5448,Z2202,Z2202⟩,⟨(R u121 Z2934 121),Z6132,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4198,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1499 u95 95),(R Z4876 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u46 Z2358 46),Z5566,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6458 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4400,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,(R Z5158 u86 86),Z1818,Z1818⟩,⟨Z2487,Z5737,Z2487,Z2487⟩,⟨Z3428,Z6764,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3738,(R Z7128 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),Z4674,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2026,(R Z5353 u106 106),Z2026,Z2026⟩,⟨Z2753,Z5914,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),(R Z3996 u78 78),Z7743,(R u4 Z345 4)⟩,⟨(R u92 Z1316 92),(R Z4806 u78 78),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2234,Z5481,Z2234,Z2234⟩,⟨(R u57 Z2951 57),Z6214,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4252,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4897 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2407,(R Z5663 u106 106),Z2407,Z2407⟩,⟨Z3211,Z6545,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z793 79),Z4502,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1859 68),(R Z5178 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2560,(R Z5768 u106 106),Z2560,Z2560⟩,⟨Z3501,Z6793,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3791,Z7302,(R u68 Z164 68)⟩,⟨Z1134,Z4728,Z1134,Z1134⟩,⟨(R u120 Z2070 120),(R Z5376 u106 106),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u53 Z2819 53),Z6002,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z384,(R Z4032 u78 78),Z384,Z384⟩,⟨(R u92 Z1370 92),(R Z4825 u78 78),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2274,Z5508,Z2274,Z2274⟩,⟨(R u57 Z3003 57),(R Z6316 u95 95),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z644,Z4306,Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z5085 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2437 79),Z5684,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3321,(R Z6584 u95 95),Z3321,Z3321⟩⟩,⟨⟨Z887,Z4552,Z887,Z887⟩,⟨(R u117 Z1907 117),Z5219,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2635,Z5791,Z2635,Z2635⟩,⟨Z3566,(R Z6851 u95 95),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z6992 u95 95),(R u65 Z22 65)⟩,⟨Z952,Z4598,Z952,Z952⟩,⟨(R Z1971 u110 110),Z5277,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2699 120),Z5825,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z212 65),Z3854,Z7476,(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),(R Z4773 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u46 Z2147 46),Z5406,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R u120 Z2909 120) u128 128),Z6078,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z464,(R Z4166 u86 86),Z464,Z464⟩,⟨Z1458,(R (R Z4861 u78 78) u106 106),Z1458,Z1458⟩,⟨(R Z2345 u110 110),(R Z5548 u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u64 Z3064 64),Z6404,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u46 Z670 46),Z4364,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1789,(R (R Z5138 u86 86) u106 106),Z1789,Z1789⟩,⟨(R u64 Z2464 64),(R Z5716 u106 106),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3385,Z6732,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3713,(R Z7073 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4646,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2002,Z5310,Z2002,Z2002⟩,⟨(R u117 Z2740 117),Z5850,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3886,(R Z7569 u95 95),(R Z306 u15 15)⟩,⟨(R u121 Z1274 121),(R Z4791 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2215,Z5456,Z2215,Z2215⟩,⟨(R u121 Z2938 121),Z6150,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z535,(R Z4214 u106 106),Z535,Z535⟩,⟨Z1507,(R Z4881 u78 78),Z1507,Z1507⟩,⟨(R u46 Z2362 46),Z5571,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6470,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4414,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u4 Z1828 4),(R Z5164 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5753 u106 106),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3469,Z6769,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R Z7137 u95 95),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z4688,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,Z5360,Z2030,Z2030⟩,⟨(R u53 Z2761 53),Z5958,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4008 u78 78),Z7760,(R u4 Z352 4)⟩,⟨(R u92 Z1327 92),(R Z4811 u78 78),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2238,Z5488,Z2238,Z2238⟩,⟨(R u57 Z2955 57),Z6246,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4266,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1571,(R Z5058 u86 86),Z1571,Z1571⟩,⟨Z2415,(R Z5667 u106 106),Z2415,Z2415⟩,⟨(R Z3258 u128 128),Z6552,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4514 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),(R Z5185 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2585,(R Z5773 u106 106),Z2585,Z2585⟩,⟨Z3527,Z6803,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3799,(R Z7323 u95 95),(R u68 Z168 68)⟩,⟨Z1151,(R (R Z4752 u78 78) u86 86),Z1151,Z1151⟩,⟨(R u120 Z2076 120),Z5382,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6020,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4040 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1393 u95 95),(R Z4842 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2285,Z5524,Z2285,Z2285⟩,⟨(R u57 Z3013 57),Z6330,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z654,Z4314,Z654,Z654⟩,⟨Z1734,(R Z5094 u86 86),Z1734,Z1734⟩,⟨(R u79 Z2443 79),Z5690,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3331,Z6618,Z3331,Z3331⟩⟩,⟨⟨(R Z911 u86 86),(R Z4560 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1924,Z5233,Z1924,Z1924⟩,⟨Z2649,Z5796,Z2649,Z2649⟩,⟨Z3574,Z6875,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,Z7054,(R u65 Z26 65)⟩,⟨Z966,Z4616,Z966,Z966⟩,⟨(R Z1975 u110 110),Z5289,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2706,Z5830,Z2706,Z2706⟩⟩,⟨⟨Z228,Z3861,Z7493,Z228⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4777 u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u46 Z2154 46),Z5415,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2926 57),Z6094,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4178 u86 86),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1472,(R (R Z4866 u78 78) u106 106),Z1472,Z1472⟩,⟨(R u46 Z2350 46),Z5552,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u92 Z3087 92),(R Z6416 u95 95),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u79 Z733 79),Z4378,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1802,(R Z5146 u86 86),Z1802,Z1802⟩,⟨(R u64 (R u46 Z2468 46) 64),Z5724,(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,⟨Z3412,Z6736,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3721,Z7082,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u92 (R u68 Z1010 68) 92),Z4654,(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z2009,(R Z5317 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2744 117),Z5855,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z3980 u78 78) u86 86),(R Z7597 u95 95),(R u79 Z322 79)⟩,⟨(R u121 Z1280 121),(R Z4796 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,(R Z5465 u106 106),Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z6184,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4228,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1517,(R Z4886 u78 78),Z1517,Z1517⟩,⟨(R u46 Z2366 46),Z5579,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3158,(R Z6533 u95 95),Z3158,Z3158⟩⟩,⟨⟨(R Z780 u15 15),Z4470,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1836 4),(R Z5169 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5759 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3475,Z6777,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,Z7155,(R u4 Z156 4)⟩,⟨Z1087,Z4701,Z1087,Z1087⟩,⟨(R Z2056 u56 56),Z5364,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5974,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4018 u78 78),(R Z7777 u95 95),(R u68 Z366 68)⟩,⟨Z1339,(R (R Z4816 u78 78) u106 106),Z1339,Z1339⟩,⟨Z2242,Z5493,Z2242,Z2242⟩,⟨(R u121 Z2976 121),Z6286,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z599,Z4282,Z599,Z599⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5067 u86 86),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2428,Z5672,Z2428,Z2428⟩,⟨(R Z3263 u95 95),Z6562,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u65 Z843 65),Z4524,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1883 53),(R Z5192 u86 86),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2605,(R Z5780 u106 106),Z2605,Z2605⟩,⟨Z3538,(R Z6820 u95 95),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3805,Z7359,(R u68 Z172 68)⟩,⟨Z1156,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1156,Z1156⟩,⟨(R u57 Z2089 57),Z5389,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2843 117),Z6036,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4048 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R Z4847 u78 78),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R Z2291 u106 106),Z5529,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3027 121),Z6350,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z658,(R Z4330 u106 106),Z658,Z658⟩,⟨Z1744,(R Z5101 u86 86),Z1744,Z1744⟩,⟨(R u79 Z2447 79),Z5697,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3351,Z6642,Z3351,Z3351⟩⟩,⟨⟨(R Z916 u86 86),(R Z4568 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u46 Z1933 46),Z5256,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2663,Z5802,Z2663,Z2663⟩,⟨Z3589,(R Z6892 u95 95),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z6923 u95 95),(R u1 Z8 1)⟩,⟨Z938,(R Z4584 u106 106),Z938,Z938⟩,⟨Z1951,Z5266,Z1951,Z1951⟩,⟨Z2690,Z5816,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z180 1),Z3830,(R Z7444 u95 95),(R u1 Z180 1)⟩,⟨Z1178,(R (R Z4765 u78 78) u86 86),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z5395,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2848 117),Z6054,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4134 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R Z4852 u78 78),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨(R u46 Z2299 46),Z5535,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3038 121),(R Z6368 u95 95),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z663,Z4344,Z663,Z663⟩,⟨(R Z1763 u106 106),(R Z5113 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 (R u46 Z2457 46) 64),(R Z5708 u106 106),(R u64 (R u46 Z2457 46) 64),(R u64 (R u46 Z2457 46) 64)⟩,⟨Z3359,Z6678,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,Z7063,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4626,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,Z5295,Z1984,Z1984⟩,⟨(R u53 Z2726 53),Z5838,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3875,Z7509,(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1253 57),(R Z4783 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2194,Z5428,Z2194,Z2194⟩,⟨(R u121 Z2931 121),Z6122,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z517,Z4190,Z517,Z517⟩,⟨(R Z1496 u95 95),(R Z4873 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u46 Z2355 46),Z5563,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u92 Z3098 92),Z6432,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u79 Z742 79),Z4394,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,(R (R Z5155 u86 86) u106 106),Z1815,Z1815⟩,⟨(R u64 Z2473 64),Z5731,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3424,Z6745,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3732,Z7090,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4668,Z1023,Z1023⟩,⟨Z2021,Z5334,Z2021,Z2021⟩,⟨(R u117 Z2750 117),Z5866,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3990 u78 78),(R Z7657 u95 95),(R u4 Z339 4)⟩,⟨(R Z1311 u28 28),(R (R Z4803 u78 78) u106 106),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2228,Z5474,Z2228,Z2228⟩,⟨(R u57 Z2948 57),Z6202,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4246,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1530 96),(R Z4893 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2403,(R Z5653 u106 106),Z2403,Z2403⟩,⟨(R Z3206 u128 128),Z6541,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4490,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1853 68),(R Z5175 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5765 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3496,Z6788,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,Z7295,(R u68 Z161 68)⟩,⟨Z1100,Z4722,Z1100,Z1100⟩,⟨(R u120 Z2066 120),(R Z5373 u106 106),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2806,(R Z5993 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),(R Z4028 u78 78),Z7824,(R u68 Z377 68)⟩,⟨(R Z1363 u28 28),(R Z4821 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2264,Z5501,Z2264,Z2264⟩,⟨(R u57 Z3000 57),Z6309,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4294,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1692 65),(R (R Z5078 u86 86) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,Z5679,Z2433,Z2433⟩,⟨(R u64 (R Z3285 u56 56) 64),(R Z6578 u95 95),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨Z864,Z4542,Z864,Z864⟩,⟨(R u117 Z1900 117),Z5207,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2613,(R Z5788 u106 106),Z2613,Z2613⟩,⟨Z3560,Z6843,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z6968,(R u1 Z18 1)⟩,⟨Z943,Z4592,Z943,Z943⟩,⟨Z1963,(R Z5274 u106 106),Z1963,Z1963⟩,⟨Z2696,Z5821,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z206 65),Z3839,(R Z7458 u95 95),(R u65 Z206 65)⟩,⟨Z1182,(R Z4769 u78 78),Z1182,Z1182⟩,⟨Z2140,Z5400,Z2140,Z2140⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z6068 u95 95),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z459,(R Z4154 u86 86),Z459,Z459⟩,⟨(R u92 Z1444 92),(R Z4858 u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2336,(R Z5544 u106 106),Z2336,Z2336⟩,⟨Z3050,Z6384,Z3050,Z3050⟩⟩,⟨⟨(R u46 Z667 46),Z4352,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1782,(R Z5132 u86 86),Z1782,Z1782⟩,⟨Z2461,(R Z5712 u106 106),Z2461,Z2461⟩,⟨Z3380,Z6716,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3691,Z7069,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4640,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1995,Z5301,Z1995,Z1995⟩,⟨(R u117 Z2737 117),Z5844,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3883,Z7540,Z281⟩,⟨(R u121 Z1268 121),(R Z4788 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z5452,Z2207,Z2207⟩,⟨(R u121 Z2935 121),(R Z6133 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4200,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1500,(R Z4877 u78 78),Z1500,Z1500⟩,⟨(R u46 Z2359 46),Z5567,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6460 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4402,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1822 4),(R Z5159 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2489,Z5750,Z2489,Z2489⟩,⟨Z3430,Z6765,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3739,Z7129,(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),Z4676,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2027,Z5355,Z2027,Z2027⟩,⟨(R u53 Z2758 53),Z5927,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4002 u78 78),Z7749,(R u4 Z346 4)⟩,⟨(R u92 Z1317 92),(R Z4807 u78 78),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2235,Z5485,Z2235,Z2235⟩,⟨(R u57 Z2952 57),Z6222,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4254,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1564,(R Z4901 u78 78),Z1564,Z1564⟩,⟨Z2409,(R Z5664 u106 106),Z2409,Z2409⟩,⟨(R u64 Z3219 64),Z6546,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4506,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1860 68),(R Z5180 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2576,(R Z5769 u106 106),Z2576,Z2576⟩,⟨Z3503,Z6796,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3792,Z7304,(R u68 Z165 68)⟩,⟨Z1135,Z4730,Z1135,Z1135⟩,⟨Z2071,(R Z5379 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2820 53),Z6006,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,(R Z4037 u78 78),Z387,Z387⟩,⟨(R u92 Z1375 92),(R (R Z4839 u78 78) u106 106),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2275,Z5521,Z2275,Z2275⟩,⟨(R u57 Z3010 57),Z6318,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z645,Z4308,Z645,Z645⟩,⟨Z1706,(R Z5086 u86 86),Z1706,Z1706⟩,⟨Z2438,Z5685,Z2438,Z2438⟩,⟨Z3323,Z6602,Z3323,Z3323⟩⟩,⟨⟨Z888,(R Z4554 u106 106),Z888,Z888⟩,⟨(R u117 Z1911 117),Z5220,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2639,Z5793,Z2639,Z2639⟩,⟨Z3568,Z6856,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7006 u95 95),(R u65 Z23 65)⟩,⟨Z958,Z4602,Z958,Z958⟩,⟨(R Z1972 u110 110),Z5278,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2703 120),Z5826,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3858,Z7480,(R u65 Z213 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z4774 u78 78) u106 106),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u46 Z2148 46),Z5407,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R (R u120 Z2910 120) u128 128),Z6082,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4168 u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1469,(R (R Z4862 u78 78) u106 106),Z1469,Z1469⟩,⟨(R Z2346 u110 110),(R Z5549 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u64 Z3069 64),Z6409,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u46 Z671 46),Z4366,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1791,(R Z5140 u86 86),Z1791,Z1791⟩,⟨(R u46 Z2465 46),Z5717,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3386,Z6733,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3716,Z7077,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u92 (R u68 Z1004 68) 92),Z4648,(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z2003,Z5311,Z2003,Z2003⟩,⟨(R u117 Z2741 117),Z5851,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3889,Z7575,(R u79 Z315 79)⟩,⟨(R u121 Z1276 121),(R Z4792 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,Z5457,Z2217,Z2217⟩,⟨(R u121 Z2939 121),Z6162,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4220,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1508,(R Z4882 u78 78),Z1508,Z1508⟩,⟨(R u46 Z2363 46),Z5575,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6474,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4416,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1831 4),(R Z5165 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5754 u106 106),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3470,(R Z6770 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3757,(R Z7140 u95 95),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z4690,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2032,Z5361,Z2032,Z2032⟩,⟨(R u53 Z2762 53),Z5962,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4010 u78 78) u106 106),(R Z7769 u95 95),(R u4 Z353 4)⟩,⟨(R u92 Z1328 92),(R Z4812 u78 78),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2239,Z5489,Z2239,Z2239⟩,⟨(R u57 Z2956 57),Z6253,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z4270,(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R u96 (R u92 Z1643 92) 96),(R Z5059 u86 86),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2418,(R Z5669 u106 106),Z2418,Z2418⟩,⟨(R (R Z3259 u95 95) u128 128),Z6557,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4516 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R Z5186 u86 86),Z1871,Z1871⟩,⟨Z2598,(R Z5776 u106 106),Z2598,Z2598⟩,⟨Z3530,Z6808,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3800,(R Z7334 u95 95),(R u68 Z169 68)⟩,⟨Z1153,(R (R Z4754 u78 78) u86 86),Z1153,Z1153⟩,⟨Z2078,Z5383,Z2078,Z2078⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6022,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4042 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R Z4843 u78 78),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2287,Z5525,Z2287,Z2287⟩,⟨(R u57 Z3014 57),Z6338,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z655,Z4316,Z655,Z655⟩,⟨Z1735,(R Z5095 u86 86),Z1735,Z1735⟩,⟨Z2444,Z5691,Z2444,Z2444⟩,⟨Z3335,Z6622,Z3335,Z3335⟩⟩,⟨⟨(R Z913 u86 86),(R Z4562 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1925,Z5234,Z1925,Z1925⟩,⟨Z2660,Z5797,Z2660,Z2660⟩,⟨Z3575,Z6886,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,Z7055,(R u65 Z27 65)⟩,⟨Z967,Z4618,Z967,Z967⟩,⟨(R Z1976 u110 110),Z5290,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2707,Z5831,Z2707,Z2707⟩⟩,⟨⟨Z248,Z3862,Z7494,Z248⟩,⟨Z1235,(R Z4778 u78 78),Z1235,Z1235⟩,⟨Z2160,Z5416,Z2160,Z2160⟩,⟨(R u57 Z2927 57),Z6102,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4182 u86 86),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1473,(R (R Z4867 u78 78) u106 106),Z1473,Z1473⟩,⟨(R u46 Z2351 46),Z5557,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u92 Z3088 92),Z6418,(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4382 u106 106),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1805,(R (R Z5149 u86 86) u106 106),Z1805,Z1805⟩,⟨(R u46 Z2469 46),Z5725,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3413,Z6738,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3722,Z7085,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z4656,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,Z5319,Z2010,Z2010⟩,⟨(R u117 Z2745 117),Z5856,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z3982 u78 78),(R Z7602 u95 95),(R u79 Z327 79)⟩,⟨Z1282,(R Z4797 u78 78),Z1282,Z1282⟩,⟨Z2222,(R Z5466 u106 106),Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z6186,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4230,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1518,(R Z4887 u78 78),Z1518,Z1518⟩,⟨(R u46 Z2367 46),Z5580,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u64 (R u46 Z3170 46) 64),(R Z6536 u95 95),(R u64 (R u46 Z3170 46) 64),(R u64 (R u46 Z3170 46) 64)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4474 u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u4 Z1837 4),(R Z5170 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5760 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3486,Z6780,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,Z7160,(R u4 Z157 4)⟩,⟨Z1088,Z4702,Z1088,Z1088⟩,⟨Z2058,Z5365,Z2058,Z2058⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5978,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4020 u78 78),(R Z7779 u95 95),(R u68 Z367 68)⟩,⟨Z1341,(R Z4817 u78 78),Z1341,Z1341⟩,⟨Z2243,Z5494,Z2243,Z2243⟩,⟨(R u121 Z2977 121),Z6294,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z609,Z4284,Z609,Z609⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5071 u86 86),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2429,Z5673,Z2429,Z2429⟩,⟨(R u64 Z3265 64),Z6564,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4526,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),Z5194,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2607,(R Z5781 u106 106),Z2607,Z2607⟩,⟨Z3539,Z6826,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3806,(R Z7365 u95 95),(R u68 Z173 68)⟩,⟨Z1158,(R (R Z4759 u78 78) u86 86),Z1158,Z1158⟩,⟨(R u57 Z2095 57),Z5390,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2844 117),Z6042,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4122 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z4848 u78 78),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R Z2292 u106 106),Z5530,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3028 121),Z6351,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u46 Z659 46),Z4334,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1750,(R Z5104 u86 86),Z1750,Z1750⟩,⟨Z2448,Z5700,Z2448,Z2448⟩,⟨Z3352,Z6646,Z3352,Z3352⟩⟩,⟨⟨Z917,(R Z4569 u106 106),Z917,Z917⟩,⟨(R u46 Z1935 46),Z5257,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2665,Z5805,Z2665,Z2665⟩,⟨Z3591,Z6893,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z6937 u95 95),(R u1 Z12 1)⟩,⟨Z940,(R Z4586 u106 106),Z940,Z940⟩,⟨Z1954,(R Z5268 u106 106),Z1954,Z1954⟩,⟨(R Z2692 u56 56),Z5817,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z186 1),Z3833,Z7447,(R u1 Z186 1)⟩,⟨(R Z1179 u95 95),(R (R Z4766 u78 78) u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2126 121),Z5396,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2895 120),Z6061,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4136 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z4853 u78 78),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R u46 Z2302 46),Z5540,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z3039 121),Z6370,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z664,Z4346,Z664,Z664⟩,⟨(R Z1764 u106 106),(R Z5114 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u46 Z2458 46),(R Z5709 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3372,Z6680,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z7065,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4629,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1986,Z5296,Z1986,Z1986⟩,⟨(R u53 Z2728 53),Z5840,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3880,(R Z7522 u95 95),(R Z277 u86 86)⟩,⟨(R u57 Z1254 57),(R Z4784 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2196,Z5429,Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z6129,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4194,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1497 u95 95),(R Z4874 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u46 Z2356 46),Z5564,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3099 u128 128),Z6442,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u79 Z744 79),Z4396,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1816,(R (R Z5156 u86 86) u106 106),Z1816,Z1816⟩,⟨(R u64 Z2474 64),Z5732,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3425,Z6746,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3735,(R Z7098 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),Z4670,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2024,Z5338,Z2024,Z2024⟩,⟨(R u117 Z2751 117),Z5868,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3992 u78 78),(R Z7733 u95 95),(R u4 Z340 4)⟩,⟨Z1313,(R Z4804 u78 78),Z1313,Z1313⟩,⟨Z2230,Z5476,Z2230,Z2230⟩,⟨(R u57 Z2949 57),Z6206,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4248,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1533,(R Z4895 u78 78),Z1533,Z1533⟩,⟨Z2404,Z5655,Z2404,Z2404⟩,⟨(R (R Z3207 u110 110) u128 128),Z6542,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z791 79),Z4493,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1854 68),(R Z5176 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5766 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,Z6790,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,Z7297,(R u68 Z162 68)⟩,⟨Z1101,Z4724,Z1101,Z1101⟩,⟨Z2067,(R Z5374 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2817 53),(R Z5994 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4029 u78 78),Z7834,(R u68 Z378 68)⟩,⟨(R Z1364 u28 28),(R Z4823 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2267,Z5506,Z2267,Z2267⟩,⟨(R u57 Z3001 57),Z6310,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4296,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1694 65),(R Z5080 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2434 79),Z5680,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3317,(R Z6581 u95 95),Z3317,Z3317⟩⟩,⟨⟨Z882,Z4546,Z882,Z882⟩,⟨(R u117 Z1903 117),Z5214,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2623,Z5789,Z2623,Z2623⟩,⟨Z3563,Z6845,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z6972,(R u65 Z20 65)⟩,⟨Z948,Z4594,Z948,Z948⟩,⟨Z1966,(R Z5275 u106 106),Z1966,Z1966⟩,⟨(R u120 Z2697 120),Z5822,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3840,Z7469,(R u65 Z207 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4770 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u46 Z2141 46),Z5401,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6070,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z461,(R Z4158 u86 86),Z461,Z461⟩,⟨Z1447,(R (R Z4859 u78 78) u106 106),Z1447,Z1447⟩,⟨(R Z2342 u110 110),(R Z5545 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3052,Z6392,Z3052,Z3052⟩⟩,⟨⟨(R u46 Z668 46),Z4358,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1787,(R Z5136 u86 86),Z1787,Z1787⟩,⟨(R u64 Z2462 64),(R Z5714 u106 106),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3382,Z6718,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3692,Z7070,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z4642,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1998,Z5302,Z1998,Z1998⟩,⟨(R u117 Z2738 117),Z5845,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3884,Z7541,(R Z302 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z4789 u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z5453,Z2210,Z2210⟩,⟨(R u121 Z2936 121),Z6138,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4206,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1505,(R Z4878 u78 78),Z1505,Z1505⟩,⟨(R u46 Z2360 46),Z5569,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6462,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4404,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1825 4),(R Z5162 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2498,Z5751,Z2498,Z2498⟩,⟨Z3445,Z6766,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3741,Z7132,(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),Z4682,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2028,Z5356,Z2028,Z2028⟩,⟨(R u53 Z2759 53),Z5954,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4004 u78 78),Z7754,(R u4 Z347 4)⟩,⟨Z1322,(R Z4808 u78 78),Z1322,Z1322⟩,⟨Z2236,Z5486,Z2236,Z2236⟩,⟨(R u57 Z2953 57),Z6226,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4258,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1566,(R Z4902 u78 78),Z1566,Z1566⟩,⟨Z2412,(R Z5665 u106 106),Z2412,Z2412⟩,⟨(R u64 Z3221 64),Z6549,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4508,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1862 68),(R Z5181 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2581,(R Z5771 u106 106),Z2581,Z2581⟩,⟨Z3505,(R Z6797 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3793,Z7305,(R u68 Z166 68)⟩,⟨Z1137,Z4732,Z1137,Z1137⟩,⟨(R u120 Z2072 120),(R Z5380 u106 106),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u53 Z2821 53),Z6010,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4038 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 Z1376 92),(R Z4840 u78 78),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2276,(R Z5522 u106 106),Z2276,Z2276⟩,⟨(R u57 Z3011 57),Z6322,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4310,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1712,(R Z5087 u86 86),Z1712,Z1712⟩,⟨(R u79 Z2440 79),Z5686,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3325,Z6606,Z3325,Z3325⟩⟩,⟨⟨Z899,(R Z4556 u106 106),Z899,Z899⟩,⟨(R u117 Z1914 117),Z5228,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2645,Z5794,Z2645,Z2645⟩,⟨Z3570,Z6858,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7028,(R u65 Z24 65)⟩,⟨Z961,Z4610,Z961,Z961⟩,⟨Z1973,Z5283,Z1973,Z1973⟩,⟨(R u120 Z2704 120),Z5827,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3859,Z7491,(R u65 Z218 65)⟩,⟨(R u120 Z1218 120),(R Z4775 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u46 Z2149 46),Z5410,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R u120 Z2911 120) u128 128),Z6084,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4170 u86 86),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1470,(R (R Z4863 u78 78) u106 106),Z1470,Z1470⟩,⟨Z2347,(R Z5550 u106 106),Z2347,Z2347⟩,⟨(R Z3076 u28 28),Z6410,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u46 Z672 46),Z4368,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1797,(R Z5141 u86 86),Z1797,Z1797⟩,⟨(R u64 (R u46 Z2466 46) 64),Z5718,(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,⟨Z3388,Z6734,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3718,Z7079,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z4650,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2004,Z5312,Z2004,Z2004⟩,⟨(R u117 Z2742 117),Z5852,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3970,Z7576,(R u79 Z316 79)⟩,⟨(R u121 Z1277 121),(R Z4793 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z5462,Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z6174,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z543,Z4222,Z543,Z543⟩,⟨Z1509,(R Z4883 u78 78),Z1509,Z1509⟩,⟨(R u46 Z2364 46),Z5576,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6482,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z758,Z4418,Z758,Z758⟩,⟨(R u4 Z1833 4),(R Z5166 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2505 u128 128),(R Z5755 u106 106),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3471,Z6774,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,(R Z7142 u95 95),(R u4 Z154 4)⟩,⟨(R Z1070 u86 86),Z4692,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2052,Z5362,Z2052,Z2052⟩,⟨(R u53 Z2763 53),Z5966,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4012 u78 78) u106 106),(R Z7771 u95 95),(R u68 Z361 68)⟩,⟨(R u92 Z1329 92),(R Z4814 u78 78),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2240,Z5491,Z2240,Z2240⟩,⟨(R u121 Z2973 121),Z6262,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4274 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u92 Z1644 92) 96),(R Z5065 u86 86),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R Z2423 u15 15),(R Z5670 u106 106),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R (R Z3260 u95 95) u128 128),Z6558,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z833,Z4518,Z833,Z833⟩,⟨(R u53 Z1874 53),(R Z5190 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2601,(R Z5777 u106 106),Z2601,Z2601⟩,⟨Z3531,(R Z6809 u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3801,(R Z7353 u95 95),(R u68 Z170 68)⟩,⟨Z1154,(R (R Z4756 u78 78) u86 86),Z1154,Z1154⟩,⟨Z2083,Z5387,Z2083,Z2083⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6030,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4044 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1424 92),(R Z4844 u78 78),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R Z2289 u106 106),Z5526,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3015 57),Z6340,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u46 Z656 46),Z4322,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1736,(R Z5096 u86 86),Z1736,Z1736⟩,⟨(R u79 Z2445 79),Z5692,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3337,Z6630,Z3337,Z3337⟩⟩,⟨⟨Z914,(R Z4564 u106 106),Z914,Z914⟩,⟨Z1928,(R Z5248 u106 106),Z1928,Z1928⟩,⟨Z2661,Z5800,Z2661,Z2661⟩,⟨Z3577,Z6887,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,Z7056,(R u65 Z28 65)⟩,⟨Z968,Z4620,Z968,Z968⟩,⟨Z1977,Z5291,Z1977,Z1977⟩,⟨(R u120 Z2709 120),Z5835,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z249,Z3864,Z7498,Z249⟩,⟨(R u57 Z1239 57),(R Z4779 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z5417,Z2189,Z2189⟩,⟨(R u57 Z2928 57),Z6110,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z493,(R Z4184 u86 86),Z493,Z493⟩,⟨Z1479,(R Z4868 u78 78),Z1479,Z1479⟩,⟨(R u46 Z2352 46),Z5559,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3092,Z6422,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z736 79),Z4386,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1808,(R (R Z5150 u86 86) u106 106),Z1808,Z1808⟩,⟨(R u64 (R u46 Z2470 46) 64),Z5726,(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,⟨Z3418,(R Z6739 u95 95),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R Z7086 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u92 (R u68 Z1013 68) 92),Z4662,(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z2014,Z5320,Z2014,Z2014⟩,⟨(R u117 Z2747 117),Z5860,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z330,(R Z3984 u78 78),Z7613,Z330⟩,⟨Z1288,(R Z4798 u78 78),Z1288,Z1288⟩,⟨Z2223,(R Z5471 u106 106),Z2223,Z2223⟩,⟨(R u121 Z2944 121),Z6188,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4232,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1519,(R Z4888 u78 78),Z1519,Z1519⟩,⟨(R u46 Z2368 46),Z5584,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u64 (R u46 Z3174 46) 64),Z6537,(R u64 (R u46 Z3174 46) 64),(R u64 (R u46 Z3174 46) 64)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4478,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u4 Z1838 4),(R Z5171 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5761 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3488,Z6781,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3782,Z7164,(R u4 Z158 4)⟩,⟨Z1090,Z4704,Z1090,Z1090⟩,⟨(R u120 Z2059 120),Z5366,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u117 Z2784 117),Z5982,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4022 u78 78),(R Z7788 u95 95),(R u68 Z371 68)⟩,⟨Z1353,(R Z4818 u78 78),Z1353,Z1353⟩,⟨Z2245,Z5496,Z2245,Z2245⟩,⟨(R u121 Z2979 121),Z6296,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4286,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1663 1),(R Z5072 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z5675,Z2430,Z2430⟩,⟨(R u64 Z3267 64),(R Z6569 u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4528,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1887 53),(R Z5198 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2608,(R Z5782 u106 106),Z2608,Z2608⟩,⟨Z3540,(R Z6839 u95 95),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3808,Z7398,(R u68 Z174 68)⟩,⟨Z1161,(R (R Z4760 u78 78) u86 86),Z1161,Z1161⟩,⟨(R u57 Z2102 57),Z5391,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2845 117),Z6046,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4126 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1429 92),(R (R Z4849 u78 78) u106 106),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2293,Z5531,Z2293,Z2293⟩,⟨(R u121 Z3029 121),Z6361,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z660,Z4336,Z660,Z660⟩,⟨(R Z1760 u106 106),(R Z5108 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2454,Z5705,Z2454,Z2454⟩,⟨Z3353,Z6654,Z3353,Z3353⟩⟩,⟨⟨Z926,(R Z4570 u106 106),Z926,Z926⟩,⟨Z1937,(R Z5258 u106 106),Z1937,Z1937⟩,⟨Z2666,Z5809,Z2666,Z2666⟩,⟨Z3593,Z6898,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z6946,(R u1 Z13 1)⟩,⟨Z941,(R Z4588 u106 106),Z941,Z941⟩,⟨Z1957,(R Z5269 u106 106),Z1957,Z1957⟩,⟨(R u120 Z2693 120),Z5818,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z193 1),Z3835,Z7448,(R u1 Z193 1)⟩,⟨(R Z1180 u95 95),(R (R Z4767 u78 78) u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2128 121),Z5397,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 Z2901 120),Z6062,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z436,(R Z4142 u86 86),Z436,Z436⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z4856 u78 78),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2321,(R Z5542 u106 106),Z2321,Z2321⟩,⟨(R u121 Z3040 121),Z6378,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u46 Z665 46),Z4348,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1765,(R Z5130 u86 86),Z1765,Z1765⟩,⟨Z2459,(R Z5710 u106 106),Z2459,Z2459⟩,⟨Z3373,Z6682,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,Z7066,(R u65 Z33 65)⟩,⟨(R u4 Z980 4),Z4632,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1988,Z5297,Z1988,Z1988⟩,⟨(R u53 Z2732 53),Z5841,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3881,Z7524,(R (R Z279 u78 78) u86 86)⟩,⟨Z1256,(R Z4785 u78 78),Z1256,Z1256⟩,⟨Z2198,(R Z5444 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z6130,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z523,Z4196,Z523,Z523⟩,⟨Z1498,(R Z4875 u78 78),Z1498,Z1498⟩,⟨(R u46 Z2357 46),Z5565,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3105,Z6453,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z746 79),Z4398,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R Z5157 u86 86),Z1817,Z1817⟩,⟨Z2485,Z5736,Z2485,Z2485⟩,⟨Z3427,Z6754,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3737,(R Z7109 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z4672,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2025,Z5339,Z2025,Z2025⟩,⟨(R u117 Z2752 117),Z5872,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3994 u78 78),(R Z7739 u95 95),(R u4 Z341 4)⟩,⟨(R u92 Z1315 92),(R Z4805 u78 78),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2233,Z5479,Z2233,Z2233⟩,⟨(R u57 Z2950 57),Z6210,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4250,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1539 96),(R Z4896 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2406,Z5661,Z2406,Z2406⟩,⟨(R (R Z3208 u110 110) u128 128),Z6544,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4494,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1857 68),(R Z5177 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5767 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3500,Z6791,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,(R Z7298 u95 95),(R u68 Z163 68)⟩,⟨Z1129,Z4726,Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R Z5375 u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u53 Z2818 53),Z5998,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4030 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1367,(R Z4824 u78 78),Z1367,Z1367⟩,⟨Z2273,Z5507,Z2273,Z2273⟩,⟨(R u57 Z3002 57),(R Z6314 u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4302,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1698 65),(R Z5081 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u79 Z2436 79),Z5681,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3319,(R Z6582 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z885,Z4550,Z885,Z885⟩,⟨(R u117 Z1905 117),Z5215,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2634,Z5790,Z2634,Z2634⟩,⟨Z3564,(R Z6848 u95 95),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z6979,(R u65 Z21 65)⟩,⟨Z950,Z4596,Z950,Z950⟩,⟨Z1969,(R Z5276 u106 106),Z1969,Z1969⟩,⟨(R u120 Z2698 120),Z5823,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3841,Z7474,(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),(R Z4772 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2145,Z5402,Z2145,Z2145⟩,⟨(R u120 Z2908 120),Z6074,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z462,(R Z4162 u86 86),Z462,Z462⟩,⟨Z1450,(R (R Z4860 u78 78) u106 106),Z1450,Z1450⟩,⟨(R Z2344 u110 110),(R Z5546 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u64 Z3063 64),Z6394,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z669,Z4362,Z669,Z669⟩,⟨Z1788,(R Z5137 u86 86),Z1788,Z1788⟩,⟨Z2463,(R Z5715 u106 106),Z2463,Z2463⟩,⟨Z3384,(R Z6722 u95 95),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3696,Z7072,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4644,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2001,Z5305,Z2001,Z2001⟩,⟨(R u117 Z2739 117),Z5846,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3885,Z7568,(R Z303 u15 15)⟩,⟨(R u121 Z1271 121),(R Z4790 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,(R Z5454 u106 106),Z2212,Z2212⟩,⟨(R u121 Z2937 121),Z6149,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4212,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1506,(R Z4880 u78 78),Z1506,Z1506⟩,⟨(R u46 Z2361 46),Z5570,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6466,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4410,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1827 4),(R Z5163 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2502 u110 110),Z5752,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3446,Z6767,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3753,Z7134,(R u4 Z149 4)⟩,⟨(R u117 Z1065 117),Z4686,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2029,Z5357,Z2029,Z2029⟩,⟨(R u53 Z2760 53),Z5957,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4006 u78 78),Z7756,(R u4 Z351 4)⟩,⟨(R u92 Z1326 92),(R Z4810 u78 78),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2237,Z5487,Z2237,Z2237⟩,⟨(R u57 Z2954 57),Z6234,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),Z4260,(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1568,(R Z4903 u78 78),Z1568,Z1568⟩,⟨Z2413,(R Z5666 u106 106),Z2413,Z2413⟩,⟨Z3237,Z6550,Z3237,Z3237⟩⟩,⟨⟨(R u96 Z804 96),Z4510,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1863 68),(R Z5182 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2582,(R Z5772 u106 106),Z2582,Z2582⟩,⟨Z3506,Z6798,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3794,Z7320,(R u68 Z167 68)⟩,⟨Z1146,(R (R Z4751 u78 78) u86 86),Z1146,Z1146⟩,⟨(R u120 Z2073 120),(R Z5381 u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u53 Z2822 53),Z6018,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4039 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1377 92),(R Z4841 u78 78),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2278,Z5523,Z2278,Z2278⟩,⟨(R u57 Z3012 57),Z6326,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z653,Z4312,Z653,Z653⟩,⟨Z1729,(R Z5088 u86 86),Z1729,Z1729⟩,⟨(R u79 Z2442 79),Z5687,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3327,Z6610,Z3327,Z3327⟩⟩,⟨⟨Z905,(R Z4558 u106 106),Z905,Z905⟩,⟨(R u117 Z1917 117),Z5232,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2648,Z5795,Z2648,Z2648⟩,⟨Z3572,Z6860,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z7053,(R u65 Z25 65)⟩,⟨Z964,Z4614,Z964,Z964⟩,⟨(R Z1974 u110 110),Z5285,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2705 120),Z5829,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3860,(R Z7492 u95 95),(R u65 Z219 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4776 u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2151,Z5411,Z2151,Z2151⟩,⟨(R u57 Z2921 57),Z6090,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4172 u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1471,(R (R Z4865 u78 78) u106 106),Z1471,Z1471⟩,⟨(R u46 Z2349 46),Z5551,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3086,Z6412,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z732 79),Z4374,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1799,(R Z5142 u86 86),Z1799,Z1799⟩,⟨(R u46 Z2467 46),Z5723,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3390,Z6735,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,Z7080,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z4653,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2008,Z5313,Z2008,Z2008⟩,⟨(R u117 Z2743 117),Z5854,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z3978 u78 78) u86 86),(R Z7588 u95 95),(R u79 Z321 79)⟩,⟨(R u121 Z1279 121),(R Z4794 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,(R Z5464 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z6182,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z546,Z4226,Z546,Z546⟩,⟨Z1510,(R Z4884 u78 78),Z1510,Z1510⟩,⟨(R u46 Z2365 46),Z5578,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6484,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4420,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1834 4),(R Z5167 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5758 u106 106),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3472,Z6776,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3775,Z7147,(R u4 Z155 4)⟩,⟨Z1079,Z4698,Z1079,Z1079⟩,⟨(R Z2055 u56 56),(R Z5363 u106 106),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5970,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4016 u78 78),(R Z7773 u95 95),(R u68 Z365 68)⟩,⟨(R u92 Z1330 92),(R Z4815 u78 78),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2241,Z5492,Z2241,Z2241⟩,⟨(R u121 Z2974 121),Z6270,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R Z4276 u106 106),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R u96 Z1646 96),(R Z5066 u86 86),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2426 u15 15),(R Z5671 u106 106),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6561,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4522,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),(R Z5191 u86 86),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2602,(R Z5778 u106 106),Z2602,Z2602⟩,⟨Z3534,Z6816,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3803,Z7357,(R u68 Z171 68)⟩,⟨Z1155,(R (R Z4757 u78 78) u86 86),Z1155,Z1155⟩,⟨(R u57 Z2086 57),Z5388,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6034,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4046 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R Z4846 u78 78),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R Z2290 u106 106),Z5527,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3026 121),Z6342,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z657,Z4326,Z657,Z657⟩,⟨Z1739,(R Z5100 u86 86),Z1739,Z1739⟩,⟨(R u79 Z2446 79),Z5696,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3341,Z6634,Z3341,Z3341⟩⟩,⟨⟨(R Z915 u86 86),(R Z4566 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u46 Z1929 46),Z5250,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2662,Z5801,Z2662,Z2662⟩,⟨Z3579,Z6888,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,Z7058,(R u65 Z29 65)⟩,⟨Z969,Z4622,Z969,Z969⟩,⟨Z1981,Z5292,Z1981,Z1981⟩,⟨(R u120 Z2710 120),Z5836,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z250,Z3866,Z7499,Z250⟩,⟨(R u57 Z1242 57),(R Z4781 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2190,Z5422,Z2190,Z2190⟩,⟨(R u57 Z2929 57),Z6114,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4186 u86 86),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1481,(R Z4869 u78 78),Z1481,Z1481⟩,⟨(R u46 Z2353 46),Z5560,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u92 Z3093 92),Z6426,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u79 Z738 79),Z4388,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1813,(R (R Z5151 u86 86) u106 106),Z1813,Z1813⟩,⟨(R u64 Z2471 64),Z5729,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3420,Z6741,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3727,Z7087,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z4664,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2016,Z5325,Z2016,Z2016⟩,⟨(R u117 Z2748 117),Z5861,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R Z3986 u78 78),(R Z7643 u95 95),Z334⟩,⟨Z1305,(R Z4799 u78 78),Z1305,Z1305⟩,⟨Z2224,(R Z5472 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2945 121),Z6193,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4236,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1520,(R Z4891 u78 78),Z1520,Z1520⟩,⟨Z2401,Z5585,Z2401,Z2401⟩,⟨Z3202,Z6538,Z3202,Z3202⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4482,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1848 68),(R Z5172 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5762 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,Z6783,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3783,Z7273,(R u68 Z159 68)⟩,⟨Z1093,Z4706,Z1093,Z1093⟩,⟨(R u120 Z2062 120),Z5367,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u117 Z2785 117),Z5989,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4024 u78 78),(R Z7789 u95 95),(R u68 Z372 68)⟩,⟨Z1355,(R Z4819 u78 78),Z1355,Z1355⟩,⟨Z2248,Z5497,Z2248,Z2248⟩,⟨(R u121 Z2981 121),Z6298,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4290,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u1 Z1677 1),(R Z5073 u86 86),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u79 Z2431 79),Z5677,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u64 Z3270 64),(R Z6570 u95 95),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4530,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1888 53),Z5201,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2610,(R Z5786 u106 106),Z2610,Z2610⟩,⟨Z3546,Z6840,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z175,Z3809,(R Z7402 u95 95),Z175⟩,⟨(R Z1176 u95 95),(R (R Z4761 u78 78) u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2121 121),Z5392,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2846 117),Z6050,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4128 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1430 92),(R Z4850 u78 78),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2294 u106 106),(R Z5532 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3036 121),Z6362,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u46 Z661 46),Z4338,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1761,(R Z5109 u86 86),Z1761,Z1761⟩,⟨(R u46 Z2455 46),Z5706,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3355,Z6662,Z3355,Z3355⟩⟩,⟨⟨Z928,(R Z4578 u106 106),Z928,Z928⟩,⟨(R u46 Z1939 46),Z5260,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2668,Z5814,Z2668,Z2668⟩,⟨Z3594,Z6919,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32062 ok32062)
