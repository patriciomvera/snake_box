import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s36390 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506491) (lf 8560117995003019984918) (lf 286725)) (node (lf 3288670245) (lf 1135039055815114757) (lf 3288670245) (lf 3288670245)) (node (lf 963880284776317062) (lf 8412553067204515938358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 892971) (lf 1022424880169648188) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 3424627) (lf 114359544774736) (lf 11476770955)) (node (lf 61026184060943) (lf 1135009369000722460) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898083468) (lf 963882476215320652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161873) (lf 990876589812842508) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161240211) (lf 1135001673023848492) (lf 990883183661350950) (lf 14161240211)) (node (lf 103916265447589) (lf 8043618180232095678508) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 9372081028500401651824) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 936833394418515982) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214780943) (lf 981886982274367546) (lf 1044956066809086040) (lf 2214780943)) (node (lf 68723570810925) (lf 963865983540903982) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 138001058578488) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 7305631310497920057364) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3440975) (lf 1044917583902081046) (lf 1335435)) (node (lf 8560118009301034123428) (lf 918828887084204060) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 1144014369366589494) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 1022439174492110918) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 3408255) (lf 6936768493214165762080) (lf 112711552835723)) (node (lf 1450033) (lf 981902372551442460) (lf 1450033) (lf 1450033)) (node (lf 12396716465226405969936) (lf 9371972922318135263308) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367650955440) (lf 8560036924712169029644) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5838921751) (lf 1026916381478387758) (lf 8560136023695180660784) (lf 5838921751)) (node (lf 93696104703966975552176150) (lf 1144008871808450604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610245066907) (lf 124803965714444) (lf 122610245066907) (lf 122610245066907)) (node (lf 729145) (lf 7305658328797149446158) (lf 729145) (lf 729145))) (node (node (lf 11208532131) (lf 1026932874152804428) (lf 11208532131) (lf 11208532131)) (node (lf 1532079) (lf 8855464071760653877294) (lf 1532079) (lf 1532079)) (node (lf 9003074085041039229124) (lf 1022418281220735008) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211543) (lf 7305757411287486660628) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3342681) (lf 846766900234387492) (lf 188423)) (node (lf 6862972516324592599178) (lf 1035923578652311580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 9372026953419035902006) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 6124958620587021942796) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 5234720773) (lf 8117504229121800667168) (lf 1187857)) (node (lf 16174686377) (lf 1144040757645852700) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 1135032458745249870) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 8560172032700990390284) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 1026919680013271092) (lf 8191246182614638837816) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 9372026947921477763116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1022431474152505358) (lf 14832853197) (lf 14832853197)) (node (lf 114852565098911132447113276) (lf 8191201123528620867598) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413499043) (lf 139647037456462) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685025441) (lf 7896044232040197341236) (lf 12685025441) (lf 12685025441)) (node (lf 135805726941383) (lf 1022438072698765348) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227943) (lf 882790199426842646) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646727) (lf 3408231) (lf 936849887898239032) (lf 1646727)) (node (lf 103915728511141) (lf 918834384642424860) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 8486466146488078221370) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 8117234002149041668108) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 139647037456412) (lf 6789194543922755797030) (lf 11879456909)) (node (lf 12550824083) (lf 8043591158634331406380) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269451923604) (lf 9298185953719744233562) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7852564533) (lf 693636815516778510) (lf 7852564533) (lf 7852564533))) (node (node (lf 119859250946186) (lf 963870384875814966) (lf 999902477678215228) (lf 119859250946186)) (node (lf 1414197357230645290) (lf 9297978763947629002798) (lf 1414197357230645290) (lf 1414197357230645290)) (node (lf 8523604055) (lf 1022408384944848918) (lf 8523604055) (lf 8523604055)) (node (lf 1024113) (lf 675621313871790100) (lf 1024113) (lf 1024113))) (node (node (lf 88858040197222780681601030) (lf 1144034161046044762) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758931139) (lf 8855401024664405458996) (lf 13758931139) (lf 13758931139)) (node (lf 7047258185) (lf 1022424879364341808) (lf 7047258185) (lf 7047258185)) (node (lf 3375413) (lf 7305658333195195957270) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 8117414151631694954518) (lf 286731)) (node (lf 7046832169) (lf 1144046255204073477) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575395639430) (lf 9371783759039157452854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 1022438074309378108) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 3252619) (lf 120956614574168) (lf 13624270987)) (node (lf 11142328842871013457934) (lf 981896874993221660) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 52232238784527) (lf 1144026463994495052) (lf 52232238784527) (lf 52232238784527)) (node (lf 111225344864161882050265136) (lf 6789122472035066576908) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 83417800140907063963435012) (lf 1144008872412823596) (lf 6936804530807277813808) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 9297996777246626889772) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 124804905664524) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783927) (lf 1044919785475604494) (lf 17114783927) (lf 17114783927))) (node (node (lf 1288081172622131214) (lf 1035930177802911802) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 11658900734476825231388) (lf 1144009971320078382) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1859779) (lf 124808529657936) (lf 1859779) (lf 1859779)) (node (lf 3293453) (lf 8560009907512451268628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3244369) (lf 747685509408800800) (lf 1597603)) (node (lf 3154468899) (lf 1035922479140667420) (lf 3154468899) (lf 3154468899)) (node (lf 15638012101) (lf 9371909859828724056118) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 1022439175163199568) (lf 2056363) (lf 2056363))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 8560081971703559094304) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 1144031961552699420) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 9372081008709192351820) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 8560081960708442816524) (lf 958515) (lf 958515))) (node (node (lf 118209782145171) (lf 1080959577006932014) (lf 999895880608448560) (lf 118209782145171)) (node (lf 101717107957911) (lf 8412697176895033917484) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 675618016075104270) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007707) (lf 792711605648752654) (lf 1007707) (lf 1007707))) (node (node (lf 1351717) (lf 1144026464464650316) (lf 1351717) (lf 1351717)) (node (lf 2089135) (lf 9298194936729743179822) (lf 2089135) (lf 2089135)) (node (lf 9003074083391570215076) (lf 1022431475360464928) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440927) (lf 8191201126827155750932) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1237127) (lf 3473755) (lf 91269800591398) (lf 1237127)) (node (lf 33538393350157) (lf 819754091852234780) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688581) (lf 8043699252721969889338) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177933) (lf 639588118806249484) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957263) (lf 125351036682247) (lf 1044923081460219936) (lf 5435957263)) (node (lf 3691421747) (lf 6641611587432091074604) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1144046255204073550) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 990868890010189836) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 1135006071070359604) (lf 990893079266000952) (lf 10268893333)) (node (lf 3825655833) (lf 7527082325669036064814) (lf 3825655833) (lf 3825655833)) (node (lf 2072797) (lf 124804905730068) (lf 2072797) (lf 2072797)) (node (lf 1139548160517701820) (lf 8560181040999756775438) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125905692598437) (lf 1080981567239487574) (lf 125905692598437) (lf 125905692598437)) (node (lf 5570601027) (lf 9297996781644673400884) (lf 5570601027) (lf 5570601027)) (node (lf 8781695141208057757862) (lf 1022418281623388198) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457325) (lf 990876590483931158) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3539303) (lf 1044936278955327544) (lf 1646725)) (node (lf 130304007577741) (lf 1026920777309929500) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 8855419042361449857082) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 6936651388628737638412) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027202705) (lf 819749699241558060) (lf 7305739406784581795878) (lf 14027202705)) (node (lf 33538930286613) (lf 6863008545114027376684) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 9371981937213971415130) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 675618015336906766) (lf 2007269) (lf 2007269))) (node (node (lf 33537319477269) (lf 1035927978913873974) (lf 8560289152679581302844) (lf 33537319477269)) (node (lf 103916399583387) (lf 7896044228741662457902) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114587351) (lf 1022425977131155478) (lf 17114587351) (lf 17114587351)) (node (lf 3260675) (lf 747682210471264276) (lf 3260675) (lf 3260675))) (node (node (lf 127005875314855) (lf 1080989263820882020) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 8486529193584326639668) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388489) (lf 1022438073504071728) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408183) (lf 6789194535126662774806) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 8117459187627968741398) (lf 1204357)) (node (lf 12416524455) (lf 1144052852273938437) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 8412634131997808754742) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 1022431477776384068) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 3375485) (lf 1044956070164627548) (lf 1155085)) (node (lf 11879702695) (lf 1144026463994478620) (lf 11879702695) (lf 11879702695)) (node (lf 100949364644900102929465414) (lf 8855401037858544992332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856721) (lf 720652912099065868) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268876947) (lf 837765197128482862) (lf 8191183127821809025072) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 8486421102795223040044) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 1022408384273760268) (lf 1794139) (lf 1794139)) (node (lf 1144050110474928310) (lf 6936696425724523053070) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1318945) (lf 1135009369605242938) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 9298122879135705120814) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280644) (lf 138003474497628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293455) (lf 6936768486617095995412) (lf 3293455) (lf 3293455)))) (node (node (node (lf 172037) (lf 3408215) (lf 882793498230161440) (lf 172037)) (node (lf 3959775243) (lf 810743593928343580) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 9371927874227233570870) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 127558583386200) (lf 7584194661) (lf 7584194661))) (node (node (lf 3154255887) (lf 94567060045852) (lf 8117396142730743578656) (lf 3154255887)) (node (lf 97318524526737) (lf 1135026961187029020) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 1080981565829988430) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 8117396131735627300876) (lf 811091) (lf 811091))) (node (node (lf 963870385950048390) (lf 1144009971790233646) (lf 7305757431078695960632) (lf 963870385950048390)) (node (lf 101717107859607) (lf 8486529189186280128556) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605901) (lf 1022405085873045518) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056411) (lf 7674674275065304383502) (lf 2056411) (lf 2056411))) (node (node (lf 29140078370853) (lf 125353251864654) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548473) (lf 9372080992216517935150) (lf 1548473) (lf 1548473)) (node (lf 108203214782563847118798886) (lf 1044959918857977888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 990873288056700948) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3318163) (lf 828759098794639408) (lf 335889)) (node (lf 90673421238059478307651620) (lf 963869282075574300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 9298077849736501100602) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 5903624713299868942348) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 131950321729564) (lf 8560036937906308562980) (lf 3288604689)) (node (lf 12282405043) (lf 783720898397323308) (lf 12282405043) (lf 12282405043)) (node (lf 16443482309) (lf 9371927891819419615318) (lf 16443482309) (lf 16443482309)) (node (lf 1728691) (lf 5534689832924518449166) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 1144013269854748679) (lf 8560280143281303289912) (lf 12416393365)) (node (lf 12416639145) (lf 9371756733043346669614) (lf 12416639145) (lf 12416639145)) (node (lf 52232909938767) (lf 1022418280415428628) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529118) (lf 999877188910776334) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412490009117514285188) (lf 1144031962157006934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 8043699249423435006004) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 1022431475763118118) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457327) (lf 6936696430122569564182) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384601) (lf 3457387) (lf 990895282450038844) (lf 1384601)) (node (lf 8707709976289488486564) (lf 1144014369366392860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 9298185936127558189114) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 720660612170121228) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 94567060324396) (lf 8560118003799113007142) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 8043600165833586163756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 9298194966416557129828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040503) (lf 720660612304338958) (lf 1040503) (lf 1040503))) (node (node (lf 51131384602653) (lf 1080963975187660854) (lf 1044943972181147718) (lf 51131384602653)) (node (lf 1548349) (lf 8855274920576303972398) (lf 1548349) (lf 1548349)) (node (lf 14967087265) (lf 1022439171270885398) (lf 14967087265) (lf 14967087265)) (node (lf 3514795) (lf 936833394821169172) (lf 3514795) (lf 3514795))) (node (node (lf 8486322021408760414342) (lf 1144039658604183652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 9298194940028278063156) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 1022420481854636088) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522871) (lf 8117360108436166410262) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 8191291199919214952470) (lf 1204359)) (node (lf 15637749925) (lf 783720896249823260) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 981884780365332534) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 1044959921273897028) (lf 1941675) (lf 1941675))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 747685504979615776) (lf 81000833945388945089052676)) (node (lf 11745452175) (lf 126450682937372) (lf 11745452175) (lf 11745452175)) (node (lf 1712209) (lf 9298140910026889052236) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 6789140486433576091660) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 95666571952174) (lf 7674692308155511570480) (lf 1237015)) (node (lf 1499191) (lf 963864884029276204) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191374922) (lf 1022420478901846028) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 958553) (lf 8191075022739054264334) (lf 958553) (lf 958553))) (node (node (lf 1319065) (lf 112159246368844) (lf 1319065) (lf 1319065)) (node (lf 16980091053) (lf 8855419035764380090414) (lf 16980091053) (lf 16980091053)) (node (lf 130307766132901) (lf 127558583795816) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 6936804515414115024916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3178841) (lf 990879889287249952) (lf 1220741)) (node (lf 11611234443) (lf 95662746484764) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 9371972910223507357750) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 5460875833932270125068) (lf 8389501029) (lf 8389501029))) (node (node (lf 783705509597364358) (lf 100064484048924) (lf 8117414157129253093408) (lf 783705509597364358)) (node (lf 132503030833321) (lf 1135032458745249820) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761491) (lf 1080983764853276750) (lf 1761491) (lf 1761491)) (node (lf 2023669) (lf 8117414146134136815628) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 837768495663366196) (lf 8191201146618365050936) (lf 3825410071)) (node (lf 12282388631) (lf 8855473077860397006892) (lf 12282388631) (lf 12282388631)) (node (lf 12839492372788972978204) (lf 1022420479036063758) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8389566525) (lf 8560117990604973473806) (lf 8389566525) (lf 8389566525))) (node (node (lf 88255274414891845003001860) (lf 138546787237893) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1515681) (lf 9297978767246163886132) (lf 1515681) (lf 1515681)) (node (lf 131407277777063) (lf 1022420480512458788) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227941) (lf 747682210605482006) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 990888685380272176) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 1080962874132037660) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 1035930175722340410) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 6936642381429482881036) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 138547391594524) (lf 8117396144929766834212) (lf 10805715087)) (node (lf 12550856883) (lf 9297942734051098345516) (lf 12550856883) (lf 12550856883)) (node (lf 134155184259268) (lf 9298239994716249522262) (lf 134155184259268) (lf 134155184259268)) (node (lf 958565) (lf 7674512145478718750734) (lf 958565) (lf 958565))) (node (node (lf 120409073868939) (lf 918834388467810358) (lf 8191246184813662093372) (lf 120409073868939)) (node (lf 833265998702641304) (lf 7896026214343152943150) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376087631) (lf 1022439171136667668) (lf 6376087631) (lf 6376087631)) (node (lf 1148555360443678942) (lf 693636815919431700) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368103) (lf 1080983766262743130) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 9371864822732938641460) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584161895) (lf 1044959919260631078) (lf 7584161895) (lf 7584161895)) (node (lf 3244337) (lf 8560009908611962896406) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3457393) (lf 990899680496549956) (lf 1138699)) (node (lf 8707709976289488437388) (lf 981886979388424220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 9371981919621785370682) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 828747003227209740) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 1026915281966759980) (lf 8117414160427787976742) (lf 10403111059)) (node (lf 101716973740197) (lf 9371765739143089799212) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 9372081021903331885156) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800679) (lf 828747003361427470) (lf 8523800679) (lf 8523800679))) (node (node (lf 51131384569869) (lf 1144014369970962486) (lf 999913472794493008) (lf 51131384569869)) (node (lf 33539064438813) (lf 8043699246124900122670) (lf 33539064438813) (lf 33539064438813)) (node (lf 122060556337312) (lf 124805576867876) (lf 122060556337312) (lf 122060556337312)) (node (lf 3211529) (lf 1044919785878257684) (lf 3211529) (lf 3211529))) (node (node (lf 2751782949) (lf 1135033558861054054) (lf 2751782949) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 9372080995515052818484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 124806918504504) (lf 909421) (lf 909421)) (node (lf 3359035) (lf 7674674279463350894614) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 7305757412386998288406) (lf 155655)) (node (lf 3825541157) (lf 1135039056419192944) (lf 3825541157) (lf 3825541157)) (node (lf 1035937878814244998) (lf 8486340043499488362550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909411) (lf 1022425979681292348) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 3473779) (lf 990906277566316624) (lf 13624254603)) (node (lf 25841409253391) (lf 1144016568389681180) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232238784583) (lf 981896874993238092) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584161841) (lf 999883789067599884) (lf 7584161841) (lf 7584161841))) (node (node (lf 7748434236364146507923) (lf 1135001672419213319) (lf 999890383050309670) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 8412553061706957799468) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951430) (lf 1022395190134030348) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 84671925518350) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612439) (lf 981886982408585274) (lf 1044957166320730200) (lf 6375612439)) (node (lf 68723570810909) (lf 981880382318821422) (lf 68723570810909) (lf 68723570810909)) (node (lf 843875) (lf 124807187480636) (lf 843875) (lf 843875)) (node (lf 3178765) (lf 720657310145576980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3457359) (lf 8191345243114743496726) (lf 1597579)) (node (lf 1400875) (lf 94563234840604) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 8412679167994082541622) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 1044959921408114758) (lf 1859787) (lf 1859787))) (node (node (lf 112711552868493) (lf 3441023) (lf 7674638256163890004000) (lf 112711552868493)) (node (lf 26941189365777) (lf 1035945568885194780) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027432137) (lf 8855473095452583051340) (lf 14027432137) (lf 14027432137)) (node (lf 1085497268139327664) (lf 6936768482219049484300) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 84023517546404981246148614) (lf 1035923580733145134) (lf 8560181059691454447664) (lf 84023517546404981246148614)) (node (lf 11437512781245968597014) (lf 8412679162496524402732) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 122610245001371) (lf 1022438071088152588) (lf 122610245001371) (lf 122610245001371)) (node (lf 7047159865) (lf 6789194530728616263694) (lf 7047159865) (lf 7047159865))) (node (node (lf 12013838499) (lf 1035940073541779532) (lf 12013838499) (lf 12013838499)) (node (lf 2089147) (lf 9298185929530488422446) (lf 2089147) (lf 2089147)) (node (lf 9003074085041039229092) (lf 1022420480244023328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490077) (lf 7674692292762348781588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3359067) (lf 990882088310505508) (lf 319495)) (node (lf 1417261) (lf 1080959575597105180) (lf 1417261) (lf 1417261)) (node (lf 981896882577490058) (lf 9372080996614564446262) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315497005) (lf 6493893502061884063756) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 9060335644) (lf 8191291205416773091360) (lf 1140973581)) (node (lf 16174686353) (lf 1135039055815114780) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 1144039658134208590) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 891789697939456012) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 1035926879268028468) (lf 8560181064089500958776) (lf 3825475609)) (node (lf 1515577) (lf 9372080991117006307372) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 124804099932174) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054703836) (lf 891790797451083790) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692565667) (lf 981902375571374166) (lf 125905692565667) (lf 125905692565667)) (node (lf 12416589985) (lf 8043618184630142189620) (lf 12416589985) (lf 12416589985)) (node (lf 135805189808295) (lf 1022439172210409508) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309863) (lf 891797398681600022) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3424615) (lf 101165405241400) (lf 1187973)) (node (lf 97318390243469) (lf 100060793061404) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 8855401027962940342330) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 8191020978444014092300) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 783720902088310828) (lf 6936768496512700645414) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 8855247897879028072492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134155184144532) (lf 9371972930014716657754) (lf 134155184144532) (lf 134155184144532)) (node (lf 16980549861) (lf 5903633721598635327502) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983751221386) (lf 981884783251111990) (lf 1044938474623008828) (lf 981886983751221386)) (node (lf 11585104750433446281258) (lf 9371765740242601426990) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8523604047) (lf 1022418280549646358) (lf 8523604047) (lf 8523604047)) (node (lf 211114689265776) (lf 8117243013746342936596) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 88859811084653856798556166) (lf 1144034161180262490) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 8855419039062914973748) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404901) (lf 1022425978875985968) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424565) (lf 747680007421476886) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 8191201127926667378710) (lf 548899)) (node (lf 7046897705) (lf 1144046255673950320) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 918834384776822838) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1022439173821022268) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 3449251) (lf 122056126218328) (lf 11476885643)) (node (lf 11142328842871013425166) (lf 1026932871938015260) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 43435743043599) (lf 8043744298613848326220) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074449) (lf 6936696424625011425292) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182728842672787832836) (lf 810743599364210734) (lf 7305739412282139934768) (lf 10182728842672787832836)) (node (lf 134702322458773) (lf 9371783753541599313964) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553853078) (lf 137999045197836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 6125039686479826386958) (lf 16577781975) (lf 16577781975))) (node (node (lf 157236471267350) (lf 1035930177937129530) (lf 157236471267350) (lf 157236471267350)) (node (lf 12685107381) (lf 8043744282121173909550) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 15234973784) (lf 1859747) (lf 1859747)) (node (lf 3326221) (lf 7674584206371291693076) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 792721505682587680) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1080958476085461020) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 8412697182392592056374) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 1044959922079203408) (lf 1663147) (lf 1663147))) (node (node (lf 918828891447050372) (lf 3342721) (lf 6936804522011184791584) (lf 918828891447050372)) (node (lf 11216124826914660876304) (lf 1026940568519524380) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948553) (lf 981902372551442510) (lf 16174948553) (lf 16174948553)) (node (lf 974947) (lf 6936804511016068513804) (lf 974947) (lf 974947))) (node (node (lf 819738705199775878) (lf 1080959577141149742) (lf 1044931877553242160) (lf 819738705199775878)) (node (lf 12416639143) (lf 8855419034664868462636) (lf 12416639143) (lf 12416639143)) (node (lf 9224362949183415074970) (lf 1022399588314824718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007675) (lf 8560081961807954444302) (lf 1007675) (lf 1007675))) (node (node (lf 29140078338083) (lf 1144026464598868044) (lf 29140078338083) (lf 29140078338083)) (node (lf 12550856879) (lf 9371981913024715604014) (lf 12550856879) (lf 12550856879)) (node (lf 1892455) (lf 124805307891744) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 8560136008302017871892) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1368199) (lf 3490139) (lf 990883187822133286) (lf 1368199)) (node (lf 59927477755949) (lf 837768490630152220) (lf 59927477755949) (lf 59927477755949)) (node (lf 42336231399437) (lf 8412634134196832010298) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 8117206980551277395980) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 125353386082332) (lf 8560280130087163756576) (lf 2214731789)) (node (lf 3959857203) (lf 6715398563727063498796) (lf 3959857203) (lf 3959857203)) (node (lf 14832787653) (lf 1144052852273938510) (lf 14832787653) (lf 14832787653)) (node (lf 2056403) (lf 1044912086343942156) (lf 2056403) (lf 2056403))) (node (node (lf 10805780631) (lf 1135006071204577332) (lf 999900278654959672) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 810743595673223214) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353229) (lf 1022405086275698708) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 936826793724870670) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229469349) (lf 1080981567373705302) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277955) (lf 9371783757939645825076) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 1022420480646676518) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522861) (lf 999883789738688534) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3359083) (lf 891816090647707708) (lf 1253521)) (node (lf 130303739076749) (lf 1035927976698888220) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 9298140900131284402234) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 8117243009348296425484) (lf 8523735087) (lf 8523735087))) (node (node (lf 7674638256168252850316) (lf 837764097616855084) (lf 7674674288259443916838) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 7527091331768779194412) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 9298239996915272777818) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 8117243010447808053262) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521685) (lf 1080963973643681797) (lf 1044942872669519940) (lf 51129505521685)) (node (lf 12550824091) (lf 8043618181331607306286) (lf 12550824091) (lf 12550824091)) (node (lf 140202699612375) (lf 124804636803094) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293443) (lf 792718206745051156) (lf 3293443) (lf 3293443))) (node (node (lf 127005875298467) (lf 1080989263955099748) (lf 127005875298467) (lf 127005875298467)) (node (lf 15369576645) (lf 8855464075059188760628) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388457) (lf 1022439173015715888) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 6936768487716607623190) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 8191246163922941165590) (lf 1335429)) (node (lf 15637749927) (lf 1144052852743716988) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 8855355989767643299894) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 124807723810884) (lf 1941731) (lf 1941731))) (node (node (lf 24740957921293) (lf 3391869) (lf 1044957169676255326) (lf 24740957921293)) (node (lf 97318524477583) (lf 117653516173340) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 9298122895628379537484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856689) (lf 8117288045344570212364) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147925139) (lf 837765197262700590) (lf 8560118009296671146032) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 8855355984270085161004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357961290) (lf 1022413881831981068) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974953) (lf 7674566188674247294990) (lf 974953) (lf 974953))) (node (node (lf 2214830105) (lf 1135009369739460666) (lf 2214830105) (lf 2214830105)) (node (lf 139100906021045) (lf 9371909855430677545006) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 122056126259294) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 7674638249566820237332) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3424599) (lf 891800697484918816) (lf 303109)) (node (lf 11745468587) (lf 819750793317302300) (lf 11745468587) (lf 11745468587)) (node (lf 5302214723) (lf 8486529194683838267446) (lf 5302214723) (lf 5302214723)) (node (lf 8389533805) (lf 1022439175968505948) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301739535) (lf 95666571690012) (lf 8191183119025716002848) (lf 5301739535)) (node (lf 132503030849709) (lf 1144034160575987740) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 1135024762163740750) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 8560117989505461846028) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 1144009971924451374) (lf 7674692312553558081592) (lf 1253401)) (node (lf 135802102669479) (lf 8855464070661142249516) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398229021) (lf 1022407284896333838) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056379) (lf 828740402667782158) (lf 2056379) (lf 2056379))) (node (node (lf 55528357437477) (lf 126452897726542) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548465) (lf 6863008549512073887796) (lf 1548465) (lf 1548465)) (node (lf 108203214782563297027211302) (lf 1022408385884373028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 8191345242015231868948) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3514795) (lf 846773497304154160) (lf 598033)) (node (lf 90673421238059478307651596) (lf 981883680853491740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59929625501773) (lf 9371864826031473524794) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980484301) (lf 6051198665889813790732) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436088337) (lf 131948911755271) (lf 6936768495413189017636) (lf 5436088337)) (node (lf 12550840499) (lf 7895990184446622285868) (lf 12550840499) (lf 12550840499)) (node (lf 14832672917) (lf 9371972927815693402198) (lf 14832672917) (lf 14832672917)) (node (lf 9224480056518695862450) (lf 693635716005134350) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 1144013270459334708) (lf 8560289150480558047288) (lf 12416458905)) (node (lf 12416639129) (lf 6863008546213539004462) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 1022420479438716948) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114783983) (lf 1044913185855569934) (lf 17114783983) (lf 17114783983))) (node (node (lf 8412526037914533249156) (lf 1026940570734198874) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 8412634130898297126964) (lf 14161600707) (lf 14161600707)) (node (lf 7047274597) (lf 124805710544934) (lf 7047274597) (lf 7047274597)) (node (lf 3506479) (lf 720658409657204758) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1646745) (lf 3506539) (lf 999902481704796220) (lf 1646745)) (node (lf 8707655931444491223180) (lf 918836583665713180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 9371972912422530613306) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 738675010679635980) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 963864887317676076) (lf 7305757421183091310630) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 8412535047308448284716) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215151126) (lf 9371981942711529554020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974951) (lf 738675010813853710) (lf 974951) (lf 974951))) (node (node (lf 33537050976269) (lf 1135007170581987382) (lf 8191345269503022563398) (lf 33537050976269)) (node (lf 33539064504365) (lf 9297996778346138517550) (lf 33539064504365) (lf 33539064504365)) (node (lf 14966988961) (lf 1044959918186889238) (lf 14966988961) (lf 14966988961)) (node (lf 3547567) (lf 84672328171540) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707362447494) (lf 1144039658738401380) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 56630687899719) (lf 9371981916323250487348) (lf 56630687899719) (lf 56630687899719)) (node (lf 1049465172316979368) (lf 1022424879901212728) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227961) (lf 8560081966206000955414) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 8560226081394077073430) (lf 1335431)) (node (lf 12416589993) (lf 810742494416699420) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 1026920777310126134) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 1022431477910601798) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 8117315077937450762272) (lf 81000834017446539126980612)) (node (lf 11745419407) (lf 131948912164892) (lf 11745419407) (lf 11745419407)) (node (lf 62127843434573) (lf 9371927886321861476428) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 6936714439023520940044) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5838675991) (lf 963865986829303854) (lf 846773492874969136) (lf 5838675991)) (node (lf 31339772698647) (lf 1026915279751987244) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002698) (lf 1022424876948422668) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 958521) (lf 8560009904213916385294) (lf 958521) (lf 958521))) (node (node (lf 1319057) (lf 963882479503720524) (lf 1319057) (lf 1319057)) (node (lf 139100905971885) (lf 9298140893534214635566) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644037) (lf 1022407286104293408) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293461) (lf 7674674278363839266836) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1351813) (lf 3211609) (lf 999887088542007328) (lf 1351813)) (node (lf 12550791339) (lf 963865983540641820) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 8855473083357955145782) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 5534662810227242549260) (lf 7315693645) (lf 7315693645))) (node (node (lf 79174434898054) (lf 100064618266652) (lf 8191201133424225517600) (lf 79174434898054)) (node (lf 11879686289) (lf 1144039658134208540) (lf 11879686289) (lf 11879686289)) (node (lf 1794259) (lf 1135026961187029070) (lf 1794259) (lf 1794259)) (node (lf 2056437) (lf 8191201122429109239820) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 918833288956182580) (lf 8560136028093227171896) (lf 5972893719)) (node (lf 12282290327) (lf 9298194935630231552044) (lf 12282290327) (lf 12282290327)) (node (lf 1810651) (lf 882783598934523918) (lf 1810651) (lf 1810651)) (node (lf 8389501021) (lf 7674692289463813898254) (lf 8389501021) (lf 8389501021))) (node (node (lf 88255274414894044227608580) (lf 138547391594574) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1450145) (lf 9371765743541136310324) (lf 1450145) (lf 1450145)) (node (lf 135805324288199) (lf 1022424878559035428) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260709) (lf 792718206879268886) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3457381) (lf 999895884635029552) (lf 1187975)) (node (lf 97318390292621) (lf 1135006070465789980) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 1080966172667134010) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 7231790286609372577804) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 138546786828295) (lf 7674692301558441803812) (lf 11879456911)) (node (lf 12282388643) (lf 9371729710346070769708) (lf 12282388643) (lf 12282388643)) (node (lf 120960373522580) (lf 9372026971011221946454) (lf 120960373522580) (lf 120960373522580)) (node (lf 958517) (lf 666610816082149390) (lf 958517) (lf 958517))) (node (node (lf 102264984453258) (lf 918834388602028086) (lf 8117504244514963456060) (lf 102264984453258)) (node (lf 1531963) (lf 8043600166933097791534) (lf 1531963) (lf 1531963)) (node (lf 8523604059) (lf 1044959918052671508) (lf 8523604059) (lf 8523604059)) (node (lf 1040509) (lf 5903633724897170210836) (lf 1040509) (lf 1040509))) (node (node (lf 56628003282983) (lf 1080983766396960858) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940559313576148996) (lf 1080962874132250676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274569) (lf 1022418282294476848) (lf 7047274569) (lf 7047274569)) (node (lf 3260721) (lf 6936714444521079078934) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1006739467) (lf 3482023) (lf 108861986635846) (lf 1006739467)) (node (lf 1433647) (lf 1026922976333217820) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 9298239979323086733370) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144046262788341934) (lf 846761401736724492) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013723795) (lf 1026915279751708679) (lf 8191201136722760400934) (lf 12013723795)) (node (lf 101716973740181) (lf 7527109346167288709164) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631447) (lf 9298240003512342544486) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 846761401870942222) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478164998020239958036) (lf 102263507501114) (lf 1044949469739286608) (lf 10478164998020239958036)) (node (lf 68723570860077) (lf 8486421103894734667822) (lf 68723570860077) (lf 68723570860077)) (node (lf 14899970208) (lf 124805711085606) (lf 14899970208) (lf 14899970208)) (node (lf 3227913) (lf 6493974571253223391252) (lf 3227913) (lf 3227913))) (node (node (lf 3288670247) (lf 1135033558995271782) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 7527109351664846848054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 1022438074040942648) (lf 893027) (lf 893027)) (node (lf 3391803) (lf 828744800714293270) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286727) (lf 3244349) (lf 7674692293861860409366) (lf 286727)) (node (lf 7046766629) (lf 1135039055815114759) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 8855274924974350483510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 1022431477239513148) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 3506547) (lf 999913476821074000) (lf 10403045515)) (node (lf 61026049777679) (lf 112155421147164) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 1080976068271784012) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129454063665) (lf 1044919785341386764) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 1135001673158066220) (lf 1044926379995103270) (lf 1220629)) (node (lf 101716973625493) (lf 8486340038001930223660) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917328870719638) (lf 1022398488668962828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783975) (lf 990876589947060238) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612431) (lf 1026922978548154426) (lf 8560289170271767347292) (lf 6375612431)) (node (lf 68723570745373) (lf 1026916379263615022) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876195) (lf 124807724351556) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 8117288049742616723476) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3490127) (lf 8560280124589605617686) (lf 1335443)) (node (lf 3154485291) (lf 963864884028997660) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 8855401025763917086774) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 1044943973456347206) (lf 1859755) (lf 1859755))) (node (node (lf 774698310208405636) (lf 3473791) (lf 8117360113933724549152) (lf 774698310208405636)) (node (lf 62125695688749) (lf 1080981565829988380) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948557) (lf 9298239989218691383372) (lf 16174948557) (lf 16174948557)) (node (lf 958563) (lf 7674638245168773726220) (lf 958563) (lf 958563))) (node (node (lf 118207768879251) (lf 1035923580867362862) (lf 8117504237917893689392) (lf 118207768879251)) (node (lf 11437512780695877238806) (lf 9298122878036193493036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675210) (lf 1022439170599796748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1024123) (lf 6936768483318561112078) (lf 1024123) (lf 1024123))) (node (node (lf 12013854883) (lf 1080976069681348684) (lf 12013854883) (lf 12013854883)) (node (lf 1499311) (lf 9371972905825460846638) (lf 1499311) (lf 1499311)) (node (lf 8707908163813707907236) (lf 1022424878290599968) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522845) (lf 846758099712180244) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3391835) (lf 999889287565262884) (lf 581639)) (node (lf 33538393350181) (lf 1135002771930857500) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 918836583800078394) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 6936615359831718608908) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 117656804573212) (lf 990879885126467616) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 1144046255204073500) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 1135033558256894030) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 8117459182130410602508) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 1080962875541815348) (lf 8117504242315940200504) (lf 5972959257)) (node (lf 3825655861) (lf 6715425586424339398702) (lf 3825655861) (lf 3825655861)) (node (lf 139103053766861) (lf 1022438071222370318) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548161054703804) (lf 8117459183229922230286) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125906229436579) (lf 1026938371710943318) (lf 125906229436579) (lf 125906229436579)) (node (lf 103366442483872) (lf 8486340042399976734772) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870068535266394310) (lf 1044959919126413348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375405) (lf 936833394955386902) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3457383) (lf 990893083426783288) (lf 1253509)) (node (lf 130304007577765) (lf 963870381587218460) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 9298122885732774887482) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 8559955859918876213260) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 810742499852582956) (lf 8560081975002093977638) (lf 11879587985)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8855473103149164445786) (lf 1761367) (lf 1761367)) (node (lf 2072821) (lf 6789077437138304417806) (lf 2072821) (lf 2072821))) (node (node (lf 981886983751221386) (lf 981884783385329718) (lf 8191345264005464424508) (lf 981886983751221386)) (node (lf 1414197357163462698) (lf 7527109347266800336942) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14967070935) (lf 1022420479572934678) (lf 14967070935) (lf 14967070935)) (node (lf 3162371) (lf 8191029990041315360788) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 1035953267547095140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369543875) (lf 9298140896832749518900) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404873) (lf 1022431476434206768) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473717) (lf 8117315072439892623382) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 8560136009401529499670) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1144046255204073479) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 7896125297933001785398) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 1044959920737026108) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 3187075) (lf 127553684439128) (lf 13624369291)) (node (lf 11142328842320922066958) (lf 1080976068271767580) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 52232104501263) (lf 8412679180088710447180) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192074417) (lf 7305631306099873546252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182836929063844724740) (lf 819750798618968110) (lf 7674674293757002055728) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 7896125292435443646508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 1022405085738827788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 6493974567954688507918) (lf 16577781943) (lf 16577781943))) (node (node (lf 157236471267342) (lf 1080966174076698682) (lf 157236471267342) (lf 157236471267342)) (node (lf 12685107373) (lf 8412679163596036030510) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 16845586520) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 8117306064141126238228) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3342673) (lf 828750302701617184) (lf 1089541)) (node (lf 3154468875) (lf 1135001672419213340) (lf 3154468875) (lf 3154468875)) (node (lf 1663051) (lf 8855419040162426601526) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 124809334456408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918828891648401540) (lf 138547525812229) (lf 7305739403486046912544) (lf 918828891648401540)) (node (lf 97318524526761) (lf 1035947767908483100) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948497) (lf 1026938369496236110) (lf 16174948497) (lf 16174948497)) (node (lf 974931) (lf 7231952416195958210572) (lf 974931) (lf 974931))) (node (node (lf 963853893275631750) (lf 1135002772535476270) (lf 8560280138883256778800) (lf 963853893275631750)) (node (lf 12416639127) (lf 9298140892434703007788) (lf 12416639127) (lf 12416639127)) (node (lf 9224371956382669815962) (lf 124804905680910) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072827) (lf 6936804512115580141582) (lf 2072827) (lf 2072827))) (node (node (lf 55528357404707) (lf 117656804573262) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114259631) (lf 9298239972726016966702) (lf 17114259631) (lf 17114259631)) (node (lf 57731273252903) (lf 1022438072430329888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490079) (lf 8117459186528457113620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1630343) (lf 3539291) (lf 999890387076890662) (lf 1630343)) (node (lf 33538124849165) (lf 918833285130780700) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688525) (lf 8486421110491804434490) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484325) (lf 8559928838321111941132) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 126450682527751) (lf 8560289137286418513952) (lf 3288473613)) (node (lf 3959873587) (lf 6862972516317008347180) (lf 3959873587) (lf 3959873587)) (node (lf 14832787605) (lf 8855419057754612645974) (lf 14832787605) (lf 14832787605)) (node (lf 1859795) (lf 8191345237617185357836) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 1144013269854748677) (lf 1044936275599753272) (lf 12416393367)) (node (lf 12416639157) (lf 8855247898978539700270) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 1022407285298987028) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 8191291195521168441358) (lf 2089087) (lf 2089087))) (node (node (lf 125906229502117) (lf 1135024762768031830) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 918833285265195060) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 1022424878693253158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408175) (lf 1044919786012475414) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384593) (lf 3391851) (lf 936852086921494588) (lf 1384593)) (node (lf 130304812884109) (lf 1080963973643681820) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 9371927876426256826426) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 8191029985643268849676) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 837764097751072812) (lf 828753596807315494) (lf 1204243)) (node (lf 33538661720085) (lf 819749695416352812) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 9372026973210245202010) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007221) (lf 8191029986742780477454) (lf 2007221) (lf 2007221))) (node (node (lf 33537319477261) (lf 1080963975053443126) (lf 990900775847395398) (lf 33537319477261)) (node (lf 12550758555) (lf 8412553062806469427246) (lf 12550758555) (lf 12550758555)) (node (lf 139652943790294) (lf 1022438071759241238) (lf 139652943790294) (lf 139652943790294)) (node (lf 3416479) (lf 828747003764080660) (lf 3416479) (lf 3416479))) (node (node (lf 6715398561535624495238) (lf 1135032459349426276) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369609413) (lf 9371972909123995729972) (lf 15369609413) (lf 15369609413)) (node (lf 1080992019110461640) (lf 1044959919931719728) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473719) (lf 7674638250666331865110) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 8560181045397803286550) (lf 1597573)) (node (lf 11879653541) (lf 1144052852273938439) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 9298077847537477845046) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 1022438074846249028) (lf 2056429) (lf 2056429))) (node (node (lf 42334217805837) (lf 3416479) (lf 6789140497428692369440) (lf 42334217805837)) (node (lf 11879702671) (lf 119852807864348) (lf 11879702671) (lf 11879702671)) (node (lf 100949364644900102929432590) (lf 9371909871923351961676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057660081) (lf 8191075021639542636556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147957909) (lf 918829990421299246) (lf 7231970450385677025328) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 9298077842039919706156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696389844770185298) (lf 1022418279878557708) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 974937) (lf 720654011610693646) (lf 974937) (lf 974937))) (node (node (lf 2214830097) (lf 1144016568860000314) (lf 2214830097) (lf 2214830097)) (node (lf 12685058221) (lf 8412697177994545545262) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076771388835266596) (lf 124809469182046) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 8117360107336654782484) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3473751) (lf 936836693758705696) (lf 565253)) (node (lf 11611234467) (lf 837765192095219740) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 8855464076158700388406) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 1044959922884509788) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301985295) (lf 98964972404764) (lf 8560118000500578123808) (lf 5301985295)) (node (lf 16174686383) (lf 1035953265466703900) (lf 16174686383) (lf 16174686383)) (node (lf 6107586627) (lf 1144031961552699470) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 7674692288364302270476) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 819754097153851444) (lf 846777890921480248) (lf 1677910037)) (node (lf 135802102669463) (lf 9298185928430976794668) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605853) (lf 1022408384407977998) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 8117396132835138928654) (lf 2072701) (lf 2072701))) (node (node (lf 55528894341157) (lf 131950321729614) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548449) (lf 7527091336166825705524) (lf 1548449) (lf 1548449)) (node (lf 135805726957799) (lf 1022413883442593828) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277089) (lf 8560280123490093989908) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335897) (lf 3375461) (lf 936845489851727920) (lf 335897)) (node (lf 90673421238057828838834188) (lf 1026919677798285340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140365) (lf 963872580610670650) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484269) (lf 6493920523659648335884) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219409) (lf 131950455947292) (lf 6936804524210208047140) (lf 5436219409)) (node (lf 12148170915) (lf 8043564137036567134252) (lf 12148170915) (lf 12148170915)) (node (lf 16443482261) (lf 8855473100950141190230) (lf 16443482261) (lf 16443482261)) (node (lf 2007157) (lf 5903624714399380570126) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635278484) (lf 837769595174993974) (lf 8560172059089269456956) (lf 828750302635278484)) (node (lf 12416622761) (lf 7527091332868290822190) (lf 12416622761) (lf 12416622761)) (node (lf 6376087639) (lf 1022424877485293588) (lf 6376087639) (lf 6376087639)) (node (lf 17114783967) (lf 8560280120191559106574) (lf 17114783967) (lf 17114783967))) (node (node (lf 8412526040113556504708) (lf 1026940570868416602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 8855355988668131672116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 1022438072832983078) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522863) (lf 8117288050842128351254) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646761) (lf 3539307) (lf 1044938477978583100) (lf 1646761)) (node (lf 8707709976289488486540) (lf 102259816349724) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 8855473085556978401338) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 747682209934393356) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 981879285827190828) (lf 7674692302657953431590) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 8855256905078282829868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215052822) (lf 9298240002412830916708) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974935) (lf 747682210068611086) (lf 974935) (lf 974935))) (node (node (lf 51129237020685) (lf 1135007170716205110) (lf 8560289158177139441734) (lf 51129237020685)) (node (lf 33539064504349) (lf 9371783754641110941742) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832771233) (lf 124805308432416) (lf 14832771233) (lf 14832771233)) (node (lf 3383707) (lf 990876590349713428) (lf 3383707) (lf 3383707))) (node (node (lf 8486322024707295297670) (lf 1080990363332509798) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151012419) (lf 9298239976024551850036) (lf 56630151012419) (lf 56630151012419)) (node (lf 1080992019110232232) (lf 1022425979412856888) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3277113) (lf 6936804516513626652694) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 990874387568328726) (lf 1597575)) (node (lf 15637815465) (lf 819749693805658140) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1080963973643878454) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 124807858028614) (lf 2056431) (lf 2056431))) (node (node (lf 81000834017453136398098436) (lf 3539325) (lf 8191102054232423186464) (lf 81000834017453136398098436)) (node (lf 16040452239) (lf 138546787237916) (lf 16040452239) (lf 16040452239)) (node (lf 12396576851988690042896) (lf 8486529206778466173004) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8892402629997261095088) (lf 7674584201973245181964) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3691175955) (lf 981880385204600878) (lf 8117414165925346115632) (lf 3691175955)) (node (lf 11437512781245968695334) (lf 1080958476085739564) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610379350171) (lf 1022425976460066828) (lf 122610379350171) (lf 122610379350171)) (node (lf 860249) (lf 7674584203072756809742) (lf 860249) (lf 860249))) (node (node (lf 1335331) (lf 981896877879017548) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913260) (lf 9371927869829187059758) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134705812644005) (lf 1022408385615937568) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326229) (lf 8117396136133673811988) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3227993) (lf 1044923084815794208) (lf 1613957)) (node (lf 12550758563) (lf 981880382318559260) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 9298194941127789690934) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 693632417335984140) (lf 7315693613) (lf 7315693613))) (node (node (lf 95667176464518) (lf 102263507337244) (lf 8560136014899087638560) (lf 95667176464518)) (node (lf 16174686381) (lf 1080990361923141660) (lf 16174686381) (lf 16174686381)) (node (lf 1728707) (lf 1144034160575987790) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 8560136003903971360780) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 963869285229969460) (lf 891813887195267128) (lf 2214797333)) (node (lf 16577388711) (lf 9371981911925203976236) (lf 16577388711) (lf 16577388711)) (node (lf 14832853197) (lf 1022424877082640398) (lf 14832853197) (lf 14832853197)) (node (lf 8389500989) (lf 846754801177296910) (lf 8389500989) (lf 8389500989))) (node (node (lf 95119098552483) (lf 138546787237895) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685090993) (lf 7527109350565335220276) (lf 12685090993) (lf 12685090993)) (node (lf 135805324288167) (lf 1022431475628900388) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162407) (lf 828747003898298390) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3539301) (lf 1044931880908816432) (lf 1253511)) (node (lf 95119232770189) (lf 1144013269854748700) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 1135009369000886330) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 7305577262904345001996) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940559) (lf 138547525812252) (lf 8117414159328276348964) (lf 14026940559)) (node (lf 12282388627) (lf 6862999537914772619308) (lf 12282388627) (lf 12282388627)) (node (lf 134155184259220) (lf 9372081014206750490710) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389566565) (lf 8117234003248553295886) (lf 8389566565) (lf 8389566565))) (node (node (lf 119857170497674) (lf 100064618463286) (lf 8560226102284798001212) (lf 119857170497674)) (node (lf 11585104750433446281258) (lf 8412535048407959912494) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 69825364418639) (lf 124804905746454) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523849841) (lf 6789077440436839301140) (lf 8523849841) (lf 8523849841))) (node (node (lf 56628003266595) (lf 1135026961791287386) (lf 56628003266595) (lf 56628003266595)) (node (lf 11953940561512800755716) (lf 1135006070466002996) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047274537) (lf 1022420481317765168) (lf 7047274537) (lf 7047274537)) (node (lf 3309873) (lf 8117306065240637866006) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9597722763) (lf 3359091) (lf 990900780008177734) (lf 9597722763)) (node (lf 26941189349415) (lf 1035930175722176540) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 9372026955618059157562) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 936833394284298252) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1035922481355735084) (lf 8560136018197622521894) (lf 14161207443)) (node (lf 103915996995733) (lf 837764093925867564) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068487) (lf 9372026979807314968678) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800631) (lf 882790198889971726) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020239958028) (lf 102263641718842) (lf 8560280156475442823248) (lf 10478164998020239958028)) (node (lf 68723570860061) (lf 9298077843139431333934) (lf 68723570860061) (lf 68723570860061)) (node (lf 14899871904) (lf 124806382174256) (lf 14899871904) (lf 14899871904)) (node (lf 3260681) (lf 6789122476433113088020) (lf 3260681) (lf 3260681))) (node (node (lf 3825541159) (lf 1144040758115811430) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 837769591484006454) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007725) (lf 1022439173552586808) (lf 1007725) (lf 1007725)) (node (lf 3440955) (lf 8117396137233185439766) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155659) (lf 3309885) (lf 846759199223808022) (lf 155659)) (node (lf 3825606697) (lf 1135039056553410672) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575462789254) (lf 9297996782744185028662) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909355) (lf 124807186939964) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 3539315) (lf 1044949473094860880) (lf 11476787339)) (node (lf 11142328842871013457958) (lf 963882476215304220) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 44535523106831) (lf 1135019264605536332) (lf 44535523106831) (lf 44535523106831)) (node (lf 7583965233) (lf 6493974566855176880140) (lf 7583965233) (lf 7583965233))) (node (node (lf 29139004497941) (lf 1144008872278605868) (lf 8560280133385698639910) (lf 29139004497941)) (node (lf 134702591025317) (lf 8855274919476792344620) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951382) (lf 1022399588180606988) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783959) (lf 999883789201817614) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375530511) (lf 1026922978682372154) (lf 6375530511) (lf 6375530511)) (node (lf 11658900734477227950124) (lf 1135002771931119662) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1892579) (lf 124807858569286) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 8191075026037589147668) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3539279) (lf 8560289131788860375062) (lf 1597587)) (node (lf 3959791659) (lf 981879282806915100) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 9298122883533751631926) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 124808529117264) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 3506559) (lf 8191147090228696973344) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 1135024762163740700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 9372026965513663807564) (lf 14027432081) (lf 14027432081)) (node (lf 958547) (lf 8117360102938608271372) (lf 958547) (lf 958547))) (node (node (lf 118209782161559) (lf 1080959575597105157) (lf 8191291214212866113584) (lf 118209782161559)) (node (lf 12416639155) (lf 9371909854331165917228) (lf 12416639155) (lf 12416639155)) (node (lf 9224371956933029675162) (lf 1044959917515800588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040507) (lf 7674638246268285353998) (lf 1040507) (lf 1040507))) (node (node (lf 8338730055520019054755) (lf 1135019265209892940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 2089143) (lf 8855473078959908634670) (lf 2089143) (lf 2089143)) (node (lf 9003056068993060733092) (lf 1022425977802244128) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408159) (lf 8117414150532183326740) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1171591) (lf 3440987) (lf 828753601236500518) (lf 1171591)) (node (lf 26941055082509) (lf 1144009971319816220) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 7896125300132025040954) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980517101) (lf 7674485122781442850828) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 119855693643804) (lf 999887084515426336) (lf 3288473615)) (node (lf 1466419) (lf 1144052852273938460) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1135039055815114830) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 8117504218126684389388) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 1080962875676033076) (lf 8560226100085774745656) (lf 5973155865)) (node (lf 3825655849) (lf 6862999539014284247086) (lf 3825655849) (lf 3825655849)) (node (lf 1810637) (lf 1044959917650018318) (lf 1810637) (lf 1810637)) (node (lf 1139548161054572732) (lf 8191246159524894654478) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 99517413531813) (lf 1035945571099918422) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 8855274923874838855732) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 1022413883576811558) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440941) (lf 84672462389270) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384581) (lf 3506535) (lf 999900282681540664) (lf 1384581)) (node (lf 103915728511117) (lf 981884780365135900) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 8486484160886587736122) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 693636815382560780) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 819749699107340332) (lf 6936804525309719674918) (lf 14027071633)) (node (lf 33538930286629) (lf 9371756731943835041836) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 9298194960918998990938) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 6936651389728249266190) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 1026920779524898870) (lf 8560280145480326545468) (lf 18143888187405)) (node (lf 12685107355) (lf 837765193437495342) (lf 12685107355) (lf 12685107355)) (node (lf 17114587355) (lf 1022424877619511318) (lf 17114587355) (lf 17114587355)) (node (lf 3195139) (lf 720660612706992148) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952419553286) (lf 1035953267681312868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758963909) (lf 9371927873127721943092) (lf 13758963909) (lf 13758963909)) (node (lf 132506789404841) (lf 124806381633584) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359031) (lf 8560036930209727168534) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 8117450180428713984022) (lf 1138821)) (node (lf 11879653543) (lf 1144046255808168048) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 8043699250522946633782) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1022425980218163268) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 999920073890840668) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 1135019264605519900) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197523471) (lf 8486466156383682871372) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191877809) (lf 7674566187574735667212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190675) (lf 819750798753185838) (lf 8117396151526836600880) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 8043699245025388494892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205854838808) (lf 1022407284762116108) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577650871) (lf 6789122473134578204686) (lf 16577650871) (lf 16577650871))) (node (node (lf 157236471185422) (lf 1080966174210916410) (lf 157236471185422) (lf 157236471185422)) (node (lf 16980091067) (lf 8855401021365870575662) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 124809334964316) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 8117315071340380995604) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3359063) (lf 846764701211131936) (lf 106501)) (node (lf 3959775267) (lf 1144008871808172060) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 9298140897932261146678) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 124809468690520) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 94566925828124) (lf 828750298272432160) (lf 1171471)) (node (lf 11879702701) (lf 1080983764853276700) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823225868432) (lf 1035945568885194830) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974899) (lf 828739303156154380) (lf 974899) (lf 974899))) (node (node (lf 963870386017198214) (lf 1135002772669693998) (lf 7231970454783723536440) (lf 963870386017198214)) (node (lf 16577405111) (lf 9371927868729675431980) (lf 16577405111) (lf 16577405111)) (node (lf 1810525) (lf 137999045214222) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 7305739393590442262542) (lf 2089211) (lf 2089211))) (node (node (lf 55528894275619) (lf 119855827861582) (lf 55528894275619) (lf 55528894275619)) (node (lf 139650460467374) (lf 9372026949020989390894) (lf 139650460467374) (lf 139650460467374)) (node (lf 108203214782563847118798918) (lf 1022439171941974048) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522847) (lf 8560226080294565445652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204817) (lf 3195229) (lf 1044926383350677542) (lf 204817)) (node (lf 90671650296583557193433100) (lf 98961281417244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132727140421) (lf 8855355991966666555450) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 693635715870916620) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 126452897726492) (lf 6936723459416915230756) (lf 5435957261)) (node (lf 3691405347) (lf 7527055302971760164908) (lf 3691405347) (lf 3691405347)) (node (lf 14161584277) (lf 9298140915524447191126) (lf 14161584277) (lf 14161584277)) (node (lf 1859763) (lf 8560280119092047478796) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 1144013270325116980) (lf 8191345261806441168952) (lf 10805780629)) (node (lf 101717107974313) (lf 9297969756748374245422) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826911) (lf 1022408384810631188) (lf 1826911) (lf 1826911)) (node (lf 8523735135) (lf 990869989521817614) (lf 8523735135) (lf 8523735135))) (node (node (lf 6641602578041397330052) (lf 1135024762902249558) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 7896125296833490157620) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 1022425978204897318) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 6789122477532624715798) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646737) (lf 3441003) (lf 103364428496956) (lf 1646737)) (node (lf 6936768500368374268044) (lf 1135007169977434140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 8855464078357723643962) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 8559964867118130970636) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 918828891043889196) (lf 8117396146029278461990) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 7896026213243641315372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 9372081016405773746266) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 8559964868217642598414) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521677) (lf 1080963973643681799) (lf 999907975236354118) (lf 51129505521677)) (node (lf 9224218816401005428890) (lf 8486340039101441851438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967087313) (lf 1130524462816133142) (lf 14967087313) (lf 14967087313)) (node (lf 3482023) (lf 846761402273595412) (lf 3482023) (lf 3482023))) (node (node (lf 8486285992611741450374) (lf 1135032459483644004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 8855473082258443518004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461608) (lf 846777891659677752) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506487) (lf 792716003695263766) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 8117504223624242528278) (lf 1138823)) (node (lf 12416524453) (lf 1144052852877934716) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 9371864823832450269238) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 1022439174357893188) (lf 1941707) (lf 1941707))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 6789149504627947126816) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 125351037091868) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 8855419052257054507084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789224625) (lf 8560009903114404757516) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810731505810817156) (lf 918829990555516974) (lf 7305757426680649449520) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 9371864818334892130348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696389844770185290) (lf 846753702403866636) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 974905) (lf 8117288046444081840142) (lf 974905) (lf 974905))) (node (node (lf 1297054836503805968) (lf 1144016568994218042) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 16980091061) (lf 8486484154289517969454) (lf 16980091061) (lf 16980091061)) (node (lf 130307766132933) (lf 138003608715358) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227925) (lf 8560081965106489327636) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3490135) (lf 87971265708064) (lf 1155205)) (node (lf 12550774955) (lf 918829986595848220) (lf 12550774955) (lf 12550774955)) (node (lf 5302214667) (lf 9298185933928534933558) (lf 5302214667) (lf 5302214667)) (node (lf 7584194605) (lf 1044959923018727518) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723237347941498886) (lf 98965106622492) (lf 7674692299359418548256) (lf 81605370723237347941498886)) (node (lf 11879686313) (lf 1080989262411497500) (lf 11879686313) (lf 11879686313)) (node (lf 6107586579) (lf 1035947767908483150) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 846753701665669132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 819754097288069172) (lf 8117414170323392626744) (lf 2214797335)) (node (lf 12282388647) (lf 9371972904725949218860) (lf 12282388647) (lf 12282388647)) (node (lf 68725718491165) (lf 1022413881966198798) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389566557) (lf 8191183109130111352846) (lf 8389566557) (lf 8389566557))) (node (node (lf 88253503491431971867082756) (lf 131950455947342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1515697) (lf 8855256909476329340980) (lf 1515697) (lf 1515697)) (node (lf 131407277777095) (lf 1022418281489170468) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 720660612841209878) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598057) (lf 3391845) (lf 96767358730288) (lf 598057)) (node (lf 90673421238059478307602444) (lf 1035926877187244060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458639373) (lf 981886979388588090) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906480301) (lf 6789068428839538032652) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 138546786828293) (lf 7674674287159932289060) (lf 9731956877)) (node (lf 12148170899) (lf 8412499018511429255212) (lf 12148170899) (lf 12148170899)) (node (lf 16443285653) (lf 9298194958719975735382) (lf 16443285653) (lf 16443285653)) (node (lf 1024117) (lf 6936642382528994508814) (lf 1024117) (lf 1024117))) (node (node (lf 120409073868947) (lf 837769595309211702) (lf 891816086218522684) (lf 120409073868947)) (node (lf 12416622745) (lf 819750794927980590) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451407) (lf 124804502585364) (lf 69825364451407) (lf 69825364451407)) (node (lf 17114718431) (lf 8560289127390813863950) (lf 17114718431) (lf 17114718431))) (node (node (lf 8412526040113757855876) (lf 1035947770123173978) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 9298077846437966217268) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 1044926379995193382) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211569) (lf 8191075027137100775446) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7379454317793767374980) (lf 3285391) (lf 936856484968005700) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 963872580610506780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 9298194943326812946490) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 792718206208180236) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 1026915279751708677) (lf 846767995316830246) (lf 14161191059)) (node (lf 103916265447603) (lf 9297978762848117375020) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038389123694614) (lf 9372026978707803340900) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974903) (lf 792718206342397966) (lf 974903) (lf 974903))) (node (node (lf 51131384569877) (lf 1144014369836744758) (lf 990906273405534288) (lf 51131384569877)) (node (lf 68723570860085) (lf 7896125293534955274286) (lf 68723570860085) (lf 68723570860085)) (node (lf 14899970256) (lf 137999447965728) (lf 14899970256) (lf 14899970256)) (node (lf 3178761) (lf 999883789604470804) (lf 3178761) (lf 3178761))) (node (node (lf 1384489) (lf 1080990363466727526) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 9372026952319524274228) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992018976014504) (lf 1022431476971077688) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3309881) (lf 7305739397988488773654) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 999881586957287446) (lf 1204363)) (node (lf 15637881001) (lf 837764092583575580) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 1135007169977630774) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 1022438074980466758) (lf 1958091) (lf 1958091))) (node (node (lf 95117487743115) (lf 3383707) (lf 8560036935707285307424) (lf 95117487743115)) (node (lf 8781442908838841073806) (lf 139646433083420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226540187664) (lf 8855464088253328293964) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1085498367919390896) (lf 8117306059743079727116) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5838659603) (lf 981880385338818606) (lf 8191201142220318539824) (lf 5838659603)) (node (lf 11437512781245968695318) (lf 1135001672419491884) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 121510733439131) (lf 1022431474018287628) (lf 121510733439131) (lf 121510733439131)) (node (lf 860217) (lf 6789149494732342476814) (lf 860217) (lf 860217))) (node (node (lf 2617548835) (lf 981896878013235276) (lf 2617548835) (lf 2617548835)) (node (lf 1532087) (lf 8486529190285791756334) (lf 1532087) (lf 1532087)) (node (lf 128108474179749) (lf 1022413883174158368) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 8560117993903508357140) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3277145) (lf 828752501724872740) (lf 122887)) (node (lf 12550758539) (lf 1026916379263352860) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 9298239977124063477814) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 5903597691702104670220) (lf 8389501005) (lf 8389501005))) (node (node (lf 95667109314694) (lf 102263641554972) (lf 8117459193125526880288) (lf 95667109314694)) (node (lf 132503030833297) (lf 1135033558256893980) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728659) (lf 1080989262411497550) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 882782498684698636) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 981883683739484212) (lf 8117459206319666413624) (lf 3825410069)) (node (lf 16577388695) (lf 9298239971626505338924) (lf 16577388695) (lf 16577388695)) (node (lf 16980353243) (lf 1022425976594284558) (lf 16980353243) (lf 16980353243)) (node (lf 8389369917) (lf 8117414147233648443406) (lf 8389369917) (lf 8389369917))) (node (node (lf 99517145063587) (lf 138547525812302) (lf 99517145063587) (lf 99517145063587)) (node (lf 12685090977) (lf 837768491972378676) (lf 12685090977) (lf 12685090977)) (node (lf 128108608413863) (lf 124805576327204) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211559) (lf 846761402407813142) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3359079) (lf 846777895350665272) (lf 1384583)) (node (lf 103915460059277) (lf 837769590141796380) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301387) (lf 1144016568389845050) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211023) (lf 666609716570521612) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 139646903238684) (lf 8191201135623248773156) (lf 10805715085)) (node (lf 12550824099) (lf 810742496161595436) (lf 12550824099) (lf 12550824099)) (node (lf 134154513055892) (lf 8855464095949909688410) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389566517) (lf 8191020979543525720078) (lf 8389566517) (lf 8389566517))) (node (node (lf 119859250946194) (lf 963870384741597238) (lf 990895278289256508) (lf 119859250946194)) (node (lf 1414197357230645298) (lf 8855256906177794457646) (lf 1414197357230645298) (lf 1414197357230645298)) (node (lf 6376054863) (lf 1022405086409916438) (lf 6376054863) (lf 6376054863)) (node (lf 1040497) (lf 6936651393026784149524) (lf 1040497) (lf 1040497))) (node (node (lf 56628540203047) (lf 1135026961925505114) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495683) (lf 1144013269854961716) (lf 13490495683) (lf 13490495683)) (node (lf 7584161893) (lf 1130506872374657072) (lf 7584161893) (lf 7584161893)) (node (lf 3326257) (lf 6789149499130388987926) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10403029131) (lf 3391859) (lf 999907979262935110) (lf 10403029131)) (node (lf 26941189316623) (lf 1080966172666970140) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 9372080998813587701818) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 84671791300620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 1080958477495304236) (lf 8560226090190170095654) (lf 12013756563)) (node (lf 99517816152213) (lf 7896044227642150830124) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 9372081023002843512934) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 891797398144729102) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164998020038557708) (lf 963872583899070522) (lf 999920069864292440) (lf 10478164998020038557708)) (node (lf 33538661785629) (lf 9371864819434403758126) (lf 33538661785629) (lf 33538661785629)) (node (lf 14765654176) (lf 124806919045176) (lf 14765654176) (lf 14765654176)) (node (lf 3293449) (lf 6936696429023057936404) (lf 3293449) (lf 3293449))) (node (node (lf 7046766631) (lf 1144040758250029158) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 7896044233139708969014) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 1044959920468590648) (lf 893003) (lf 893003)) (node (lf 3473723) (lf 8191183113528157863958) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p36390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dba3f5c7fd11161fac18f4fdba1aa3f6c18d90ce8f9321ec3e4519b806e00f4252848093ab08ac8cd49c585420a1a4d8c54f00ca018c03380690ace15a44ea89c5246226c297cc66f0d354bde25985530a29208e43d8822a5eb40bc979c1671cf50d76395822b06b9216e17787e590b621ec3f252f1806e00ec159823304e54bbe1cf89908f8f216444587c6a5db188434f52bb8fa21ffa925c88b09624aea8e5d1cb0d6d0a2e333870103be492c14552eb836a36e2964c1f91bb1027602c92c901394ba601b803b0d36188413952e78cde171a972c3b70d354b8e3938750a5c319cc15a869aa5bf218c4458820a5bb21ec42d52db91121dec02c52ab893e4aac02c52d9829a01da96bc29103dd4b5641c879f911a1e7a072c15301c921fe44a887f0d6d4b4e24384eb13594b4641d8795911e1e52967d2b9032d4b3657392cb86ee2c2a964c7850ef14b1e3d98196a58b0b2c1668bb8a587228c960c88b0fd54afe37092bd91164aee44086b6907b222441e478d911a1e3295cc83d11121eca95bd2910ffd490637f84f1248216ba3c2c88f0f094a9e95b8553254d4ade667855d197503960728076a56b12b403b52b381ce01da958c37715714abe34b83c493ab27544e98076a55b467c3f4477d80b21df441f52ab8ef6222441452a9877a1a6a3dcc8890f7127ce4f889f300ed0586398873302bf058400f815ea54f155c65952a585860b0403b52a3844e0dec1b052a186c24a6c28d44e3840206da26dc4db0d7e138a94fc3d30796136294ec729059a0d9428a929b9006202c42652878e064a1a91bc731246d48d639692349067222c419529990a620921b1c72b0a660d8a94bc6170c2a470e29f91c2a52b202c40152938fda4a4643d8864a51f471c448528d859a4a2e395835ca513188c366852aa50f0484192528587ee16ba941c6c105be13641f0802aa503191c3a2527f885201da92dc3d709b1462e21d84bb0a8214aa8c4c73323120dbc8c582df05c2496a93ec77d00b14626399862b047a08fc8c4527b8f661fce44487f290db21b444a881e8fef21443fb5279896613ca93bc5bf0be51dd63ba87c4a4eb19cc34f487190e2183a92bc6710eb1224e39986d105be0b8492b852c8edb1db4449423b847618b2939c3ed08ed49c625c8506a4df1b0436884dc9087227c42151bd8e66056422091bd24db1ccc11f815906dd49ae07c8130a4d31b9426e450b897a12fc01545058a161b14282526786b20f122d9c5830b6549963838758a4c7084c10685a28ff7191c3fd52618b0e162c0f7486b8eea21ac307525f8c1e0a1c43688950f99212e3a0860f1122227c43547718ee2212a92ec8951089496e2209256a4b302340ab9257887e00aa92ac43d087200aa8e0d1c11089494e013815ca4a317442d8524f8b12162c015481d90f620728d6c54b2359493631b849b085e025422d445d90361172905c65724151fee39986e5071e1d123eac5850ca2482a3b7c5830ff61ffc3b6876f0f9a2184438828d0b66122c30747738ee61f52925c5b124931f3c923c88b10c549161158286a48708941528286a3234644307524190ca21ec41a523f8c1e212443d8870a47b0af413851bb8e5208ac8dd8750a47702d4090818ea47308ac1668364a46f1b942a18742a46b15243728742a467144c22d881b9086227c40d5231896610d428d522f9086227c44847d190f61f42916c72704560a343a8922b8fa221ec4525229809607b433b91e6a44f00dc07a81168efb21dc3be52258796100a18bc03b041a06840e9430d861a1b0418b52238096083c14881ec814b00dc13380a481ef130429340f581ee03d4369522182561c3c096521f80720b4416e8116a43b108c257521b8ae61a7a90cc03902a201da90bc1a103a14856188830d0dd608642f952138dda0c42908c04d07a21002907c04b046608d40f7520d8b0a16241f7520b8e6608dc31652098096084403b520781e6045a902c2070695480e0ad815d06da4806291862ca3ff03cc0a88116a3fb08cc32b91fb887618b28fcc4fd09f21b4a8fbc04d084a01da8fac03723e147ce2c3872f0e0a1b4a8f8c0f3060a045a8f7d1eb014e47b632b8270a3d700dc05251e9911e1eda8f3c20d009606840f851e58522012c10781f2902b223440a51e3894601da8f0c365031e477e3fd88950f4d477639291d90a2e0d7c42186a923b71dd44488740a3b31c943fc88010eea1dc4448884b0a2a145c35385ff0e81475e05a818c86c70d8c35a8518a3ab1cb432686e30e89474e39386fd0ea147462158076a39f47343a088910eea1fe443e835d0c161ada8e6c5fb0c021adc1ae91cb9102222c3fe51c98e4e46ac8d08750a38f227c3fc51c58e62470e25d8524a3831db445051bf885e116a8dec6d10a59461e8c3852ca33b190c8ce51bba3420d828ccc5810dc218f48cc51b98e5a195437283990e8946de1698314a36b16142d051b38e1e1b4a8d8c1a9054209428d7c731087614aa8d6c6530e9146ae3938379044e0d828d4c1210315469e0e38076a34b07348d1c58507da16a28d0c8a1233f22543fd519d812a09528cdc2cb06b946660da8594a32f10a42fa51958456145435a8364a327183c4509191912a21b28c7c72906c146363b888a6a31714ac368836ea31314ac8c3c4c7099200aa2f7c3d1081117b62f680750bdd) (ReplayFast.packedGroup 6 0x1349124e6f809249aa5dbc72d235903de39880f6974f083490b4ba1807247fa59cc039240d25be0a891f483db012c0f641ef809607ba0f8c04b03e107d602581f4880b01342024409809a1022201c04d080510060268400880f013420345ef809a17ba3acc72f0eb107ce02581f283a300ec0e845298e6214a2293c7310a4d14b6398852c8a4b1cc4292452b8e6214aa4b5c73123851d1e3968746815700dc05540a7806e029a0d3c58b034d0f562c483d4822f00e408b40bf808e02fa2e6c5870b9904b6024812c82630124098412f809204ba05ec047017902e602380b88177011c05d40a9806e02a2056c037015904ae024812a8b4716142d145a78b0a169a2e5c5870b9517262c385c88b8f161c2e345c58b0e17120e7c03b039d075e01d81d683a700ec0e941d5807607521f7c03d07dd0dbe399836e8b4b16142d245a98b0a16a23a5c72d0e951d2639687488e8b1cb43a247438e5a1d0a493c04726492206392931c90db1cc48c5486580764c32431c64b25e11fe639892888fd7012c9304765807a48320dccc3f0eca06e23dbc37b0ef51d963178b5f1876199c2c18725184a1d942e98c350bb6193c3288c1315ea089460e80b50abe10bc24b886d0c1d1dee8ec918e8ecb0a8c61d8c250dfe2d7c33385830bb616bc431888b10421dec03687650bea101c891477b987630942ed8b5f0cce101c60e80bd0abe02d424b84351e8e159c616476580da249a2edc3f7183916861d18c0485471d6c62041b9837230fc4b6877b00da2d7c61d86670b0630943ad8c41080e30740ee80bd016a157c1fb87211e8e49042b384b3185909f63b2800c844303546eb41dd96be309461d8407183a02f405a83f71e5d06e60dc896d025e1dec61d85d3186a16142ee85cf184a25bc4b5871f0dd2077493187b683bb161437485a124c60f948758fdf080a035408d8ff921d106e60ec85cf0f6e2d7c61d85d3186a25b43bd822103922bd41518c3f03962edc1c0827d04fe01b42ed86d703ba16b40ff812f0e3e1d6c3f58c410372161437485a1076a0f9420291308373309461f896f12d60f141d181b918091fae7728ff70172008c202477b8bea22043b0872503e604bc03b877b0fd6444c87f875b0e2e30ec6128b5f1882199c43247eb825e07cc2fa87b70e3e43847f48b3903be39ba3dbcc3b0ba630d42c2871f21c216b4843910a8ef7249c09781f30bea1fac5af8c3b0ba630d42c285db0cce30944b7896b0dae082406087250e3e1d6c620819b078a0e8c1b88c0504562e842d681dd21e206e61b88725023601643bc877b111e22243db87b30fb20aac1218641174e065c1b087f9073a227c17287c5112206e412a816f0e812e9e20390ac974308ac7ef9097030240523f5c927025e07cc2fa86f70e4a1c7c3ad90550fd62ce65d38b390ba616b46b18ba121e33fdc843c6e9080a0f2c2d047eb83be09f466a8cfd0242066c1e28371074631d416687eb251941567ef8b390242336c66a819b078a0e8c333909706e2318c0c0822b202b0d8495d828c924f249c5af8c3b0cce1bcc61287250eb63104432c19b078a0e8c1b88c05045621927fcc3f71bad21962c183610ffe21ec43292851839375e20792aa924f04bc0f985f50eb6249c7f38b391bae39be0908cd49baf375c333930710c6222c3e781211cde336c14683a30456318a737c1810336427a59cc121171d249e3ad86d70e4a249c0ef827f04fa335467e8121033640047ec8eef078a0d141d180d706e22fbc63a8e6f072a4a3459c8abd0ff219040b791da924f07ec02180c1124e2e3c15481210fb2400480d888906921dec02c840f080e40525f8cbf120ba1a0482a4bf18d061a1c8434bb98172021c044862c967714740af488183e617d44408b3b19f62eb461f81df17721c7c38e90ec977343c4390910496772cec5dc871f0d0244325dcd1130e4244aa59dcb3b177230f259dc06b17722ea466b82a502422cec7fc926b029604c41e2801f072a02e45f88345208e09fc77c4ff99ff20d145f8839503320f125dcc5d9228d22060f985f5025e01dc5dc888122f630f42ec8ff3033642a40c08f2b20ba021405f517ba1fe176466b81210d023fb287fd0e522260c6c7f94bb999f62eb461f8cd903be04847f3871f1fbd220609790ff16c230f461382a515ee066c1e28371071a301c1ca872b0bb21bfc2c1866117721b6c96289d50ffe1ff443d888b10ca22042d786b70d0e13b480d51478d0e45ec3909146a1ff43fc5d48cd7054a048459d8ff9068a2fc41ca819b07893fe63438ff8a1ff176487f81df17220484343901aa1ff1a1c87f532d880a16241e986d2a657189411f823d0da6130e26184c500554ca63128623011e493a8c6d0e322120c6c7f54825804e007c22147518e4e19a42498751231a2092992c0dd26494c9e1e88402a64b022405d5323808e012c14f53218cd6158c05a91d324560a3298fc5630ac232ca128c63d036a094298ec7290e4e33ba98dc04d0a094c6633386f90ea14c5e2c5862503a609ca98ac66b0cc62ea2989c4b909bd4c460b38e80a61f12ec369530d80be006c0e9530b802e00640ae53098b064c1e333870103be16c2982c2bd04f14c0e2979301807200f426d47758eea1fe297fc6c10da2137a97ed249050d4bee1c188aea5eb14bc26d5231857a08dc13950cfa5ea)) (q (ReplayFast.packedGroup 6 0x15041f684d8a5cf418c38f908ca5af1ba48da52c5817a02d479b871f1ead4a868788c04a52f151c1f684b90dd21362939c64f24e54a2604280baa33703e40ad41b9a33606e41d48c410eb630fc2a486e50af60ed43a352818a7e4a5c3a1519b837230ec2c1854f0de64a0461f919b0aca159c6128c41183a198c8e7d2e3114a2284948925d111e174c8e78c34a33706e49408c3f18761bcc2a78c2d2542310433192e3114a228496e925d2556309425992891876198c329919aa557153c25c92350a921b948e784d90c5e30d41eb86d92547174c2c852a18a9e30ec2b48c1d0cca48d43268c350bda174c4ea52818eb64a02944cc130862144c2998a6ca39f1ba432691cf0e854a162a091c4a50719e480a528187523102935c2cb06c949962e785d3186a498e32786e907da46d2930c6530a8a1d0a0dcc1b924c230722d0c63f0b4249461159250a4c3153c2ac855f0ac630b4916cc2518824054383861f2459495e3269234a4a30df43a0928f06c1490e31f8725086248fc912488b8dca1d1a0dcc1b9246630ec5af8499183a222c62080b50cce48a4920cf370e423d42919c0dd017948c68cf87250746301411591910e7a0d82916c4c123de14b2914c6f30b0615a42b38c25185a0fdc2598495104220cc92384f10e3a223a913c6530e89460e38f91828a9b194c2a68742a44b12cc29891ff8862144a445c88b114a208c37c8667016a1d4424a842d086a10bc1fb8c2d182630942b284c1088f14f429241b98372111c38391ff0a9e1d6430f8c1d0ab230b426092218a761492425c72504560df44255217843a17c2906c4350a25481e15d82b700ed47fe0dc844716be30ec2b48c1d016a47fc2f68c350ba63d5c05f8085212547fe0dc84470e0e15a43ac861b0e5e12e437486d30a0e03ec09551f58806009c09544479882111c8f8c563183947be28391e181f204aa8e7c52f246e15346168c130862145a8e1c7790fba0aaa8c5c5050a0613140954f2f8b9e16422edc56509821492223cb5f188230ec44588a50e4e1d6c61f84472469077631c8740837306e40ee81b92386176c8e18f2f187e30ec61286ff16be199c620872711162294223918aa38747346124f2f83720a8c8e181dd8e3e30945af8c3b12e2101c60e81dd07ee02d406d8f2ea38706e42edd0ed18762d7c33389d50bb5450e115836493ab309461d8567080e307461683f70966450c39089d48bb706e487685db080e45d22edcc250bb630ea876c21d0be9389606d80bc95eb089443841b9984a47344b881b918762d7c33390ed0c5e193432986550bda30d46098af50ba608946128c3b0b06101c60e83f7111e10bc71291c2a1db25c40dc8c3b239e173c2e98c350dc646d42d191e723b61c7438f90ed0b5a44f28edc3cb0809473e4b881b918762d7c3338c1d016a30ec61283f70b06223c4339299092e10d491b8c2ca39b157c60e51c3a32221828ddc5d31869111e96e8c3b0cce160c317864d0ca619542f68c3518262bd436c85d3044a16444388449088e10c48be8543185946b613e8768a33730942b08c3b0dfe462e37291878e8a0e3c1cc8a6d22f730148e48af4a28f0b84941476f8cda1dba110c0450441375e0228dd6813b00bc04e49b18e5626c2898c72b254144ae3949232a2471cac8f051138e4a473a3dbc2270f6d2ee60238bb8a21b161498b49d58b0649021b1c43106c522ae0a79226913f1cc48c34895806e47ba2fec5fd23990a2e2c1828a911f1bfc942488d8cd648b2445c727263122260b59310910f05a497948858e562752441c64b260921f6325923090f7012c96b40e58436039243cc72725ed21de39592a289c700cc271486f8cc2490a42fc15123e10d8639583608b2316042c84109806204222d7c5830b5d06de01981b687b300d41ec43db806a0f6a04dc02f0135025e0178096813300bc04c41238082048a086c031021902de01f80b683c7010c0f141e5808607920f0c04303c10f7601a83dc837700cc0dd41e78086079a085c03102150fee02283fa87f301141fc43fd808a0ff22d8c5830b61215e44a885690a7227c437482f913e217a415c89f105d1f9e44f87e6801b21dc006481190ee20423ddc8770f751f6e43b87da903321dc415481790ee20623e0c8890f811e5e44487969017222440b47f190161fc23e5c80b0f951ebe40587ae8f4b202c3d2483790a620da3d6c8530f591e8e42987a290e321ec438485990f621e23f1c88b0fc5204e445885890132024409484190122102416c8091059214640488aa900f214440347dd90a21f723e1c8510f851d9e4478766909f223c427480f911e203a13ec88d04f91ef644687bc8d6f221c35b4875910a1ada439c8830d6d21be43e86b68c1f21d4307478190e6183a3bfc86f0c1d01663c080588ef31dfc02c47778ef201623b4c77700b100363b4800c8ed71dac00647678ece0032885c66b2375200e401880b220b22a497150ff8cb6160c92850f18ab60d7c35a872706c21834357860725c643ae4508845912a211428d43658e560d921afc72b06bd1d0639287408a2f1ca428b451b8e52146a289c7290a25145639485148a331ca428c45938b02164a2cac5810b2943a60269326a1c3161c97350ad8c92466a843c72d250141563979256a02b1cbc9324ff9809248827fbc20d2451029607080a49fd3) (q (ReplayFast.packedGroup 6 0x48ee33491d28a2714bc0dc8569247633ac66c8cc702421c0c25984350a26211c960883309ee0fc41fb8cfb0e0a19d42e683a303b231ec1668324a47706e491d8ccd197204841d18c69059a2abc1be835f10021eb40c780b507522e629c9c63f0e8148ee91d81b8a6e70b349b9539198c648e45c7523b8a5e0e8c2a3937f109a1ebc94a83a926c24de462d8c6324762dc29b1c63f25e52d365e3936316994e3e0a4812aa71b0b4c1b7538b909a1dc494a88a706ca181c8e95389839a168a9c3c64116254e1638081df26124a4e949831ca7070e043a053818b061c0495e4af58cda2bd29bfc5170a2a10c42598c90990b10d42188c84a6fb0df49b451a58dd246929bdc2a126ed4de6166837d06bd4a36113837b25194dde05a866d05114d8e392837d26c54dd61669286a6e70b245e353718c5609d29b7c1210e0649e29b6c435016a19b4249536b859a0d7a9b4d1d906bd4d9e21a80b50a2e06343d7884ca6cb4d945fa837518f54d961c1837d178d4d8e8ec9238a6c32a945218a7f26bf12cc115929ca6bb08440f9535ba6b60e0c1bf8b3ea6b72fd41c28ae2a6b301bc1f7535789ba136c9aac6e907dd4d4e25c84dca6a30f8426c534f85a60c429a6c36702bd407e80f81811ea14d2e0a5812aa68f073432885a8a503089c1b05147897621b42a08159228d47c616986d2984b021c05f4c13847e142a1e9c08123d50a8e0e082708373304c0dc83d30545111e21d844685470a8c61251cf87e2140a609c1b907a6473462091f103720f4c8e68c41268e30fc940854d182610c42a48747239e20045368771269314cc28b5281a50230b29a3c1b907a60a8e8e682a2a68b226c9a1c7a302f94cbe4b58617246d473638286750eb1202e4058828983b12ec26c43d3983a0f4c8e68c40a53f19dc2e2522d8346073a612c6e5187d2d7e1f885cc87a7159c1e9473d879610021e9cc1d0a9e30b49168c250ada12cc1e986e50e790f4e916856d185a30942598c1d0a9e0f4c39ec73d187d0f4e0dc922d0ada19d43828c2d24ae0f4c2a48747253e17142118b5ea53f10ac5afc3b50afd0f4e61a86d90b02309437a84b3183a10d4394854f16be10041e991f3058e4af442385130a5e4a7a5afc6750e0a17342e282130bed1cf621a872907520e8c5af8c050cda08ac898851b0e7a21244268871252a1acc1b2526587ae48c625c84d8a45b15a46208c1d239b153c33486f1265d46ee1f784d8a30f15243a35175834a30ee10981ec89e303e47fc41b989e245d40dc8073183a30ec2af8563245930ee61d8c1d0cca45d40dc9187184a1bfc1fb91bb07524cbc62051bb983a01bc5af80bd016a4d0c7a351879876307433284f122ea06e403984c10de64d14620875b187e14fc29285770c2e108c8c386b9231513c62788c2ca2f7473443c44f19876160c60e86650ab21bcc8bd8c2507ee12cc8dd9317187e223c38e926509e145ee61d8c1d0de615643329231187e4d148bd8c40a68b06e460e917500e601bc941870716be02f48c580b5268710947a8871d1ead48c660e8559187619948ba875b18824a0c9188b5ea6830e0c3a0533f87b2202402c51bb8cca160c98b91baa67b19343718742a64f1b642c851758a9e30ec8ba8c410cc61be499751cd8ee2229c97151758a9e30ec2b48567184a30b460e86ff096610d433283f7262e16bc38e84f1106a208c99384969e87021405c45a181e204aa0dccf431876168461291cd187606e47a193330b42309460e840707ee45d438e916ea66302d47a345a1a66216848f88c408b434054941861f183a2d7c2ac8c2d09821494297853f0a7a30fc6098a6d0dae1682998c6f32662405494186110c3e196460e8b5f267a48d461f533d8b061b5c1d18c05246230b426085250a5e14f46098a6d0c7e212e217884aa46302d42c1843524621e9c40f818f092e04641f88504a67703e499cc14d02554cde8c5802708054cd610f85f0a667087c2fa5317886a12cc42288609e8730ec0dc9317184a1bfc2a78f4326633104331932f8eb630fc8bdc549246a1b948bd52298a9213727a1cc3b03724c5c6128c1d07ee159c61684b3080e4cbc2fa922900d63d0a997c06d043e3d0e1d48c1d16be02f405a8f430e3a3d22914cc1d187625c44b68077033648a4993c0b507522d7a914cc1d0cca159c61684350a9e48a424b8499103e15fc92e852f0a254c96278931d9066211a932c83124ca49749128c128bff17fc3a0517b8e8e29b432a838f22f54c663ee8778a62f15a4620875b187e12e491a85490dca153432684dd09b21d1c18183ef004e4c460a88116a61b4bcc28b5307900643c2982c2cb06bd4b1604280bea55703d408b52a18ef21f7415451538e421c748a95183a306452a4eac1cd061d06e64ea81b92542307403585590abe158c6168c251882130438390150a0e187c0a585250afa14f425752a1837201c44ea85f5183a01ac61d92a12556309420383f722821c7c8ba52ab80d64a0c620875b187e06642be857b0a9612ba950cc1d258a2d7a4eac1b900e217d44ea51cf86e20e3c95049d598761bcc2a78583183a19949558c25080e2754620875b239e30fa8ddc88f24ae46ea4eacc3b184a0fdc332854f13aa1c7438f913ca5571bcc2a7856918821d6c61f92e3114a228496e925d25554bde2a3857ea5e748bc3a052f18976) (ReplayFast.packedGroup 6 0x214aa0fc6d5283e28fc36e86e1148a28c42a48747872e1d1aa10c42907dd507e36b92571489507616886d2a837089c94554198ca64e1aa0bc1a103d9304e368940518260dba8d2c65723495056363830ea8271594281541182421eb40c5540f8b3e137aa06c1cd0ca209c2a05c27904ea070411c802aa81317442c853898ca24e22a03d30903be21a43f88324a43f03f407d86d29ff3052408b86ed02563fe490f86d2890303bc08644798902185c23c447588ea1194316540585be08f41b7479b8fee1e6aa01c7bd03c209ec05c4597805e033c3b444698b2e11a41f754018b6e100a9ffc0cb005e010407787770f2a4fea9fec6910d1618b29fdc16702154b3e02b805500a24b3c28753eb885219249f553f98c8a17ca9fbc6eb0b514fd61e383d8a7e71094203528588764a129f8c6b90d8a13729f7c41325b51d2e30b862b04e111be32a86e70e951186230846f0c594fb60a080ef09d6048a9f5c59707dd4fa607f86d2a7cf03bc08553e58346074a185c219004a03d418593e38b3a074a003c109000e025a9f0c5bb0be50cd619a83290da54f7e03f80a6a7bb100c2f184aea7b701ec05b53d980fa035c05d53d78d9e1b0c1a053d581024f4e07180a6a7a308540e9527f807a49fa9e7c6ed0a16137a9e6c6f70dea309a9e5c0c7018a428a9e4c0d301923c329e3c1fb03cd4f1620d8e2aa78738746e985ad1c614f06196812ea77f1b1c3688506a77b08ac14451db8842476a9ddc19f036d098e13181d0a773356c1768dc4a76f08ac8eb91df06c14c860ef9320a3671ccc16c91b2a76b0e3c9cd82370d820dba08ec53b02394ece24384f6a763037c05653af829604ba9d6c0d901790a1603f815c823b152408e8284a75719ac97153a98fc60bc21c9c6e707260b4c3a2861906dd4e061649380850b33ac1cf8284a74f03e409653a585920c7a9d1c22526ed4e86115918ea73f19543a2539d8dda1b4a08ec54902394e6e32a939987321d129c1c1b50dc2164a08ec11d27054e563068364a727467c1b253838a5e4e629b9c34d1b270b4490946af8d5e4b8a125c377110904762888d93023a4e0c9b98c7b140a2804663824b27230e945d653738ee2226c42692950a5e151c9b9939121e2329c36b9392a6e70e949b9837b070a29fa9b9c75b109a1ebc42488230fa228245068cc918fa4dcc5d753918eb631f29c1c511073e364a08ec11d27054e2e3728744823b0c6428885490239092e426929522861acc115918f0f5e212441187d10e5210d49b9937704962bd29c3c6e7072e1d129c1c3a703714dfe1198274a6e708ac21a866d016a4db48eb849726ee063c14680d3081e07ec155813726314d860da82eea65718fc9c35103886a19b424b4d938a5e06e41428ceb1b2631ec16691031a024a7428b860d0c0a0d948d091d2a53b0b349c55103850a364c0dc8ceb18f61ca429783a9175a48e440087710a2e10d46634d9383720a141d18d0119d614bc2a38ca50862145c3b888a723a619ac1d08bac850b04741428d932205490e0ef92868d6f1fc435b51ad816a10bc14687738ee6183a881c1b918d20b34557815f06fa41cc1af83b50ffe1ff481d87d12582490c16683a9239a2e64672822b0e02199c0ef832503020a324eac6eb13a9364e14283a32485144e995836e850b1d6c29781b90a260a1463e82cd26d232161be8ac4850b144c36b81b90e6604742978547194e10c428b88490ee24a4444d91ad07420b4c642828519b5321637684b9190a161c38586d2990b2ebc67e81df2612173c38e918322060d540f94b4d8dbe19049c14513823a06e494e83a307521bdc64293730e4a14bc9bf84b30a264d840af8847169a364c9ca537f8e4a2f84631939106ee4762642c6f726e614bc38384b90a8e057c64285072116145c08c884725821c8418f529d823a4a729b3c07d00554a76392852f03720e8c1d4929d0a8e4d840af937f109a4a549c881211f9604bc098806b0332052400f903b1eee029c9a0c1671d054a7639790150e0e186c2a386ed09721b4c281850705ae04ac0358199243a15f2289c52f0a2908a605a828a823b14bc0dc8513023a08a46758d0119b212cc9a08771114e474c303866b253a2eb41d08c7aa68314bc43c42298a2608a4921c75b19d908a6289811d03721d6c66d84b30a5e2b1428a884d252a08a4142c1210e0614bc2598515108e20cc93c884d0f5e4b042a38ca70e420e845d7818f063e0c8c14186b3050a490a08ec513023a33b43ad8cea87eb1b7c9a0411d8a2614bc0dc811d1a02331c91d8435045b228492e8516823b144c0dc811d0a5e08b46648a9b18b60df48ec90f0845b10d428b884d0ee24a54453923b158a08a69bc8c7c823b144c1fa852f086a145c21a81b90a2614bc08e84b5096e1ac44408849109a1dc441192910f5e229c91d8a09141a2b142a38ca70c7e0e845d780b50cda4d9c9b68497031e21c40c98195081e0fc408c822d04524e5c13e870b0ed233f42ee9308a733151c6428516a35b14bc5628bf70706151c3a0863f194d047608e83f58eb6332208ec6d7037214543b888a724762b145068a09086a21343d788492522208c3e8884711020e845d780b50cda4d9c9b68497031e064c0ca840f07e2046408e93970e1633f40ef83f526124e0414685dd059e08b48d65397897214229cac6df2579)))) (q (q (ReplayFast.packedGroup 6 0x74c328833303fe438c0f6823304ea498c00f835900d6029a02bc1f70666009495c912103fe438c0f8820521a60064008801f0a1601540768ddd1bbe0b9408982f91f22170c08691170f3a210488d95191fd6015c02a9538a57300640088025003e142c19981f71bba377c9688f912572445c212952f21c607e486995310dda0be42dd940f0be554c60e993e3281d4b460899530a57354647f592d105ca446c27581f7066654647f5805700aa014495c553b8da603fc82952b9a2360d640a992b9214154e6275850eaa6f167c2f952d1aa323fac88d84eb00ae01549688480aa6b059ca99c197000e1ec2a98c15106b151b6a36850eaa5f16fc0f852b9a5724b52a95c423080154469448f24a5ab065c261c1672a223a8a199cddf1bba54ac86981f921c60ccc16e801f004a004400c8027040a448496a85bf2a5a130c36986e9107d4b5688b83192a323fac02b805501da446c27592d5024554ae18c95191fd6015407680272a561c34199870f21c607fc890911b2a5a445c27581230f421e54407952f05ca0c140868f90aa5f015c0fb802503a616342cf9115078e0f6aa96c425080954ae16e81f7004a37746ef84bf05f21b4ca94c6e903a5549e0e7946f03a5549623880a6aa47037c053552181be47aaa8fc0bb1e4954760c0951b9fd6546607c9052aa2f103c1fc5515843e01daa89c4bb0a550cfe19c833f0da554460c093d91e49035e03e80d7014d543e23580a6aa1b03c40964327865e0c9c369550ba7be03cc03f928502b9542610c91f6aa0f12ec293550580fe22529f7c04527dd540e008801900ed0c1e007801700ed0be618382f90da5001e3c28006879b0f341f7533f808a0f1c99f550185f2074aa7fc21f0be51ece1818ba081030204041862c800700c40cb87b10f661e5496d8003021553f62cf83eea8d30834a3454db8062536a958c0310282106ca6d4a5594f64ac452a42bf8c960afaa7dc549111511be06b91ea873700dc06f8076852f0e6c237428f851e0a5c3164257881601bc40693f5088a029a04dc2470135093e127860104ad4ae695c850ea9f3010c3fbc7790fee0d2aa7bc043082616b43bc87c303c94b46968850e81fb13ec07e812c8e7b108439e51d181d24742a7ac035082e49f2443c8871c9d4e6632a86bd273153ce6c1816d1a1153c6138827701c2029aa77c6250b0a162ca7180a700da03840e98270a9db13ac6b948578b26215c43054eb810a493aa38d4c728e1538e31294e2a9d3012402593d6a9cf533c6db8df105da3542a72c0c51a81538e13b93d104e9538636686bd25930f5c26f4db39b664b246e254df85da4eeaa6ec145027a355aa6dd27d0f32042aa6cc0d72981535e6f8816d1a29534e31286cf0b0a162c35e827504e251cca6953d18b0a162c9e854d581aa031c6a054d38622074aa68c1392385533ea678d5305ce3532a67c2e905d636e2a66c46d014d36ce10281ff1b65532e6c181691a91532606580d31a3d001e3ca80069a0b341468c81671aa534160b48d04a98f005c02d80a6a98b0c14a5854c3808600fc69a54c180fa02e2682c16d1a09371e6e38ded03f637626e3c20903fe371aa5fc67d266952f643887ff2515526e2c28587293552ee09b813d1ad652cc6ab54b98aea1d0a0bdc35f02f61e8c40052d5a5aa143aa4dd49b296f17642ef8ab497df2fac2e98beea96b2ce402e9472a96705240788116a96316142c59478a95f471c3f054ad9bee37cc2288d14a957007c05354a99afe35e41758d48a94f163c6d254a581a2470aa51c045008235a2a50c6c30d9a161c2c484030a115276a4e949f8e3a1c7c6fc549d9bfe1c84718549b8b0a161ca4ccabd0ba62adaa4bc60d0a3152562c2858b0432074aa49c4b30a290afe15f869e8ecb519c3b2549180c601b407180e9221922de45a88b700ed523e233948d884e0fbaa45c2b9043e1a6aa39c03928e552266e28d5b05d637faa43c46b09b15216450919f06bd520e71a8db102d651d46cc8d5b00ba2ce23b3c7670fad520698c82a6a8ff38ac3438deca8fb07bc1a0547b8f7a1da2a3cc21703a535c67108e2f09d635c2a3bc2b30d3508862438220a8eb366471a816b02de356c693947381e651c603f924ea713213494a835ea4ef1bac9c4483f884a49da3bec77d0a1d205e40b883ea8df19448da5277842649daa36c811107d51ae10881f0a8d306840e754678dca1532a32c0e123d5518e2e68c3b0b8951862d482192369451e00a9146a8bf03647a1545d8d2a1a3c316545b887614f429448938da2224aa2cc62b047a08fc44f54578966146aa2ac3a328a7291c518ca310eb62912a28c12b0a09513e2c3870b2739513626f847109b94e7625c939ca6c748942989362a8970e3c8435449874615b2351d2a50d431a8c30886a0911f160c4475447829604b2a22c6810921510e0a6812e912714b42208892a883130428152c7a5b64b1aa1fc65104e950f61eb8590a3471ba48d1543b8dd60734a1cc395061d03de2b280f6a86f1594223543594622912a19c0cd054e025ca18c7850fad28c63728a31148650be3239234a85b178c3378698a30f19c480a4a31a30e153451b8635283e0dc491a86550c9a286451f85df071e28d4113839714620b2c0da859310aa471c945542b8ad24732a14c87110e5509e2b38758a84b08640eb54238592) (ReplayFast.packedGroup 6 0x8540e7543988561a5c10e85f6a81f038c05654098dd2169aa00d2a50be9135e2149536899f133c26b86d2902f205c28753f5808204ec96d53ed8b7e100a9f4c0dd25114f9e2cf81d2a7c3082c9eec14725b54f4e070859c81b7036c7a153cf8cfa0aaa96ac0e308da4f7a968c6110c4209c2959c03d01c611ac03b801d07dd4ab60cb82ab0fb61ed28e8c21d23a1022e046808b0c5949f63748278a42b03a410e86970589483e071950ea3e31d6c52e51a385aa00aa8c6c02903a1227e44f81570055116631f84310a6211628bcc14b256545be1668325255a4a2a88dd46d07b1445e39991f09773183430388232522124434085ae851f0a3c06d8bb8a22b10bc22c50e385a250e2869c5890b0e1b3436185032143108c2014feb9fd632d42ac8cd09fd7157c2aa8cbc851319841444ddfa3521ebc45491d2880b101423b479d8f3a0632420c6312811204606c9288901303f49d3852a8f3f13042b585248f3b1eb445346918046009c263815b0a5516ee1ba835e8b73037c2cec07f23d5166e324821d0d2e49fc23b45978142130e11c808e88cf3d448bc848722dd101632b91eb08f10f7609a93e686170534196812a84f319142d141e582024fa20a9c07b02a5002e00590a103ca09e212ec0c31d450796390911a8377193c8d1415381860262005c00b00da007ca8e951e824b067c0f0410388c2029a054c035082a49f2005c00b01e6414a005d11b00161c74890405781c65332005cf9104ba446c08181bb01523e4402b80ed0022042c3c987990f7a20441858405088a049488a841729ea4fd41ee83d9222e1634005842523ee20fc2f990e30b56078c0f2827b02a6428406294c11e49054e0a58153231910167c880a90376040c18594aa87f310ac32886910bed0c2e02b80ed0182038c9589118824b03b4085879d108206ec02b801908d64464958841b0182034c287927f214213940a58feb09d61cf488b41039f2202a40dd8ea30616446c0a0812501da015c013840502060fe4a6d84110802445a092c05701da102c21585b929b5040e27280a901da3e44185911b0282042c3c9879f0d821afc35c84052a0604947f581030246142418c8025251254bc792918d2a3a054c850440581da050408587990376015c01380c1256253d488c91150b3617dc25483ee86173e4412e8ea3061603041fcc0c31e4a007c05d430b815203b47c881bb00ae007c00c8011004a009c6ee8ddf29b6102c88d8411222e142c0f3953a84af037405d41e78b76100a0ddc04103ce3faa054cf91003e54647f580a92142059c0b590531d46447488d81bb04ae106c20b9119222a119c9e94257826a0104018805724fa1ed496a41bb8182034c9ef846d223102a67c882572a323fac05490d30376540c88d80e72232030409a80410062015c076841b24fa1e6408682eb04f30ee488441bb9f2202a412b95191fd60c2c7518175223a04d402090d30062015c076815322364424175810d0f321eec13c81b703764eec005858d21c60fe441f911687f310442cb427980ae024c93e841b0aea4462137c26f0c3209e2185c13521a6015c076801f003200941cd80df23d6054c44a82432236442411982eb021a1e4c3cc879f0f764eec87181ed241e0c642df93ed222d095ea8d911b085244542129117078e10ac88c840b00de007c2758257102a545c243951e815302a4a8d425d8282446a0f3c025004e011402181e7222e438c09484250b7e10120f3c0450086445ca9790e2815337746ef830b222e0fe488a80a9082e446a054cddf1bba0c2c88b83f9222a10947c881e70b1a02a412e910909861634212813501da009c2ce83dd101a20243cf879d09021004272834502451676212801f004e11140538ea308a24f7488c44c3826a0104018805701da0064060805929b6202426183dc84bb00940e7858d084a04d4020803100ae03b400c825d00b2536c40483dd088a1674261d2150986428290ac06b0736039c75184512231167609a8057003e00448fb80a702a63a8c9ff90a084bb109400880271bba377c06091f702a6428406580d31d46446412e940108c24f72054c1e70b3a16347c88ddf1bba0c2c88b83f9222a04d4020803100ae007c00882e505ae073424083110f32204493e83dd018211148fb80a902a63a8c06590a083cf0c2c88b84251f2204d402081190062015c01281d305ca0b5c24087930f321ef493e80c125a2485418885ab0b7e1afc871918d0206079c0589510a5a300940e98425004e37746ef85f30b760be42628400a573007c00c8011004a4f3a1fcc425003e006400880250b3e142c0e982d70dda4f84369430b9f2204d4020803100ae03b400f801900220094013830b22360fe488a84290b3e53f428581d305ca1bb408684dd289a1e642338ea324fa16e6067911887f313ac09a80410062015c00f8025078e165c24082e503a616341ed880d101e20541fc87768b2f13ac0208057003e1e4c3cc881524fa0fe61fc80c10166547a185c4112235095e09a804100ae007c2158429223244542cb82571d45015e02b91090416448410190d303fa438c0fb80251bba377c2dc830b0b7a0cf40f845b980ae16e42e1c2d7242516e600c8011004a007c28580572212082c890820321a607dca9843338b7207bc33985f480af4ae4890820521a600940fb8057039e)) (q (ReplayFast.packedGroup 6 0x472c1b25625859a4332ac8c379044e18dcac847c78f8e0942b11c07f2a451d2632385450e9152be3348563290b521497142f58596089c0da928b295e0bd293ac2b524e95886045815aac3f18f4b0ec2cb06e6586ea0d81b52a1d58663238748ac2f471c42a55a58e56450c86687fd2b4a146ab0ac8490542208c34f849926d9584e2f1869aab8710d4ae156118ca20c5ab07c62104e946d632291b4ac1b192c139560b87c60f52aa2c4c72a8a1492b04c64b04e91e7e21d879eac0f47649d056058c6221c2b01c0d90175580635e8585174e0c3aaffd3d9053d57f6055955f010614aaafdd40f2af21a7aafcc56b230d57de38386d2abeb191c3a155f383520bbaaf8c4c10ad614b2af7c79f0c3e5782af6c03b00720c52af5c1a9061d497e2c1866703be497aae3c72b233e571aaf4c70d21c1579e398867323f957968e0920c847719cc11d55378ce654daad6c583086a56b2af1c6bd0e8957862b5901486d30da431655c7ab8e21fa34ec5e30d39577e05a855f1ea1564e0459592abbb05cc738559dab3a11faa11c6f72845576e33a85c4abb300f401d85a8abaf1c1c28155d5830e3ef2ae9c4a50c9214f4ae8c43b08f9573e08282f0ab9b160c332843510e146c68d885a2ab97188c3695591ab224a2aae4c2d70da5571e30586b325154ece09087032766063aae2c42f10e1212e31f866d1095570e3368870ab83012c02685ccab7f160c57a55bd8c7e10c422d486f83be21ba0d0c1a103dd56ee32d85d90de616c2adcc707288151eea3d81e2aacf1bfc2c184350aa20fdcab38780a95701aca55511589364452adbd247261110fe220843f05ae00ac0e0830eab6b18f42c855b3888618b2ad8c5830cca21c2ad7c4c10da556b6332886aa1d31c2c874556580520f8cab245cb8e1a172aad5c07300e217daad4c7fd2b4f1464ad2c609257955762e3955d0b99568e14392490b615686409877eab3f19d438285c6a62f4aec9bb50cd8e56211c42692bd252a182c1b24fd9a62e223a78dd0cd1e36061c7ec559d8c2e18ac13b559b886a44c2accc03b006e09baacbc023004e056aacac02702c9564e0f28164ab231acc43851fb8c9247eaac7c70b21c1563605a85591e6d562e04a864304a542e67d38eb902ce42e2ac4c64310e13c567e981871e293f467888fd1030e42ea8d1c17302ea42e2859d0b32016061477350b3830606047a04f0fa34642cc7e781871e1d468e8d18fff030a3b92ac3cf5b1f0e061c76a558585920bc2ac1c23705a60e441b75581886a146aa2cc5d90515224ea2c889306dd11ce67a85d319f5118e23184730c5955fe2188518aafb0204053557ba9e201fc13b557981c202b2abbc6110c3e11daabac4290bed55ce82c8f6b02d640aaab8cf3f2172060480452538046494a8a5c82d093944f6071859c9ff7452c7fd84ef227955be2ec8cf2aadb023403f847caad751842fa91b4aad319941fb93170b65559e41b84f6aacb16a4a3081ceaac74a442d955618862183c438929510920d8aaafc07f0155557621285f6aab70af4aacc64b0d3d555e11582cd03be0c7414395558fa21fb2a0ac6b928290a8e11a82a2aaa705340965551a58a02fcaa7c08706dd55369e0812f02920c42aa5c2cd0966472c9b552838ad24a0aaa4c5cf0352551e31c86dd0b255516220802a83d707ac0d344c7898e10fc29255438876482a8f1c4a723c51dce21a877326ed5506325953f846e09c2a88d52f28094bf60ef92fd2a2152f639594bcaa7b087c2fb553b8c7616040da822506fe21ac3e2919ca527077c94995398ba64c22a9bc2330c9618b2a98c42508011e763358563016a1e749715437898250daa97c021004a0572986c4310a624c32a8fc7270cd608ac43887ff10920d9435a8518aa3b02541bf8e9a90af18c42e888572a21546e3e5889ca56b12ac95a55198e02077c94995118ba24c225afc8230fa2198405a9377051a1a1c0ec8b5f092916ee16585baa8370b2c1b9941aaa1f1b843ff87fd25ba1f8c2c9871f05dd46b633691aca8030874a0054f7843e54c2001c13d0005144e3998512a237105c88d533f881a4cfaa77c1ff29ed534e30994d2a62f156498b532d809a4cb2895c431225546563959194a7c3107c9f04ddf8ac2377aa03c61329dd46a62b091a8a7ff04dc9ff4ff981e23fe29bec701280d4c1e29a937ca307156c9835153a2a6460a886c613221953d6166941aa9bf19d4a7a52b3884e4aca8bcc04922f1438e1a690e28137033404d433384260cca348c43f0d2152ee0fc94dea9170514a5d5471806e51c29fdc64b29154fb609e93fa823b153c08e529d8ab64a7226bc21909ad4f9e21293eca7c708649f34469885611a22cbc21927c510f621e8596a573044c95c5501842e5402a86c1492a1953f621494fca9c7084ca9753bb83f24eeaa48c613292150b630994e2911f199444754178c8a50b29edc0c327b5098e10a8262a79703249e553c981aa4f229e0c14d27814cae319932aa477158c91d52f18dd24bc243dc20f10f548e6395923890bf00e442f4a35a8aa28d2237c07d08dd4d1e10694168dd71bac9a350e9884643a27fbc1a11fed3fa62108fe8974f00ec5d354f58e0a518a8d1c18103063cda16bc2d7234548ae9159376a9b70acc9bf536d8ab24db2a66c5570a2d50ee168834d2875530638685cca8db) (q (ReplayFast.packedGroup 6 0x4c7c2a7856525c65a1cb2d8659056a486a98fc4bb0a761bb429284412d46321c4dd89bf233a0b5caf54cbf8c961812178c75b23521bdcb428345263e1b6c9b582f10ffa4a54454968928f50bc636d834523521bdc166872b29ea1ff43f192c105e20c7c0828119252a22a465f834925c6153cb4e531fa63e46a43ad86f7059a5216252864924ea4a14b36854f29094c7e37b81ad0eb646a4b4286db068a0b3498f96812d42192c30287e12be55a868e3936aa63f1bdc3ad91a92d0a1b6c1a282cd29ea32fc3fe92950fc64b0445482f1063e4b8c08281190a9e5a7498f5685859a5a12b45d19f24712b8eb458ae306ea28aab45c37306f22962302c2bd04de4b44302557f8dca421a8d4c1ad29f525ae11982708c0b09c49ea955a835b5a84abf896b0dee0b3418c81ad0c0a0dc49b546058eb64a5445491bf10021dc439583492352153c97186050cd259b465d85170a66321c132c4a504c946a63ad929511520e54a3d91bf137a14bc2a391a8a8f72cb4b498b1ea37f2a74b498ab0a3531d6c8748499076a15f2874c7ff103a43a465d8c8708620254321845aa1d34a5445487ff103a5a4c64c80950c8646fa4dec4b90dda15ec26e84d90332044c09585050c07141c3858fe886934a5445487fd0eb64a9c30192e30db2198c33489bd2cd906b63ad896b06e21bdc16681ad29ea0dc41ca9680835b4a5445487fd25821d6c4b583710dee0b341ca9681035a1b6438d831f0692153c2b292e32d0e198c33489bd856a5a2a0d6d29511521ff4960875b12d61bdc16681ad063e0d244dcc54f0aca4b8c33483468693046429d84bb0a4a0d24282850721d215da1a4c96b2d460d1e0908cb2835b25ac3ad9295115217e41a483470e421c7c0d645f9a4762a720d6d295115220043d687fd10664b043ff92dd12d61bdc16696a50a9e159497196870bf219ac3318669056a33144de89b91966584c09091a9250e330427a81950b2606b42c8840d28f55a9629d835b09761bb42938525011a1374089815aad474a54454923aaaff55fcb50c96b06e21bdc16695cf8eb61d7ca578cc6aaff0dc4abf95cf2d3f22848cf936aab9f573c3ad896b06e21bdcb4c83450db65a243fe936aad13192c15e82cd0e561f8c96082f1063e0c741778105023207640d486032d3a153c97186592d1259b2301d2a725c6180c33492bd197612cc659569d8972141428386b90e165a6e7f484dead332f74b498be4ab9f0dc49b5864b057a1d6c4b583710dee0b343fe92950fc64b044549685068a1b6c177831d03520764ae7854f0aca4b8cb4386592d1308cc93a829f04e6129406b55cf8a7612ec32582bd250a541c292808d0c56187c13995c7aab612b4053557f92d65a2265fc75b0cc619a4b368bdd198a0ad4b4c961319812f862ec888e97b714cc2188be10d6214624b5c75f072e25ac36a86d90db6152499e87430c8e2faa4b5c39912d62f6a5f0c2270e5610c43218be097b72f6c35884b1072e1d7c1b882cd285e32fc1a285490dca0d7c3fe84dd0fc6573a5f0cbe12ac132fe3958a5915c62f8ca339235044e53d45ea862f100214cc21895610ee22f863a7851697b71bdc1b882cd0bfa0e5c3af942f17c2519c2a4933d197e2cac5158bdb162532fe3af94f52c3a200466f8ab7193e1dc458e4be194b22f8ca338bd517b7433458ec5332afd25ae1cc839712d61ac4b4e875f06e21bdc166853f267a2f6ca578b1c97b71cac5718bdb28ce089ca7a866917aa56243ff496bad3a0dc416686f72b8e22841cb853f246e4cf430b85db12d61d7c37b8b1d17c125ae33492e30a9e25aa58ec75f059a2c74b4d8cbe97c32f84b468bdaad3b191c91b569ba9ea5a660da863d2a1d5a5e32392e0ad2b1d7c67556938cd2155c97156918ebe2caab47c75f19b2331cb46c6690aba4b8ab45ccc12c263312b37cb1f2cde321ab44c35b07395a1e98f966d25c55a16a578bdcad07556c34d85e7256959be113966f2c755a06a578b1eacff52bc643566d8cd659b2b3ed66b075d59ee119829eacf3185c30f869aa6874d0c400567786ea2d3ab3ac0d7053d59ce38586770b8d59c6036806b06b1094e1138aa704a6324ab37c7752b150996324927484b30964132862c84a7190c04a963b06f21dd4129566d8cd22e1ab35c2332b32192c339927525c209c4991966984324ad2911d2230789599e25286a0accb19bc2e456639152598691d8cbaacbf1cf42e445c58bca1c2c33783ff0b8959761a183c4acb70f1415a83aeacb32b941ba8a2ca7470a949d1543f846e50fab2bc70b0a0d595605a9102a74b0d149d25653a38e2212b1ed63d0e8559462f185c4ab530b341b2531d859a1ca4b1295a92639593e18283c4ac9b192c34d564ba51e4a2ab24c37b251a4a3e9478740ac2719bcb0956478fc60bbab22c0b5092958b62c1962cac87086c90c564180d60b12b1fc03d006e11fa9d4d3a9112d56e615795b8ac7b1afc292563b86f253d29fdc21725a24feab1cc1df0ffa4b0418e5637804a056ab1ad21f0261558eab18834ac671bdc0ef93090e3e0c72b18c5d9256f48e495b9308ac5f191434c5321844a4c82b09c6452c2558b60ef91acab7308cca0654978ad656e298ed49706c949e6090855524f24c7428a562b8e56089cac4c42f2b1158a6924828c83e7084c0f9562783be56ea8e5c60d0c12) (ReplayFast.packedGroup 6 0x509c3628524a62f184480a51fd8ad240523a7c3c50d3e0d543a751bf8c3e14928d4d299100143a638295da9e5f338ca0b8ce88a8b10ec32985452c79345e252869e8c17211c42692bd252a182c945459b8c921a642cd869e998308ac98b867697d71adc18f4bdb84320c32592c6412c9128162b384468ed701cc3b54a01894a26f6338955a91b708541e247478bb2174c5f546e78dce1d1a326c64d2bb11e7e2a2879e91af0254590480d857a0e54403c6eb039a503496888830472483caad45a58bc616923ccc77523391dae03584ae8d3b077cb1495388cef0b341ae46058c9654dc119886305664c8c34d869f2cd21d2a2fcc569230d1786304851a87970f2c1f74365a33e49741b245bd8c9619cca3b4595a8620a9a25bc7310b0e19dc8fe44b58cde1a721ecc6e909b904ce37684d909ba0f9c099438982d23d8a1b2d3950a350d2631f95c484a7160431d8252868f0f5c2ca42f3957e28b415e961285e3187c23f42538e5619ac115887084631b641668345036a506c1b996470ff908be39582270c6e21c20d6d6930aae5792099c11500ed00368d4875b0ebe06b437b82cd06b600345618a01140a04cc6758347194a094c9b5963b06ca48e49b28b3f04461804303860d046208bc5d682af0cae50341388cf503521b642ad929d25c6146c45284b7096a4b7413e85930b2a20342f083d884a71d6c3af86f7252a22a4b498cc682671d7c8d4875b001a2b0c0d686f7059a0d6c18c853b2b9e331c9b283790cd22cfc09988a51146228445392dd103a4b04419919f0f5a094ca1b8cd924722eb46ef8121055e0644b2e831e84a71d7c8d4875b15860b3437b95cf06f22cfc663866906b64d9429d81ad194a10bc129854f0aca33646ef812106ca05c40b6831f0c02116c0c78721090e13d2129c6ed0976280c50385252a0e185c315844129e20d940d481c1039a1804aa28cf501e61b642ca83d709c104ce971968f0a9e26f2006d1a90eb60bc41a4800d094a192493a8a45045619ac3ad91a915621bdc166872b237e2a7445288a3114210d494892c12c662afc33794172ab62ae451685810c7a4642006c75b23520bc41a48ab1151e10c40d686f7237e2a7445188a10aae1f8c92e919f137228b4325860503520032085c6d90c76164a006d1a905e21d6c51682bd06922ac446b88db04a606b416683652472146c118822f148a1a9c25b84b50ed60034b3588070f3204cc1c4810b068a0bca1a4c2f123521d6c2fc88a1233e0d24252864924ea48e452243498dee46a43ad82f1035a0d6c2fc88a1233e228c9608a9d0cd2094c3a682cd063226e41a485650b7a2a9a4dcc2cd044e0d921a3c4310a66156c94e851685e30bc4129837506f246a43ad81ad0dee0c641a384a50c92151c93a966d137222848cf8b25057a556c350861f0cde4b4426b8476964b48e456c49b9ad324b8c2a789bd254d0d1e178825306ea0de48d4875b035a1bdc166834713722294450925d164a192c3028bdb06ca48e4306855b057a146c28b84b10a5e14cc5eb8b7d0dda59ac08a84dc97b706a432592dd0e5632ec5f28c990cd207342178ce10b021b6431d859310e2173c11592e117352c9658f8b2d162a10d42ab934893730b34b3083650c0e156c971474f86ae4ad21a3c2f104a60dd41bc91a90eb606b437b87ff252a4b74454969928f60af4325860503520734b319693190e330436c863b0b26173c2e9869b0cde3312178c25306f246a43ad81ad0dee0b3429d82f1087650dc252864908ee49d41eb83ed2d0e229445188a125ba4b048cf874f06ca48e415e860117461a8436c8f2e85e312ec29d825306f246a43ad81ad0e9a1bdc166835b06320bc445188a12582467c1a485650e9e0af432583470a560d94111827527be01acb3e474f8e9a0b341ad8319163e2c9433485bd9bbe04840c8831f0686596a1a4c35b0a761a4425d87310632149430b862b0c3e188c220834724725964480890515b21bb44de82d7056a49d497086d3124e1c442de829e85e31cc4178854f0aca4b8cb4386630cd2331458f8587068e54da178c4bb0a7614941a39659163e26f4b468b2484a746a43ad82532d3e17e2129c74d06b60c6412984a50c9249d41d74253835a46a4129936b05e21bdc16683190eb61cac3ff8801252a0d2496e8771115226e4297874f28f6192c30281a9039a2f6cb498c87198210c42c086d90c76164ca8f85cf25c22e1a5edd4af19751d3e94a88a910021dc43ff90e909321d3c2a792e32cfe19a45ed8cba8e9f090c2be93b12cfe02545ed8ebb1a2e32ec3a7962a937312e437689bd09ba153c08a92e32cfe19a4b368cbb056a59ac5ed947a84a746a43ad86f7059a52148d4875b035a1bdc16682532d3e12ec29d87312d020d1c2ed85250a9e4b8cb4386630cd254dc2c38cc4868f192c15e862b0c3e1104ae3827484a712ec29d91a90eb606b437b82cd0632090ca7a92951152094c30b85db0a561494aaf854f25c659fc7378669012a0d1c7344253a9ea4a5445487fd258246a43ad86f7059a57ac18f89b929ea089c37b853b09765a843e2835b0d220bc48d4875b035a0c6429289bd0c3e094c150931f2d460d5c1aa89bb137e4ad434f4253a9ea4a5445482432cde5a3412955eba9ea4a5445482270dee14ecb5087c506b61a4417891a90eb606b43a683190686))))) (q (q (q (ReplayFast.packedGroup 6 0x22da9d4d3a90e8157060af815b09760084aa255098cea1c14ae0521d8c82598280ac03b2a11110610881ec879b487480a854f2be65bb42b183cd0e1e1304b77853b2442131c4da844123dd5bbe024804d0a1957c64db89b500550f36af884c10e62153c35c86bd0dda14ec91092710dd20f347fc84daaddb405490e95f32dcb15842b18cb0abe757cca83d50719b557ce2a795f30dda47baaf9c39f2be3153c26087310a7647bc26e84d905a6513c9c796e4a3df12eca09853b244247bc26e84db0dd20f32a83c55f1991525e04a8ca6a82714eca83521da02a31f42b18c5aa3df50dca598b392be61414035921c879b03dca1b84c1079a01cc2108b392826137280ac3a30a9e316c2af8c630e0e13041d391cd202a187caf89597292e100c03991eea61f493c39886ed261d5bae9d591a122855ba605380ad0c9602029c7c0f1271d58fe31586192c7d5b9e1c78bb6a6870de404a934325015556943955505195576166955ca5030de494056e59fd214129a4c43126915b2633396c8adc70e5ca7d5561844e0de43948b1d0c861ac4ab056e1871e53eab6fc641070a1d02b6ec1212db702d477353318abe4cc2b6cc21505895b5e44888431639560625995808a5b12ec29656d585961b7cb2555c98df6158497144418dda1cc431184412b91572e39895cb0a591be637c92e2ada71c04a3b56058ab2145a95dc5812c09463e11593772576463ab68c4010b99444e35886a50d561acc88956cf84560d82b66c5870b0a17ca143c6612612077c3418286ad9714c43a043d18b9a171c1e89530ad9319dc0ef92bb050d5b1e10f8358ad8b08640e842d985b21bb41a6838b061d4d169a28b4cad873cb40c08ff4a99b10d4a6656c18a6e18fc1fa56bf80fe00aaad7c7312b5d5af61cc888a90071ad4356880322855aee2b192e2a88b19941fb85830efe4644923881f288a223ab5cc6ed007600e41894c758b9a31d42e351ed874e30fa379c237072247b20dbc6f30dee30f2002c201054e1f643dc92db000a06dab59c72b2d655ade2e9888eab3b195cace56adad5a146ab5ac53724a15ace2ac84352cba1ffc42496aead6310d48eb87a724ba467cb57c51b0d6a450ab56c84d0f5e063ab55c4a5057a596caad80a101461a8430f866f09ae1012b54c37b145d5a9e3379462acff1604b3f54db8c96536ab52c22506f20d82b51c53d08765a7c23f84a70b395a8632484a52d3f10ec29e8476ad330e2c1d7568f83da0d549115685ad0a2622b46cc6b001a30bab44c3a117355a1e1d09454ad0b003461e5683987e003463d5681a3a64eac5b0567f8c7a2bd2b3ec3b70d41504e35f86b928251abe11586aea4f7050c0cb927b069559d6337864b2b325a0ab37c37915ed094e2178252a1f3447479f827f21f159a60af93df046e09d2b31c52d0ae214aab30c2252321597611595c28e9f192c15e83950e9d4336866851aa3bb14d41be91dcacb7192c968869e8d5f1c9c334842f10e21ffc45286af25151eee3dd87f4acb30df49475563aac613daaaec1212245212e29b884aa32b03a4257517b8aaa489263cc22b224531de42191c7232931d621282190bed319e9a381c72ab91a4e349862c98c319c4a13423b8c9208ea62cc75f19e931362a9917a9807197c3308b88978b589428d4b6f810a466a582c08502b529f6387850893170af4b044989acb231dcb2d8a7d13122dbc2a7965918ee15a42b38c6118ce057c62c84b30a6a576436b8761108e2134ae38c7510661ebc62683a70a8e129460193b3210526265b7965918ee26244c5837107060e145e28b050eb631e43b08c750ce2192c15e921b0e9d596e3ad8c7888f31ba41f6847928c2478a5b7d65b18f2596463b8b6f2cba1d8463a9187074e318460181210af615dc9d784a514fa408c29b8c4caa2b10aca8a565d98b215642af8c672bde31825b7c53b18ce2dbc2ac8c5896df14ec6338547189a10c4b2c8c770a5e596c63c85171092211c426882310661ebc62c876118ea17e41d383a918c2300c5b784b327664db2b2dd6590eb631dab2cc549285e48d4a3386110caa3134b2c932f18ce596c63c855b18ce29f40af8533211d596e6338c75202a31842aa84b3160a313453e809518ce057c29996491d021a1cabc9058acb3153c91a8655160a519c626942f18ea596463c8569286231846338c590966126c53e96498a665922b2cd42f0ebe31d2b24c643012a44aa910c4bb2441591e2e79382ac7b0e6484345a38dd2168ab1dc49b0ab24212b1cc021004a058ab15c823092d58a61309468ac03099c9e955f38a76541c2bc955f829e2ce2744ce8902ea3df2593cb27286e2cba11fc0ab2abe08fc1b755eb803e01ac08b55e586fe216aaedcb4d070206d4b238896abb312cc2a8920cab9f59d413a55c78aa24d8a8d8c6452c26178c8d84d178c92345aae2c43110e14fee40e845885730ae49fd55b98d9e5802ad6c7292b5908ee399823aa347059c8d155658c9e55928fdc73123f5451e00e9146896b191425a551f872a56e2a80c6fb2d1907ae16d81eaa70718f49c154f98c8e4e1a0d1c1a32a0153d601994f897b70d545ed496b855e25aaa78c06d0bed216e31e9383036a216aa42c6490d3551ee2e98cf6a51f4a3c9b55477859a58e433b54318ace14fc9ca87432c7a1ae430f9426a72b159c3088617263f) (ReplayFast.packedGroup 6 0x34e2b9acdd90d9e161c35e8383070a2fcc59e830f038e534aa6bd6ff04f6376405486250d9e161cb9a972703be0ecc1dd836f15825cdc6f88da102d2535ca398d50ae6f161c56086cf0c4a0dbc6ec80a90d7a0c6c1a28bf3269e4e3ca398d651abe05b468357358b0e162c05481f51b9337646e487211ba55ccea39805b0b395c5e6b2831b1b955bfe054827b075d573e1be8ac0a5cb321451752a98e02199caab4dd987625bfc95486bd25ca51ec054946b1bb2184c2c387452b9e1d8467f8c4303be2ec2ae7d2a91c1a02a4a3583a1190a5c5c2a395cf0ec22d0aae7c61b0c4a184c15795ceae2f4aa470686cd0d7a137471a94c50e7e5c5c5a156ffa5521af4972947b015251ac6ec86130b0e33f462081df175e0e8463e83b12dfd5cc60b38d26ae5f5bd456252e5a5524b92b95c5d11c1955beb958da6a8f755bc2c2858728f633f29e2d3c5083e107471353c5a78a38c2b96c413082238c2a47c5850b12523ab95cd9d0b5a36c2b94c419083e384aa35c5870b1651aab93c97913fe077c49954a7a94e36c2b92c54d01595c8e3099234a553161c2c285ed043e4aa2b90cc85168628bcb8cc37d161532166428c7f070a2a0a642c37b06f22b1a054c0a9285e3212b87c53f02bd5c2e3e58254adf74e0cb0b941aa96b0c1c8f5540b9aea059c6a453b9843e1502966c21d2d994b2e2c2858b2e1548f66de8d0f08a236ea054c0a9247a087c64292a98c36184c2a083b70d3d48f6054940b190a48f4965834d25524ee470652cb8152502c64292cb069a4aa4706839f25994b2e0548c850c4a184c1a682bd255252c4138523d8152321491e92a98c36184c954523d8152502c64286250d9e161470696fb2962371496594b506de48f4966971917f14b36b8792cca47b1894309923cae1f0e041bd8bcaa597502c05494b11b8a383431286131a4e09dc1268b4315ce0e7c96556fb869a02a29dcd4b127722fe2a48c5850b0e087ca4855bda89a0fbaa6ccd191c0211447025491885217caa43c863120d520e6868d9f048e366a696cd5d1a5a06046ba543d842607ba669cd791afa091c6844cc3a45e5b7a054c0a9077602a4b7d8c850c361b3436786130d7a0ed434f869b061e5c3ca59857509b90b6630d86cd0b0a184c2c486bd1a2e1a7c869842b0ade46ea054c2d901525bec1d9861b0c26321434f824319a6330ca1e9483048e1c846df54838e42379aa1ec7211a41330e6ed8cc31b6d334e30d86cd0c261af4afd846d290d330e1238d1498e7080c1038db4964f161c2c58cc285b302a4b7d940b0d7a31cc6698c850d9e161435e943d166e2b9c51786390dba0b641898b0b07660e948d38adb2e1e543492884e50a6a14dc5938b16a87b321435e90e3057a0e7c5e5858517da1b7431c8a5d06e2321436686bd074a469c5a8970f045652cc1b092510ffe14bc96e943d09c1334e5fc90e3168531ceb7d8c850c36189430982e5073e31cc5a182bd04e60e94aad8bb129221294a6c8ccb27be02d46964cc385820ad40f74c73990a186cb90955b18e60e945ba8a47190a16ec94a84a5113a5b045bf4c738c4a184cb7d8c85057a09cc04880372816161424c8cc318e62a0c31c8cd30a5e11b41fa8c5311322074ade853b18d9334e54182e50d9a1af4a41970f29661372661c6250c265bec64282bd04e600dc17294e9281616142c3858b0b12092c11587ff252a4b74948889d2e4633cc55d96c1194211b405094830056330cb878129111e334ab91c6df05ca02a41b8940b190a186c36686130d7a18e42c896d507ae14bc34d970f29661382b90c2e5073a02a2b52c42b0d3502a6b7d94e92816321436686cf0b0a1af4187839f078a4f5c16082bd056a0b0c0548b3716862b9c56d8b0b0c72539c115837702925b54706852f24fe1362054cc85078a0ad41cf80a924f60e041b98c7ea4f737c43908e0681531af4b7d86cf061e502c64283190b0a2fe45f6895117962d4432086dd06f638346dc8da31be21a5c10181431c0a0d2c06987f524f602a4b5296170b215bee64285850b165bec10a82bd03a1581621a9604adf7321430d8613234e0864b7d571f872a0f12b8ec20701a20aaaa4fc46b07dd502eb8e949ea34f186c309869a813f493c30985892816027c8d3571d8b9e3214972c61b0c264b92b8dc38125d55c462a383eea7af161c2c5887b27ad529ea538d9a990b5c04642949cabc7184caf14c85ae2232142c286130b0e1af41a685ed2ade5c6c5fc874527322b9ca588dc50d7a0ef4a3f8ded048e349c2a6940eae370ec42c385850bda3214ab7834d29623714b8886130d7a5c5c3a2971999f206d45a157178c4a184c1db8270ae2b161c2c297138bda5272b88c76119095c3e9eb83a52e1b084c3f5556f8bbe16142c3956e84c316142c582612e1708540e855678966559ab84c6cd2e0f1af426e57058aaa4d8a642d7012e060e7c63e858519ee161c67e86130d7a1d1468085d3190a3832b81c5870b0a17b41d8949ca9d703e4a7557018b0a161c2f656ff9c1a1d146428d00adfb0ba417590dcaddf1614b7756fb8d3e150621596cc89531504436843b0c9211dc23f84a90b3948a625c86e524515be65f685d317e55bde55d85d315815bd63b08ac6ade71d845fc56f18bea10ac2be56ef89721ba48d956ed812205fab30c8d906fe2522af9c381070a)) (q (ReplayFast.packedGroup 6 0x384409e87770f7f106c70947a1a97e0aa2091c32d02450fce2c2858b00a207e40fd8dbb1bc209841318c091a35048e18c8dcd00861efc3d080310d861b3c36485870d7a359c09a80ef024613941db8de103f630a403780c117764cb43bb8d3d1c1e09fc1f993c6985330a41dc8d3d030236925ddc6c30d9e1b242c386bd00de030406e932d17761dda614d2891b09305e02181ff0eed302670081730f62065c5f9c3c31b492fb669e804712a236125ddce11081e383a5d5c29500fa030405c4b278d9e1af4130831127a12c2e3908e12960b01f4a3240a580fa0292428d32d1c1d1e5e19d87968fbf03140688d3685b3186c3098b2705b25c3434d45418eb6316216cc61325c249d4086c2130a8102a642880a90b0a043461c8dd90c36189436786130d7a0b643a28c430fbe1a6c34f8541043209c41878af92e362eea16cc0a9021a0b643ef8b0518850b661b880a90b0a043461c86d910a2186c36686130b121af48d3869f08562c1462184a5182e0fbc61082d909b214ec61495c718612c160548585021a30e49cc8397071e2be45dd961f1811214608683b301521af43098745188616146ec86cf0b1649ec3ef82bd05822be40e88381061e2eea3efc0a9068f1d84620410d868e0ecc08645d58b0e162c10781f0868f189430d83472646175408680a90c26161c2c58851053e0e841da87df03e21e5c6a380670d3636c40c28d991c6e5cbc59d947490a304342ea834710a22eac5f683a11616189430d8347264617540868dd901521b3c35e839d06264e3c5824b0b821a0d1c2ea885117562fb4312861316152fb61b8858503520e841da87df17e60e545e58bed2a8e585c9b54bf38c361614309858b03aa5b14184869b1b6211bc6ad97312e5d2eae42883470baa04341b8858719fe2fe438083a1072a31fc5638b43059a089c94587ff25222fcc2378bab19a634241da830928152eae08685d5068e161c67f870106e221445fc83a118fe0b341ca8b43044e4a2c3ff929117562fce2c28cf90b0e33fc054861b0c4a184c14f81d90f2e1a6c87f8d00975717544288bf9021a0d1c1ca86250c364c8c6ec86cf0b0a162c35e895106260744036928896174f64139485185ca189430d83472646376405485870b162144a598b05053e07c43cb807116721f7c6cc4b0592a20a6cadc49518072162c2c4808501e600aa428c2e5068e37642c2858b12a22144038806b03a64a24a5449519bb202a430d86250b0e0a7c8f387970fbe5222428c6250c360d1c99185d5021a376405488510b0e04ac4a8803b23ce493c04295b892a352a41b38b0490a34f6417285850b16004400f80bb00da074c88694a906ce0e723fcc6330c7233da3efc6130b9e4b84a3d4347821a02a41a3838d075d1d8e113964a868f0d1c6e48dd90b0a1f7c5a88763068a36da3efc10d01525a621a3cdc915b617545d88585174a18e436e810d06e2184c2c581a903aa0e2c5ba8a47059a089cb25928b0a5e14d429b87ff173a2dfc96e87f9068e5a8a2eac10d072e17523b1cba5036a2b6a2eac5d51bb204341da8da10b0a4e642c581d5076637242c387630bda51ec6ff47639bb236dc6ed820101a21cd433e82a90fbe21443b145d58c261af43a1810d071e0d142ea494d82ce343a3cbc5870b16084c0f845d5821a4e646e480a90c3618942c3858b0d7a2d441d985d508de0a7c0f8806d2e4917569cc8ae70b1616140ea970f19a504366e48bab161604322d6c3a116a104366ec80a90d9e1af45f98d65021a4e3c188410d8b5a2d446e58ddd021a031c0668d3927b23462086cdd91be216b45a88bf31aca372c6ee82070b0a2fb408687d9055219f42e897011c1904366ec8df116a2372c6ee820701524e3c6a9813f12a225342c287970baa4b6c706840b2d9a043403880ed0255372e2c28bed056a5c04b958bf68bab25345f685d525b52fce2d68dd91be202a436785850b0e162c35e831b1b9607c48f38213061e5be470645ad9bb202a42c3858b05ca16b46e581f123ce01c4a738b391b0516b66ec8df105ca02a42c2858b063635942d6812b00e205240e994ce8b5b0b946ec8df10b0a161c2c5858901e2533ca4a81d31c1a01d42d684031c052c2e5858dc92bc62fcc1d094d3a5d62fe45e5837d14b94bae975838306ea31fa975cac706ee2a0a5f9cbb116a20e0c5234b0b9b92376436786bd061e2fcc35e861325d6534c585837d06f21d145a14b0b96162b6c1c296e317612c2e35e861307422c2c3a28c84a9a7534c54194d78742291a6b9cd611ae616b46b454d3a5d65aa435e86130e8a2b1a975c0a90b0e1af46ec86cf061e479c18896b90c361894309858b0b124e640e392eb04ea534c1b794d7053e01f4089802aab7335ec6ae831b1afd535e5d88b7506fa291a975d399055e0af45d88cf38ec22eba5f9c0a90b0e479c30d86250b0a162c02f804712660744157829e9757161caf18cff1b922eac6ec80a90d9e1af4a6b8df12b9e2fcc18895b9271e5c5a5f9c587167a1614679858b03aa4bac5f955cf8b0e02a430d86250c260abc138827523ce57faa6bc5870742573c4c44dc98b0e162c054827b03ea3724a6b96ff0b0a161c2c581df19e65cd41b3838b071a2fcc0ea8b3d036a35e2b9ac587015209ecb938dd90c4a1b3c30986bd0e8a0f141b78cff28be2b04b9a8ddd04fe) (q (ReplayFast.packedGroup 6 0x1cc038805d00d632b41f74307800e161c7f481db12a2001c2b8850d060e3102656c13318b10c1e65180df0d9a189435e83e709ba053ca4e94c5077e0f0c44a801f060e0d5408b4ca38c361614309858708524b3490d85ec98b31b3435e83e709ba053ca81811698831b34311852b01be02b49cc8d8f1813302464385351905302629985371975254600383fd12a236546048d491b1e05dc614c3b51b05302636786bd0d861b34ae5800701be186c2388503015a4e643ac80a90eb64a9a4a8c4d30aed14361fe8d890b0e3fa42438d868913186c2c286130b0e17b4966869e87fb16142c48427293d076e003858703b60ff4244895100fe483c7f48c090d86254424686cd0b0e001c7f4850d107216e49cc8c290b0e001c7f48bec9853188c3668525195632cc29a8e33030e35b24a8c6cd0d7a13740038587291e3fa44a88c0982462fce71484871c41254600385871fd21b34361850317762fb4297972312a12fb65f68d7092a318943098cb312a20e141b88b19077609d25f6cbed09ce13a46b44bed9c3a13bc6b54bbb82964e9a4a8c5850b0e32b46578cb30c721b743a0889925ba4a8a244c3fd03b6001c6a584890af920e62c2858900fe11c49ac9524891b012407c8108891316142c48427291e0fbc6d6846b09110ff60ed80070d9a1af41fe948f09b912260ba8d0c87fb076c1fe86cd0d7a15c426e43fd9b5236ac0ed848d000e1b0c36685850b0e3fa46d3848707fa042407c85091abe13ac6568caf09121f5e2e98db089131b342c285890d7a10a4ade43fd800e076c6a585850b1234340ba8dad2e2210a4149cdb10e3a36aa0edc007007a1614309858901e6134c0ed829307fa12246d58dad091a493ca39956d1a1a0fbc0bc84291b4636c43d987231b4112366d48dab009201345858d5f25a6369a244c0f309a6188c2c286130b0e16240a78b3909120fbc23e956d2e66056c1c883b92d565c4a244c14f1672134c36186cf0b0e162c0308075085210841f39473091215949d3848d074a0d34a3e448d8b0e162c0f887d7076a123468e8e1f02f2380a3ebc6130c361a642c38e2d1a42389c9e18e3108aa1a04651448d876a1f5c24688158e3a349a246c17909191f5e38e8e34891b38247028d6508aa121c2758c8089131b0c366815f07460e7c2b6938f0a110ff614980f309a600fc31186cd0b0a161c2c48e2f1c661494714841b01923fa4710848707fa0fbca3884291a4a38dc017845502f2127470588290f664f846fe43fd81e6184cab6815c8527134c01f85850b0e162421383ef088a11ac7f482931c5e38cc6928daf1c4200bc03d80c302f2053c2088e0b16721ecc1848dfd1b86051c10192db0f0e026c1e08dea852715cc6d58d0d1b5a05e46d187b30e4236820edc00709a6076c6d682930b0a162421383ef0a9e38b42c38fe921a6387c24684e70d86186c30986bd297212943ac8cb319621d74054429389a6161c7f481230d9a153c36185871fd2140c079803d0b0a184c2c48e2d1c3e139c6568caf135a493cab683ef0852174c71a41db8a9e14bc00385850b12076c21383ef094a15ec2a790d30c461b3429785250d86186c30986bd29721d6405492a70a6a0a4c3ae8cb885271b0c30d854f0eb202a42ae875d1999076e2a7852f0aed048e244848d1c35001e3d08d85024636942b88e17000e355431180f30d9234f4910815f03b6061c6b341db829e0e7c09541238b0e16247098123081610443eb41239b0a076c708856f0246385a0edcd85052612640038d550d9234f40628e13032215f40ed89511acd076e0038d550d9234f401f85870b1601240a493a728e6139427f8d1b1776383c0178839090e1df440a878d07fa4f6c0fb827b03b607bc6e64bbb8b0a161c28787210e3a102c6148df296171b0c3668049009a1422582c04726cd25460038d5503022fb23f5c0f1249d1efe236940e8f431b3435e84d88d93011c4a84293828a384a091c0071aaa00e40c181851ace34f402494ea800f001c5858df28213162c2c480372d7d036e14a80da814b083c14987ea812f03440cb4007814a4ee400383b91b4a025c70c861b0c261a6ca4d4007800e2fcc04bcd85014a059c0b58d1b25aa3852003cd8502461e542c2858b000e346c01b807f04c658046dd8e0105da0f0c6d2813d021203b4077924f0092359a003c1230f0a2c140038d3d00f6025c12192cb0f4236ea003cb050f7e048c3648dbb0786369409e80070f4309343d04b0581962fca428c2951e851efe17294b11b760bb43d040a59b0a0edc6f083f31b9a00c4021812323d202940fd83b91b4a04f43df827f1a7a09ec96247bf9c221a1c3df92a08f430ef470046c9808e086c09185850b1600eca5881d104c60c0417282431a3638040b98007026a3614a758d66814b38442c2858b01aa03240678de11a7a346c0528263160a38046dd82432975048e09183f3865651aa091cdcd0246359c09a83f30062010c3648777076e1e846f047d78806383a364c40b0d861b3c36485870d7a384c20894a110a11efe3df8e108247048c1db8de08247048c3d0c0d11775048e6e681fb0246010c3eb80310f4230243bb47a18b0a161c20597290f423862614d4ff1c31302609e8bbb87723692091c14d02463734021803104f60edc6f081fb04fe34f4095801f0172030406c80dd1b4a) (ReplayFast.packedGroup 6 0x2054690478d82f230a23b2ce350e3a38b22eec0070d86186c31185850b12109c1f787650ae6352491085dc8247001c09185890b0a352c0edc4290911048e003861b0c26076c34c81232e4615c4a4d8e35293a0f0c1df947f1c1a1cfc56141238d86186c3ac812301511e0e210971082475c8c0918d1a83b7001c361861b0d9a16142c4842707de1d942b984470bb9048e36685850b121af40918427291e0fbc3b284dd03b60394364886d0d86186c2b985dda1a61d6424ec0a909071d6c9538e2f0e3a38da183c71d1a8d076e6a981238b0e3fa430d86230c265c8c091806f08521a64a4d8d471c56388c2418e370ae238d49ec80bd08fa349c1d4845501521d6c54741238c46161430985870b120fbc2a3857708fa17742f6949b27b2351a072cd470e3a350a05bc00703b602dc0728007060e161c7f4812317e6161424e85dd8c26186c65186988a1b07ec124827f286512762f6949b1c56121c711439b801a22ea183c007060e1b34a479706860f001c1fe85871fd202bc01e839b009203c418393288737001c2c38fe90d9a1b0c284861b0c261af42b98bed29721d6405481b38eb62a9a072c5871fd21b0c36685850b12369c2438da9084e523c1fe83ef1a1a111401780c302a61e1cb848dab082203946af850909d64fd455181f70bba5b346d840e58f823434061802f007e06cc9c78db1063234e43cb8d9f1b3a09fc0fd81e11a7a067c6d094c51b3502de0ed80b7000e16142c3858901ca109c1f789511a922a6454b82d98ba6388a072c0070b0e3fa42c2800701ca10a42c385f3015e186c312821d0426378c6e7829f04fe28e2072c9511c46186c2c286130b0e0e6a05bc1db000e186c2c286130b0e039469280b705b238ac1cdca99093a2a5a16cc39b05b20ee41dd8dda85b30e6c16c85850b12109c1f7844502a61e1c061802f07e200f428691790f1d143601f81f71a7a0eec6f3439b85b216142c4842707de11140a987830f1a4f6c13d80af04fe523c1f886cd0d7a0e6c1fe803d0b0e162c286878f00924ca40788d4f067607d23c7c427294215cc414450d8ae62302183cbbb0d861b3428642d987e21b0c36682d9060e2eec286c5730a050e6e08284dc860f0ff468384271a4252843eb42d987fa342205bc429016e030c06382d907fa34e468940b78b0a162421483ef088a02dc3c381531a920b662c2858908520fbc0578d1f08e21434461839b043a084c1838de504fe374205bc5890b0a10a41f780af1aaa356405b807b1a920c1a05bc0af1ab235542c2858908520fbc222803f016e1e443c787dd0f0a026418383fd1a26359433e82a905b207ec6884d658b0a10a42c385f1266a07dc10c8d151a1e00cc69e8d20860f16142c4842907de186c3128d1f08e2230c2868a39060e0e6a6acc42925993556214827b2e1a354c6e8827f259a379269cc5850b0e34e26a9c5850b12352e21483ef1a931294b804d3d88224f72692c5850b0e16246d48427291e0ff41f78d0d088a00bc03d80c301321e1c3c1878d016e09ec692970d1b3a09fc6cf8d398d2e485a692cdb1036636aa188c33128d506ce209803f0d9a1af49f084dd1b4253146cd820527ea357c078830a81cb076c07281b3000e36b42c28589062232be21497108faf13ac54943118b0e2a642c287d7152d06ce07281db000e06cc1888caf1a4a0e8c2b3815f1b1d349605486130d7a1d0c68dc75b153932be71983f10d861b34716850309ce2a4a188c0df0d86186c23880ad27322a742b887590eb602a20d9c00703b603941f8849903660c442b888c18d861b342818bbb10532fb454943118b0e2a642c28a970c36188c309858908fa0fbc214849d1c6906ce0578007118600f499488292e12001c0578499118600f49948829062203b4064803f1b1615c45118585152e0fc436186cd0b16140c54984e71ab24ac40fb81b303a2370a414c3f10d861b3407885091526134c71684eb1ad91e2e1bd87408623230c003803d2652161454b9399153a18e436e83110f16204c44b874106e2044ca16478b8b0a2a5c9cc8a9d0dba18e42c38a990c36184c3c543118b0a2a5c9cc8a9d0dba18e42c38a990c36184c18883710e82226496e878b8b22173c24e43118c4a1b3c30986bd285a09d41e1831081cb103c0ed878b0a5e188c30d8499000e161430985870b122a5c54c80e508fa0fbc542842908aa349c24ec5d10d322a6a072c0070a5e188c20780c9007e1b3406f8caf0a562a5424e850d1186230436686bd09ba03946c5449d950a02b429893991539039606f803d088a0f9c24e839b105207dc3dc92db27ea051c6ae8d7f29665314072920905ca0c0c6bc8d7d1af6360c12293ba8f1735d43c58caf918651cc29797088f170324686807b08aa02648a5878a860f084c14f41db83b60c1c6ba49518b0e3fa2183c1db060e3424003895109a635240b98c2892a3161c7f48951084e184c311847d0d7a1d0c36686230a56361c6c48d8f090e30224a8c5871fd21b3401f80af007a1af426e895100be07dc99480f11b1634246c38d5d082200bc0618cad82763166275877c92a31b3435e84dd0c26188c2c2858907de11f407385871fd200f48bc895118b1310618d896092a300fc6c58d091b0e363c6ae8411005e030c0bc813b09d6360c18183091afe35e4101877c8a1b00f436685850b12)))) (q (q (ReplayFast.packedGroup 6 0x355a04dc0b7000e0024a47861b0c26059c34c949a813316142c4878280f3001c269800980121b3435e84dd016e01e40b7816d1c5a363c70487b31bf602643918e34813302dc004816f0d9a1af40038d0f084e13746c786c91a8a01ec0b68e090f6637ec06585850b120fbc2228d39021a076c6f48dd518e6370413f82470b2a026a03cc0090d9a1af40038d0f084e13742c2858907de0ff405b8d2302e2342468c87b31a92345469087231a4d002668780090b0a161c2f68007084e16142c484a507dd00262c28589000e343c21383ef094e002405b809f028a16142c480071a1e109c1f784450d9a1af426e83fd0b0e162c0788bf300f207c40fb8a3f02520264a5091db1186528c19d86c90f11026635e800900f2161c2c581f100e21b342d084dc80f303c436686bd000e343c21384dd0b0a16241f783fd00f2344c614814880f3371c05b83fd17e6002404f81450b0a16240038d0f084e0fbc22286cd0d7a137401e85870b1600bc9c794a123b6230c3cb8777013a1e14121809902a601e4108924f022603cc0ea8cd2842316142c5805f008e07443eb40f18012027c1fe85850b0e17541088049009a2c2c46788cb118a35cc07284eb0bae03c468e4211801217540038d0f084e16142c483ef07fa00f416c8a3f01e300242ea80b7013e05142c28589000e343c21383ef088a1b3435e84dd07fa161c01780cb271e52848ed88c30f2e1ddc04e87850486054c96587d70d92341a004c0071a1e109c2c2858907de0ff405b85870b1603c41088a3f0196002443d8129916637b2004c0070b0e3fa405b83fd1a1e16142c48007084e0fbc04f80f1007a04a451f802f1192051446187970fba4b6c3c38008825303c436686bd1a1e1374024801900ba53a441494c50bb900260788319016e027c0a285850b12001c687842707de11141fe803d0b0e28fc004809923b601e4a508129249d232636686bd09ba16142c581f71b66371ca6281d327ae01240748132801300bc04c81530012351c69a94ef1a7d0b6636685850b160b623eec0f1063202dc04f81450b0a16240038d0f084e0fbc22286cd0d7a13741fe803d0b16011c06e8a3f01961f7416cc1f71b6604cc0e9421181e20c6405b809f028a16142c480071a1e109c1f784450d9a1af426e83fd0b0e034420f821101ba3fa446182d90f2e28fc3eec6c9005e4b6c3b48787013201e400494031af50b660788587000e343c1088fe911861b3435e842709ba1b2420f80b701a2027c0a285850b120fbc22283fd147e0cec02288c905b2233219dc585013a090c1238ba71af1084636686bd000e343c21384dd01e2107c05b80d1013e05142c2858907de11141fe833b0fba28fc1088788947f349c459c4a529351f762c38045007e3fa469f4789805e161496d809d0f0e090c1238153174e34ca20fc2090402081c6e294c51bfd0846003858704210cee05b83fd1a1e16142c48007084e0fbc04f80f1029200bca6182a11b8e03440a284450676351c20f92c6867700bc2c381530f0e4b6c108cfe911850526312861b05420a7c2c285871a4e340c688827f147e29042e884a5148503c60038d531a1d027e2c28589000e343c21383ef088a1b3435e84dd07fa02dc30d86251a42346c3c487dd042234e46f381491a8603c404f804b264622cc13f8dd281e3060407841498d9a1af419d84dc81e34e3c6b5409f9a1e001c2138d391bce04346e981fb016e0ff469080cb0d9a1af426e803d0d861b3c2c2858b29220d0465194b301e20524b6281db013d084636686bd000e343c21384dd0b0a16241f7844507fa348405b80cb1a361e144a8802f1c62084446193c31ba6349460b4d1b82a6346a692cd210c4a184c2c3948b0f220c0ca6282771c0e36fc1268a288423343c1fe8d2112a238c470e80b70b0a1624003842707de111436686bd09ba084468dcd4306771b246c54211819600bc2c3858b02a61e1c10881f103020cec6b5421183ee08443c893ee92a325440034d0f995e02da683cd990b0e362c6bc8d5d00660814020877d09ca13ac8ed8d868fd701243f54caf832215fa1fec007016e06441fe857e994716142c38dbf048e328c6fc971d0cfa17b2651c5850b0e4f3c99a45dd816e03142c38007084e52848ed88c31182528c1fe85dd1946349c6908d071a3a343c27582050ef9328e00383fd0bba02dc06285850b12109c1f78445007a161c2c581530f0e4b6c0fb8db3009607c403b80e9030231cc1958d6298b3340c614c6c91a1120a62c38007084e52848ed88c3294616142c483ef088a1b3435e84dd07fa02dc01e858b298a17743eb804701ba1b24015921900f207dc10d882917e703440658d129053230441448c3ae5a387420f8e229183051409b8d6a90531ddc3c280991a111f5e2ee94a31a8e350c6998d031a5634fc20f8145040a032c62c4797808a010c6e74791828a050c6fc45dd806600bc687412381a65392072ce3129da388a05bc0b7000e03946988123291e1b3435e84dd0d9235d2149c21f2431076e18494948247076c14940e5800e048c2ee80e50c36001c3b286c30ae21d6405497230c461b342c285892442151c1f784210a06120a3b2c5850b1232ba072c76503b603923b2d3d90ec91e3e1d0815e8f1b1a04a3f47658c261af431186cd0b0a162423e83ef09ba10a436487650f1a) (ReplayFast.packedGroup 6 0x46021b1c03700760ff4238859504860d8c37686e90c9a0fec4f681b5074226441b98409073a3a6a204c09511b10d8e2ee85d7093a165423883630de21c9c32689dd139a12cc34289490db610241f989ed0b024e0c42a885328460b2c97789728d0b0d8c1d08991001a04344b9464d8eb60d8a2eec5cf0bae12742ca847107fa0d8c3ad840913ba273415a855309661a8424c964911b1175e01c803d262516864f685df1405165623883630b2a218c3ad89008b2b11c42048362893b00e401e84bb0a761382246c4bb0a7614aa238c03d0072152426d43fd86c60ff4210d4670a8e42b4204c75f0eb6280a1fec3630ebe1d6c4d2942f134d0bbe1a282c905dd0fee37686e512910d8e1d4836314160fec4d4946703e10fee1d4836314160fec008800f00ce01a41fe8123078217dc4f085492dc2237c0b1853321210ff61d4836303e2282a1fdc06500c600ec01e806700d2173c2ef940913e50d8e1d4836313520f2e2a390ac86c70ea41b1942f14250d8e1d483f313e20f2c4f08531290e18f436c83a1132a0dec3c582271122210c8e3836311bd0fce01d803d0dd219142d443cb87520f0450984bb290e00e401e853b09c21bb44a781b511be00dc01d8537012a3a7a1e0c4bb007200f437283c08787160495f43c18a86138219dc039006e433a198c63f26190c4601c803b1efa425417690aa861700e401e86ed2d720c1e36884e086034e2428a41538c8a054a16cc4b30dee1cac36b931d0e7e552a153c6390c8223e2130c963068a24fa128c973068a2522108c0951d3108162c0886b0f8a09420ffc9bb0aae27720f8c761142507be9c183730f8d054e3b08a0a8293025446f41298e1e1bb416895ae82471b8c326410d85a20d34b5c41098ac2158c4d640f188420f2a076c27f054d0306342841d254102de0068a6e814b096c1e9407980f21b94540407980f21ba453d409b8ec229fa03cc72500f22a0c3768a4b0daa160404c8a790ec229fc1d385f914be29dc16483450dee04842598bea81331afc35c853b0ace46fca1340798dca1d6c540404f80060f5c36686bd00f204340274053872a045a027c09f00f2013c04c86130c46000c1eb80c100a6007c053854708ed014e0a786cf0b0a162c35e8053022e026c13183c1061d026603c804f0132014c1e1809ba9aa34dc0648de48133531403c804f0182189400f83bf0786225203cc099009e001c00183d70b0a161c2c5809b1b5201e408480530096013469880c71b3e098c02894a72ade279a03cc003000e013c04d8da925aa03cc1eb86bd00f1026e00380c10192035469888511b3d02660038d7480a700dc2c585891609013e04d80cf000e000c1eb86c30d9a1af402785090a0e015405b8da8809f026c06680c3000e000c1eb86cd0d7a03b407880530132013c0868d5e8133000c2c38dab1a86379c2b9857500a202945f68e2d2786115c647405380060f5c361861b0c46184c23f854b0aea15bc29e8d9f0eb2014424e404f819a030c003804f00a6000c04c8d311b3e369c02880a5078e13acab7881707f504362ba84d881e3026c06180cf1a8203049448d8881db161c2c48408816f15c426c409b8136027ea708002813b13ac88d409b8136347c0648c588137001c68680998aea002600183d70f41001e06580070012031468194c9052a48ca003c00700122eac0914007818a001c6a1800900a20c1a03cc6cd09c101562c385892141001e03e80090182001a028c42b1a7100265f993d90fbd001e14a80b88007001c0048765016e16142c3858b013207dc03c80031c62026c104820503fe379c6e98263013e01540f740038132000c02883f30b0a162c6e382631b65014604c809d03fe01e400180b700a20fcc001409f9a0a09844a68d4c80ab16142c581d104c2536ca4d405180a2371c6b08d7b0302036c69a405180aa01440fb85850b160c446a78d111b6652c40e882e5048654d204ec0790132015402881f7000602dc2c2858b1ab60274a5881d105ca0c041218e0d02d2027ca998d26813f01e46ad80b70012000c04c8007013a52c41808e0d02d216142c5858908e2098c1f78dc7084251ac967833101c902761f98db2813738c41028dbe8133001c00484d30132001c0048d8b013620e4690409b813202dc0038009291e4f14a6e8d571c4e034c0018951013600c43bb879527fe4fb46b580ed0615026638e809881371e5c18894a28133001c2c38fe9016e05140038009291e02646938e2b01a64f147118045005e1ddc3ca800309a61df46ad84e501ca4fb40a680ed025902667118045016e001c004948f1c56034c0a293c509a6356c018809c8007001c004948f278a02dc2c285890f220264001809b1c6238ac69380d309a611c46ad83ef006210847118045013b1df4072848d1b31026e00380090132000c05b8791291e4f142c2858909a6026c6fc8df71a2a3544069847100620fbc2108df5008a1df42758d63091a35fa04dc007001202640018009000e1c8c69088391b15026604d8209041608146ed80991b6d026e6ff8207040637b46e2809989a62c9a001c0b70196001c004948f278a026404d84d30006356a04dc0b7000e059c2698d5a8133002405b8007013602640b384d31aa102660038009291e026c05b80cb005e1e449e280991bea0114963409b800e002404d872309a6)) (q (ReplayFast.packedGroup 6 0x17c400a84030026003c00895f106c624a403180b9035627241fb80b51e910f2613e802d134a00ec0dd427d84fa00b44da84710ec226ea13ec02d04fa0d8c494834988e21d844964311806e00ec1d883b704dd09f60318069005a1114257800f06c602e41088039007609f405a8f1d1db20bb41758f3b07623cc213ec0b5005a11c424d8a030c7e084436f87250cda003c0318363017200f413e898d05960ddc115824b2c961ffc2278d3b069109f61d181f1824600b45058471024607c2130c4b32639088e3809556842300b44a284710ec225220d5c069002a058c201806500220e9c2b4945082c70d8c009801500d20e9c1fd94de829312cc28c402d829200b4032806702c60e340d5835907460fcc091806500c600dc01d806700d225dc48388df13e60f2c1a281b5042226a20d5c02d02c60e340a4837108e2048c032806300ce01a418c83a70446284c48388df044a0fcc4f981b5079626a4b60951b2339058e091816303560e9c1f989f08357058c0a4802d06e206ac091836300ca018c0338069068a1bdc1f98921130a19dc40094770ee227944f989b1239906ae1f9896682c700b423881ab074e058a0d5c1ab044605240168471024626541ce822b08e2048c509863906e200dc01d864b057a237c13996d508e2048c509852f0a6e58fc4d4422382460d8c49883a7121906ae0a486e1005a0dc42388363007200dc009803b007a019c18c82c903da06ac49689110c720d14130885b11c6192c15e827304464bd4b25426182460d8c49885cf0ba6567c49141ab829200b41b881aa82c7058c1ce41ab88e2048c0d58a13132a18e411593032da906ae37b8345063211c41b180130ce206ac4c8867728ee1ffc11889f9104624043829463239a556c1f8854f093226ec336964483570d14033836300260c640f682c90dc218e40b181ab036a216c2e785d32a1e567c33b8988835718e401c803d11d6108497a96d482c719c42c683630026005403380690c960af497485f30e0a16520a4c02d06e211c40918363006e00ec4a7894912160e9c49a86d702922394325887d057a24e445a82730cee4a54342889d0c721d0429785372c7e24ea0a4c123129e0e9c23889490dae24d41b1890b005a0dc41218641044a1abc0a483a31271052637b847112921c941b1890b007200f433b82cd0ffa592c342852f0b0203be92584e0805b00dc01d888308e2048c1b1806500c600e4008806700d200b44a78949121623941d386d70c8224d42fc812d127a22d4af981211ebe39a40ba83a324a224e2016c06700ca03bc1d383590db600b401b803b110611c4008800f0bf20f2c24e815d0292417c128834504c2257cb828958829311c40a49661120105261c092fa81df00dc01d88830246241c077839f024600dc01d8883120e11c450983810022003c01e88df07e627c40da951d208226a42548162805b00dc01d88830d5e00b4091806500c6019c034814907e627ca0a4c0370076220c091890708e2284c1c081b51d360f2c0a489a881df11c40918a1307020d8c498806500c6004c01d806700d207b44bb8359068a435487381b503be27cc2d289fc805b00dc01d88830d5e1b5435e86bb0d7211c41b1806500c6003c03383a707460d6405c802d132223ac4aa891107020d1479680b512f500b61b18013001e00dc01d8883074609041d38065002204ac03381ed0ce211c400a8421005a25cc47383770c825b54b0e852f12ce191463090ad2b6500b6007836300c602e423883450dee00b448088e306ee5b0c8738f2d062209fc1dd9108805b0b2c3958039006e00b401d803d06e6506c7ed8eab225e3e646f790e71e5a3fd43fe81ab048e4af4021807b01de44241e4827d07761e4c9f690aa8d5f1ae4238812306c6004c00a8069129e252448588e50ce20e9c1d1893512724a343ff8685252254e44a185958bf21004a31445782ce39da226c22b2d91112e370936088430d8c115822711c50fee8e682058ad210020ffc63d0409048e3ad81230ebe280c1b1892d006e00ec21089cd26020fec29d89010de227740ff888310fa0dc488589908843048c3ad89bb0842269c3af8a0307e627b431d844d06c624b401b803b0aba112c480888310fa0dc435789908897048c3ad89bb0842269c3af8a03089a0d8c496866b0e4e0894ac488a52a010fee3ad81230842269c225875f14060fcc4f68363125a19ac39385d707f654ec46c444d8b02160c4f685a513f1048e3af8123285e46e447f43c186f206d43cc941a8247048c22683c1285e27a2226d467285e26921e0c63d0b020f04372844d044a19ac393806500c6019c034845711a2231ca7c9087086222dc1b8838f10e222f43ff888488af18f42c083c10dca1134112866b0e4e115c2ca843110e22124ab086c9128a512c49c46c9a9f219344c6459593b253e449f4457a8ce0f04112866b0e4e06d4a9d837f233a10c43e296530b2911361b1942f1251112e21789ba88931bb48db4255870218fc2c081b504aa46642248b4d11321f2422588708893112422b970b0c1d09561c0863f10aa2174409886b0f96225c12a844d1699112e22582548d0b0fcc4a045a58c8a1692326c03900761bb41c591b68b4b00ec01e85a48bbb0e5444145a9807600f432785a88b2b00dc01d899d13020e3ca8e44098dba4d8a1fec7210e3e) (q (ReplayFast.packedGroup 6 0x3b0475687231d7d22e60e691a5046e1944abd9582916b038c25748b380fe056a457c76b0af1227e1fb933091270b249c2487d86fa5b3a43dc56725091fae1d18988801f003c3f5486b801e4c3a431c00f2b8111e600784788d47003c351474f801e1d3a099c00f02652176007889290b7003caa2443f801e10fa429c00f23c5214600792b485af003c16b4839801e227a414c00f2801205e00791d09007003c6094513801e144a3efc00f240d1f7600792a48faf003c8c447cb801e49623e3c00f24a9142e007850a8f8b003c8fb402b801e00aa03bc00f00ed1ece5118a291fb2289a3d0c121086a12cc3ccc0b52d591e5e12491c28f2709241228e9c8f232bf458f837d14451b7613a8239046e056a221c08d0885077636e81dc8f1b1cbcafb46cb8d9a1b1436586bf2c691e2e5dd878989723fe23c3c38326891e1615e96748d3b199c34e47838cca559a076c0c701d90f0611383c084ab1c9412a47798e4a48723bbc56523dd1dd637d8c4c8ee71ca4b2e476f8dbe576a3b2c6e12bc9138638184e080c7126c03141ef844e07ba3b1c4990f191b26320878a87a3187c1e846bb8cd6200a357c6692d751a162aa936e85eb0dcc17a403785a600da092c1f90249193632e8c028be31bb49a745dd8dda445a2ebc6ed21c50c3e376830e862b1bb418a45978dda165a2d7c2bd071a55022d4c55f27651696395954a8b431ca43b945958e5656422c6c20129e91466045920289f30accb3544e1896649e224ec701252511c6376954c88af1b8442d42f58dc20bd2227c7292b85108601a933e87f718d488a43f3861258a21e5c3a102b50e6e1c2838114b90d8e00783ed097e142c92a80a108fd0cee25984f72206208c41a433584fe3d52189c67324ea0ad430c9322862307ec98c80ec86171ae435f850884fb0e6c45f4223a026121c80c414d8dda0c4a07ec14d01fa0cd4095812f0a02487a108c40f08363b0a0a9c2d102a507c605a8661092e1254306868726ed06ae2f392f882c7003ca8a41538e1e4e72091c02f019e1de2086d20f00ae136a077c73305a6513a034c06f00da17d2033c6f50cbe0fdc2ec80658b5e4b7c2484063885e197c248403b85920d1422540398046565201bc6ed07220c3a016c13b0272452200acf2d04fe439a009c00f00924b62008c5e50d31003e016800f058e5ae437683b12bd9003e016810d001e004436e863906c6005401c8037121a08acb25802d021a00dc00a8013001e0dec18888e6806f00e400a800f00221b7431c803706f61d8a01bc039002a003c00886dd0c7200b41b180370076018c3a088910ec2471c33b88e30bba24a2031c0150026003c1be8311115d00f6308862104ed00e6007873f0a5e00b4086800f00721d844b690ad12b214dc45c40398a5e003c3b080390a5e003c01686ed06c624a4856849d122a14c448e4039802a1bdc00780110dba1604392802d0dda00e401e867701de1ff200ac013068600b408680110356048c1b189951222255437b816325262622009c02d021a003c00886dd0c7206ac0918363007200ec1868371002626544888955002a1d0444c92912a72058c4c44015842200b2009c02d007600e4186839506e2003c00886dd0c721084108964a802306ac008803d005a261401d93f70c8a26343b0800e802300b4091836300ca018c01c8037002600ec01e806700d209f400a86eb13e604341ca801103da259c186888305420d0ca9e89e92b3e198411189e4802b09f4007802d007600f400a93f711f204341bd89670cee0b343ff87fd25224b04016810d12ce048c033806500c601a44f9963302c6279200ac00f002a23e4322876111fd0056007837b03e2003c016810d0ec2054c13e822b001e00b4376801513d2259c32486d7059a2684b25849d0a62274a00ac02d0dda0d8c0098015007600f403380690b4e19142fa94df0bae10020a9c00f0246054c4f842a7a056115c7b5427d801e00b41b1803b007a24849fb86450ec224a2108c52f061507c6007802d007600f431793f7054d06ae326802c801f00b43268471035600440078900802307c4016400f88e209f403280110256003c1b18063017208444d3803706760ed446c815b0793025473883499cce060471e433b869211c401680390022003c01d830d077223640ad833a869311c44c881ab006e00ec1b8826f12020de446c427d821a00b20d5c471005a00f40d582a108e208444d38363125a048c509802d120219341d3899112e6236411283792b161dd433b41ab8dd606ac15e8a0284a31004b534211805a00e401d821107660edc1864211807a11c401686ed0b5206ac5018123142619c41b18039002600540338069074e52142f987052d4e473420084f909bd06ae2388363125a00b40d582a1054a24040f8c3952b3106ae23889ed0cfa019c03485f708e20d8c49686610246284c016801300ce1934086899103da25cc115959f25fa27e2016c27d03e2003c0318363017200b423880650076019c03483a706b208440d589bb134e094405a81bb0b4217dc79c41ab8ec206aa108c1ab06c60d220d5c1f1005a0e9c4b68363005a24a40f881ab0b9e0f2c4fa81df0e0211c450183c913d218e43928013001e004400a95f104220e8c4c6822b0ede092a1e5c3630026019cacf83a703d906ae01681f102c627d403383c900d2) (ReplayFast.packedGroup 6 0x3dc462c90349a6342a47f981811e5534ae32b85189a4b3ce40c0900093bb27747f64d238d021a1c8904d1f85be00aa68ec177182e40ba175c2eb1ce522264448c0302de393a4d2c0d11349346e0ba81771cf534567bc81731d09278632b827485e3184417849bb93c226ea4d4c9a9206927d607089f49a271d5c3164d11951e126c54e4d0f817e1e6401196d09a0f3a3c0bc90b699a755cc3438cd29a0b2fa481c49d98d0e27624eec683203526064ee86831301340e6828d0293fb27f48184cf1926a341c4d48cf099a7334c81a4d0984ce55e2682c6871a09334e66990829a0f1a1c49a4d058d0244b2681d1250d0645f2678c6872069300e601903899a705ac7b84763a8fe1d8c3418de4982f05ac0b88f6e88ab1154734499d933a305c7774ca3898e494a5f5c1bb194649ca11fc2d3047d2fa65f48beb20e132b60bc8e7097d305c45f44c4d82e205bc75a4b03960631340b7816b1ca9328ea3483d0993b3de40b38e8498b3059c73e4b05960a3b72626cea702ce3e52143c28724250f863e383e107a90a1e143830c985343048ad816d1d8d0b5e16b9212982f060c7ab4c1385aa0532496c92d1f91300e4448f74910f221c86795dd1ecd2fce73c81671ed910868159031205a40cc103842097d705bc73d4be982da3a025dcc16702d63b12581d0a516063dea5d5d1271e4e061c7f64b378c26189413b425b84b609a43164b358c26189413a4b33802e056a598cb3116663af40b88ece966705b40b7916696633a5c85e81792195101620280a696532ca4598816902e23ed2598d16702d63eaa594d0bd1f1205dc8654b278c2e4dc2591c6112c1d2c6e5938b1b164639440bc8f84964f2c9c0b6816902e23982593d0b902d605bc72c4b2382ee468c7494b1b9d16468c7bf49e98bbe176464e49e593ca27a2582c16702d6392a581c1751d0d2bf611394bc8e8f19f43a385df17d10f561ea802a95e754a4a934ad7830a421251fcad7147e3e8c17590da95af28fc17482e71f1529062ec85df19e128fe86b8f9b05da44ca19bc031006a00bc72d40cf819e0cda4f4c9e91eb604e47be40cf81a2033a19bc0cf01aa033474742e3806200cc0178e52834b567c8f981a5066e0b8a509cfcd0306424a505d4a7290602c2501c00304de344c6ee8ded122236d2183c6c1060d27f677e81811f8127e60c28ee093e701044f949e181a227824ddc9bb13c1279609e89e4937703544dd49f5843a26d2045c08b005527ce02280431fc127c6025820f00ed27b601f8eea862b4d1cb4782d5062927a609f813d026a3f3a4f3c1c706aa0c324ecc6811fe5033e06780cb01a63a92067ce87019e428a061c9d91e1a030c74349e5828604dc7ae49e1a7964f2479349dd9f2e1a047c949d98196031472145a58e0616924e9c7610ebe285a4e6c31b0fed264609e899093933b4c7b381811eb126ee0638f12936b17d4a8480769363103c8b849a99e0206047e249a783023d4a486c2471219269606380cd1c7d26860208cac933b06140c09026932b06140c08f649323050409a8fd2931b04dc0a28f60930b155456949818d0e3eba23dc6130c4611ea17fc6ed05fe1b4a4bdc4fb0d95221e867816d110d25de385850892e7177cb7d496d9de23edc0c3903a92cf32c42aa8cb892c70034562495f95324c2451c43e187c200aa4acd59f131125160ef855f07ee25124aac75f1505254625993252bb1253e38184b30a624c724a6c6ed0b0e1c34a0e49498f8e482a28ac4b30aaa1452315c62b0c42159c98f4945816a19b494395550fda1834b154943852a38922cfc59f231a53f23c4c7892a19250607c9552927f487ca23493da68e084c468493b868a06e249cc0712c811ece3d98a24926b3bdc81581811f7524c65dc9444925b40e40c08f048cff419c7bb82eb2089150e2a192370c2e544a2cac849109a20743e4929508b6562c33f8594920f012c10980768f271e4c483492982e605b47c34923816a1d42490c55b0ac62a5248ec5530aae2a4a48acebb1f52059c85d47e588961f948cc4911849a24362c780b0921701bc03a82c4920f436c1238eb492035bec51048fb804600a412048f79f96060478345b397f60b245de42998532249c3164413894a4bda058c413016250bc59a40b181621d6c59b4413966602c43af8b36850f0b540e840b181620ea456b40b1816216cc20982871661104e1d3841315e50c960ef866706491e6605f80bd004201b40f645b38ace2ca2209c66703be0e8c58d8b03016a0c96115828d2d161f32058c3a915ae0e8c58191cd01622cc2143d1cd1636153c2b48435164612cc1d38af302420ea43cc8ad68163199c11588f711f60e9c579870103be0b348a187ff0ffa1f4494892c1051a491498482870b660c7419280b10412104ca6848ff83a20d5446d48f99f520bac86f48eb871e222a473c5df0ec9239629f86e691b32e9c46c91e691c7086410f814c91bf0b2c1e148d98bc646d2468c8cb061e0b540f6410387b20fba040c0810205119630b861f08ca0204a91422f844e08bc3ff8360919b156c28a48cb85a20c3a060c2090181232610a830e8df308943c04663872e2962152c6630df1083691a86110eb1068610681a083df0a940f741e983d2179caf448b98fba1a7a1c8c3911171231e322869e91871ca4ae243d58a160f5245ec02f006a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc1b4413d827a2642286c6230a1936be6fc8daf1c6d2b9e57390289a0b1ae435f8506866b0cd48834cada0ca39e40ba8f6c968b2d845ad8b451c2a2d525f4cd0517d232b48174de98836103c8b64389871205c40b58f5e87130e248044991932237a409d8f5a9c9f3dcc0b38e7e95cf3da40b38e7495bb393c83645ff8bfe2b9c56e413f827e050c7c14e53808200fc77341a383460dba71ad3991c69394610c81ce9c9f40d40b48f709bd737ac83a4e4389725a6caeb4e3f88361df271bcdf917b90c460a380c7062138d611b865516462c9c3164e3389761372717d16109d6402a052c0e1014a11d2716c14f255505060a08f5e9c5325444c44e199d2205d47c14e119f6243140b38ec895bb0df456e4d7b9af60e0c1be8b468bff2b9c2ff8bc895cf0dfc1ba8383161113be70c8b2e873738441cd838315cd139e27384ef200d154e71485570aa632c2714ccb90aba3332711c0ab2bd602b2710d065205a05bc73c4e1f9c3e3e7485881671d61387e744816b02de395a70dd48d0aed386604a8c9a9187160c33388c29c2f1d8466d4e15adae5b0210bc21700252bd63af8ca492630fdc49841ad844a10d439481ad0d5a1ac48c99692835b10d4394920d035a21243558af490eb190457a45fb91361b7c1fa85fb10e9384e3af8cee88fb1294324847c90830f5c4204e1197f20dfc5a14e0597ba0dfc58f4e03870a0e0c5704b1d8862089492f45958c6e089c58e8533086202542ca4ae5ac3e2f8a520c3750dea380a239ca4108e5182e5d8875f175917fe1ba837915c9052616586d70a6a0df425986f50c1638142ff81489c1f00345b04e0b80ee1f740d5484b86fa14dc4254e09a2b2455c27490029c0b224442188970e4a12cc29a95a69c0712cc2a8860b2b0138061ba88849bff1d7c66343638cae0d8a6fed6f30c660fd26fdc761199121ce3b08cec8ee71dcc4394df987060df45df4bc386fa2f0a4a8c4b30dea15441fb920d12a22124948871d111d37de21a923f2bb137d636f83309be712f49a84df18bbe4e0a032c3f700c9182e16586db0e56182a58ec4b3163937be39884bb12992fce5f9902c88c702b48f58dc308ea118c324808308ed37b65dc90be9097444c4254deb9ef205a481e4d57a996368a494c67305665562442cd57110923e647c9138922b24544948e9502d2398a296d28527be029c041852c9a6734cc8ae450d8e62185c30f843b2af91106220922280f701ec2864de9827a26447c14de7857a593223dc6ed1b4258d2143c00307ae11ea0ebc28705f2075a6f2c031005e39623cbc2070f2d17ae2f585e900ed0a3e49386950d1e0a3a6f1c4db084e4d5a6f0c429120d377688f8f4104fe43ea20cc419081a45c219cc0fb067204c26ecc9951dbd375611b898a9ba716bc15e94fd0d41373e3378dcd89ae1a82431c0f310c5372e39190248417082c9f74dc989b649a41e7c3cf2919370e0718dc3281d371e515875f145d370e1e984609b831b1426c4dbf98ca2e4491c8c269b7712ec43695fc86e72a0452d8373145936d653f8ac306f628aa571cae314fd2c1e5718b0706fe2f1a6d9cac7073628ba6d7c37518b92f2e9758bcb06fa2fe26d6d36514b22b0c1bb8a7e9b4f038c9ef4da580de53c26d0c6ed2839085610a80769b2b44d487b831b200d363e36283409b1307649ba49a7934e40821a9d2eb14b90d461a9835100ed2b761c28adc9b0f0dec1c08a4a9b0b31440068c14816f02dc5404d7f8c320a7a6bec989187a48e45d44d7b948a59dc5b948df8e56237a6bcc235005535ce07996209ae310d4875969292c729fc4b18a6c87c302841f04b05960a3c5a05bc0b7158d35b638596a69ad735ac81d4209841208040fd90d09ad74d047bb4d698c36184c24486989acf19c4aac44b581e212d47f4408bac7200e407c808a9acb3ef477c81812059358eb468cee9abb006400b8047009205746964d5b98d22e6433b8c2c9ab3185c30f869e88bf117c34f4d57a3424eaa6aac0212c6d34be98b874293f3587c55d496da0663bfc0c08fc291ef25b447b818313f127766cb81851a5d27664ec89dc9aa757bc0af428581f20a126a8d0b31fa11e0e3948782989b4d746264889832222226a7c7292b9935362ac965481db07ec0764d4b8dfe55a24f3c5592d61120609a8480931b0e544f3413d827a26322cfc2190b3d11963138464887310e4b054c67839a319a188c0430621352610f96f0800b00cc00246058ce618122d0c66d0b4101963328064818303540604d478dbe4ea221fc6ed087d17464c485d118e13516022803f1e8934f671f81751da93476408941297732ee469e427d84fa238248ecd1d123a2a542ae8aa09a3b2aa45598551153d0ac69ec908f207605bc74142ad85620ab403b42eb9c9e0bac73c40d381a603147a64c179a3a3dd460b8f669a3b351468e8169207135166a28f7f182e3e9a6a2cd1d20e1350e0a181371ff9341e847903b02d63dda626d34703ea0b541874c29985231346834d41a7a62c6a69fcfa71f3a0b9c7c64d3d9cba05bc7d64c039806222473881751ecd0a1e14381d69a773c2413f904e869305bc1a44b3381e60a12431cb3310c534e654e8aa71fb22afa69bc53b02bd26764ce8f1a9a6b14dc2998c2e9427284c81e4d33a2aa114475e495f92be298a4d2c1670691030e4d280c298b3) (ReplayFast.packedGroup 6 0x1d7cb7a433b9926126c659433981ae076c47b42878ac6158454942638cba19a454d424d84d255e20a1c9bb135227f467884150285076e09794ab0261065e1bc8594801f151c007413f867211c2072c147027d02a620b8418813f0e346ea407d85a621aa02ac8ff03a901462a8833a80871bfcab1403588222682007c64f08f100266a08c16800700242a4803500060184361861b0aea15c43ac8d6913a6003a01ac0030a763572007cb0b1dfa013402485850b0e272c4f589f70ba60392003c98914520dec55f4003801e184c35e80070e8a000c028861b0d8615bc3ac80a921a614ec24140078766000e0078575013e000c60983c5001e15d404f80030c260154206861b0d36304c2b790d30a764d34a8681da8007186c361856f0eb202a42ba8003006a0f5c31285850c26161c35e85ed00fa001cb81874504ea0f14a628a031416010c3ad841f04c611cc7188d27082e05141248903258d01f631286130f7e01f413894c5078901f63df805700fa4b541ca94b311ed01663ad8af4801f1524007404f873e057a021c5850b1e1502007c00f07720eec68c400f8086188c04f938f001e52cc25092cb1dfd003e2be80430c46065c04f938f166a003c1cf8b3a8087065c14386230006186c3098043013e013c2c492cb00b2122434c949b0b1638ac6938dc5049a11445104489809e4b2c367848880b3013c96586cf1a420164244c48900e62ce42eac3b7061d016630d86130d32244402c858b850e000c1eb85850b0e53642c78e0d13d2327a2c4cb37298a527430d85850b0e556c2f6404f9182013c6d58003006a186c31285850c26161c34f82751a3217b4a6287631222280c486841f04c6234c96342638b0e16142f68d2100b305b440a40439182013c0cb86231b56000c1eb86250d9e16142c3858b1e1a0dbc6c182630b124f5c2ea80430d9a17b433e87b52d8a01646b094ad040648f23dac5870b0a065c3118f0d0d9a17b430d955a8d9b186c3098699293636622c4cf0d0c4a1b3c1b78d83076e098e30d86250b0a184c2c3869f04ea17b42c441978c46027c2c2858b032e52cc9c784a104c63bfa250d4b3069a34620cbc09f28e6188c30d86cf0b0a184c2c5819704c61b3418784a10d325c52250c5850b0e12242f680730942045c2a3801f280d1b36311809f28e60edc0cb44a18c36184c2a395fa832f18943098d19298a09c42378d2c80b301646af81970f6a20642508dbc80b3000c01a8059258e20b42508da88b131d8c6da41db8d9a1b0c28388c1009e000c01a85870b12076ca968c7329462fb43be8d8a8c470ecc6ba400f8c4618940078943011d35d61d88d198c36161430985870d3e5c4a2c7c0031b72163c7064d0d925e27ec226897492232cdc00185851221243600185851a3236e44868e0c800f001c6cf80cd1a19103620680029ac3000c01a92c71ae9357e6cd81f91b3931ce6b08c73040236da460c8c11abd36ae0018415082e389a6d1c219061d24466cd8da31a1a24446d84d219a4236aa6b0cc731bb5357e6d5813b1abd010e02180411ac13486690816d1c0d36f66e881f91b793c36a798d749e1303e44594f018dda4c4a236c0e1014a5ba2071c0e308da5ba20a1c9351aca27f41038143006a4a82730ce6122913bfe1a688ca9827186c3098c130d353bf6030805f2d99304e9dc869e918f4d1c60981ec8d2719c470e468d8d1a1a4a3cdc671118d117e324845f0c591206240879b1df912064e489a509023eda71bc6450c924faca4686a09ae70b0c31086190fba17ac34c84272369279631086290c3235ca210c9e5018610820a1c1431c6d3bf65f989e513920d2c4d2831b1f6d3bde28584dc9a271cc49004d038e660db468941779a0605dc4c04ee189aa4aaa3eacb2304de2c9c3ea81d282cf38f40b38ed29c2b385482f4ed58636426a71bc139028e3f4a022c04500823f0a702c72125cd34f6046852302b92b7e7028383070a2b7a692cd252169202e3908f30893f202c24f4b05960a38dc69e4ecf9d9a1c8489d4ecd8e3e1c7489a4ec9ad8642aa74cd4671d313b16443851d16353b0e039807506b13b068178ebf9f7e3ac60c08efa9d5b02fcaf580bc9d4f355c8444ea5837236563908d949c3b1a849fc869e881b103420b8e1c9a37346c7b74e9f8c925742746cd85195137b6350866f0be52ee66f68bb91f0205d47464e9da6ae10a426d4e9b97e61c8472749b1840e080481f441d883a106c4d84e998dca4cf48dd4e9781e622ca74ad06f206e05b473f4e8587763a12210c9c9134a10826abce7f02de40da23ac72f182e0e9c3ab967107a602b423a86bd1aae489c2ff4e5d9cba417a748c53520e13a3e652875b194d3a2e38e8c9c8bef087c2fb807306b13a262a4857a9d0f1a8434f84250cde100a742c3b3110d39f625c8423084e140c35c93129cef0fb437484de9ceb3414a264e4f9c9e40da0f1c1fb04fe03b40f187c10fb1327664e903c9ce718649764b3d8dca57d257ccadb15f2077c59e4e63a8ce388a72cc0e11cb13986857816f1d5d142628480f109b1397673c81731ed9396e7db816d1ccd3966052957c9caf16fca1e4e559f323aac0ba91369c733ecc0b98ecc9c6f05bc0b58e389c1f2ec47078b728103038c04045138a0e341436885129c2b40b40b68e789bf30544b6349918a0a141c385840286d3)) (q (ReplayFast.packedGroup 6 0x153c11f875b1522230454f423f857a08fc35048c18c7e28bc43c94d7157628bc55984312cfe212428b48798c8a505cb779275158229c4a2a886b8b06077c11291ac90b3591c350483b8c8218fc510482d95222acc5418a2f0dae0dec19845879b0e287c1bb8a1a849f29dc1bb8a5082ff161c085852f02fd08fe15e84b90b5e0e341e2823f049d0c1615e95830b5e0e34350824f078905fe00184b90afa1594440854f02fe0c141b8882d0c96556c15e8cbf24ea187435083c5047e093c1d78327065a165c18580291d0d20b63ad86f110761dd45968c9906f2190c217882c90772c7c116837907423172182c54f060a192caad82bd24ea196433786a10b9e1d6c378822d10762e6c67393ab114a2284948919f26125b3c617839f18d520eeb0291830ee2229c91d93ab16c20e7c5b9422d9976321c5c38431045a4eaa182c54f0eb61bc41828c99190e2c54b02866923921dc462888a724764eac60a83ab16f90c162a783050cd210bc3ba8b2d0c864724416cc6b2d1208949d588a52cfe56c4670941719cd1dd6b028771114e5a4a182ccbb0862145c4268771252a229c87893ab18ba0e845c3417f897215f42b2817f06e206d415e8cbf0d420f1411f8bcb049f0e7ca888df929ed08fe1828f00836b1594440839b036a332c6548cef168610bc32181db190a21241d080ef176256fc67f41b580061bb41b884b9070a1dd4590823f074203bc8d982d315b6313457c9551016a3c2c0b68e4082ff15940bf864b2ab60af493a866f0d42173c0da824f19de2ec467f81db10922134948929526124e8440ccc430f470e7c63f424f8aca153c36b874103ba18fc6508c9b16fe1ba40ed91d927424c4c4268c53020a1e94b76809e836b226444892911086471c0ed8b9d19d25b3c9848c6d073e30c20bfc565110205346658ca919de2d0c5088a15085e190c0ed80951092213496e881d0f921e9422d817f02fa04140c993130dda1ba45fc8cf9036a4e0cb3f80c1049d05362a786d7103220b431f842f0e822264448889b25ba1f2442191c70f46076c597883b173a0ad493a86a10c8a173c671938317ce0e840a6483b844a59fcad88f2e905b326c58b8cc303b5206665e8331191120563908bf2901f0e549b983ae80ab000c1cf838b0bba0b4ca02871106de505c02a47b599ba155467747818ac232aa0a6c77503b631b464d84ef044e4a340bf928b233a30c408282c703520d340a64775870a5c623b1c1151d091d1628b88790862324a38dcecd1d9e458a02ac0550baa39ca367c0d7184a3894b0446cd8a7615b20d1c5af057a0e3411b81a307891b0e08a81548d7b0e6c198469999da30b40068c688b2b5a1467f41498eb62a42085c53b021605246758ac3194a10c43448d010afa10c4297854f0ad2047428b8cc719b231ec42684b30dea290494a8bf50b2a33d43759281167d16562c086d90c765acc98e859517591a26297855b0a2e1dc4453868918f604742be46898de24eac5d6800d074a06e20a4c10b0a7605245578a8d081a15f4312c6d7023a15a453f8aa5129e188e1d38a6c8293042c36b853b0292325c31f875b19da15f430dc52f023a31a41be87411122471c43e93790b2a2e620a4c10b0c3615f429d852f0a9e15a408e815f0dae05246488c630b530df4198414985061dc444d884d0f5e211c41986d70b521d040ee93632656327c62786eb02922f522d4c4b326ca0df495c8c5b074e06e409885a88c37042c2be854f023a13de36b8e8f0eb60cc41be8c7c821714ec297810b0ec22ac4206857d0ad22a746888aa72bb2212441183a926da29121edc569150a5764543433b863204847378fd685071454b028517086232020edc54f2c0a145c2188c88832f07642e4410b8a7615f43b0810b032e15a470941978a76042c2be8ccf1c26153c65d83a707520e8c6178b9b18d6048416680b518f1042e2be854f0a7614bc0cb84e50ad2076c0af875f142232a450a8ccb0c6a126c32f9605210241dc81a88490e3a105c0c9819525ba208c42c86890a1e1df4031883b04020f1c407810b07b5076e3af8ca91996126cb02884910464db41d0860a832f15f429d852f032e0a0c0af81da836f211c96081b7096625444c48c3d059a5894090871b063d076e2a7875707520e9c3aa93cd09c258144248847109a208c41987af067612cc30d81192a1a076c0c784f7090e316219dc33b26da2e4230dd605109a4a543d788471066212425989511afa16a46038b6104562d7a2d4c1210b523f12270c54f1966317460f935f170d0a0e29783a3032f153c141875f19ba32a463f84b30a2a1bd40cb8849109a2d0c96e92950b765bcc3758cf90db2177c085931d0352175c62142838e520e841cf860b0cc21d7c66e8ca9188612cc28a86f50c6a10c409084e1108e1dc4b56872125820c8c18f82830d661e02309c6ff126116561d681b88b1f4c1c5e38df5189d162e31f91dd18f9162600187330bba4aaa2c2c58508621dd428b8c27253a31922c3c53b0ada15f22c2c7751925115e16484568aa33764ac34353958e2a445598a5d06a637d22a0c5411e2a06140c18ee88a83407c86344a1928626a2244ce8b1c9d120e19c8d6a88e32fc42388deb1a12327223cc3b11bd511c63408bf115ba342462c441fa05e060c7df4419980e4a0457b440d881a2b143ad8ac2881b) (q (ReplayFast.packedGroup 6 0xea423d86d3027a011416a81f500d211c424480d7139226a4018841d017a359417c83b1076e11e449a89bb0e3a08248e1838520dd02f638f8721134e40f2034c2e50852465c034933303ee263405e80ad09022b9a0a6c3a3019d042e385898881fb190c0d640cf8afa000c075810b029a2cec26984cb09a21b3406789292ab60af430e84b5075e0cfc53e40cf819e185430e95fb1d0a1a7a067c00309ca19f40ed83af04f619cc15a84190d42008c1ef859f0156221c62c8e4f054e033c1ce841b045a0aa43ec883d0a1e3a6c07e813c845b07dc4d88e1d05ee513a0edc00302a60e744439579064e0f120a6c10b01d614bc29d84cb09a2053436681db000646cc2a783a1060a08b415e8dcd0b5d0c162e294170e160fbc07880292d4d08b6378822d04a22cb45cd8c2f2642339a128d66d045a0c14b4041db8a9e0f5c6778ccb04a2076c4948849109a2ec441187af016a440c0c783f102320af42d789771b99094665482510c862d0a0a6c0eb021605343664305a38258120a6c4cb0a7614bc3ad814c836b556c15e8dcf0b5d05360da8305029906d69298dd3029b22040da814c88330ad471b9274821703ac085857d0a760f5c2978419195234046778ccb03b6206c1fd44198ebe33ac65284310d110c5695387b484a332a46778b4303b610c404a845c82ff33b42aa8cda8217042c2be412d81f213c4a20812c8217042c29d875b0a9e1d846768ca718fa1b5c2d4411d871617c2085c57d0ec20472075c17f021615f42b380eb04a22ac454e852f0bf22a9caec884d252a0e9c4de8a6f145a26e4161c3a315010946075817f021615f42b3852f04a22a241ed884d252a0e9c4de8a6114424a341d18a7284a303ac0bf810b0afa159c29782c30746094453c83a7137a1b5c53382fb964a289a128c57d0a9e0ea41d386710bf214bc4de84190dae094429784210dae1c1491295c710920dc42c388230dda35341f890e90b9a24f417d8314884328d43db8a1888331b5c0b342c38afa159c2fc83a3137a1b5c11f8a79144e0e9c5928a66847f0e9c36b81670dae08fc128ca6514ee2c94512423f8dae571c4a8800682cf2a4c531894f14e9050e0ef8d4a81d7042c0bf857d0ace03ac0a18c990a5e17e42a78283109a4a541d389bd0746305458a89b918a1010e35a80428287042c0bf80eb0afa159c2a785f90a5e0e9c4de83a90746057c0db84750286333c65d8c2f165a2e6c6358121044a02d4166912282871c141d3854f0ce21cbc297828309c2213494a841902860dc42ff83c5027e55e471281671cb604845c841438ec6050c9b586a116e655e47128166836f153c0d3828309c221340db92951b7d069e6678cbb19ce30bc5cd8c6b034b0b344a240eb834a000c0bf810b0afa159c2a786710bf21cbc29783a7137a0e8c0af82c30752069c11f870508ea108405a80eb2dd202ac037802300420942075c4a10d420f142f385e5073a4ae409886c300ee343c07544a19c4a0ecc77d4421959e2de43db8b64834f11b429782c3074e08fc0d384a085870e141be8afa834f02d40af83a709aa356473986a127e607cc0d382c30179069e0d383b11df5069e04783c5073a4ae409883d508420b5418481a689ab02d471284d5077a3bea26ac0b51e0612f63908ef889432dec5bc895116ed08fe6418c0b188a32041be911305b1059e11f80b52a1a059c778446d800619c4397846d2dd20b0e037806d0d2508fe25089fd016a114471e41a582fe042c2be8567137a0e8c0af81a5058617e42be8567137a057c23a852f047d11d61d386710e0a0ea41d883b70d42179426a82fb09be11d425e83152da113561d886ed09aa11d623a888685f713346fc82fb23e508fe4de857d0ace17e411f838506fa1e445808e2915fd08fe2fc83a70afa510c2b389bd0a9e0ea40af823f2cfa173ca7f88ff00de02d405680bd13fa26a41d8890c858719c4322879b25ae17a4afd82c3077a590c44341a582fe042c2be85670746057c4de83a70bf206941b8838506fa17fc1e28aff15d204fcabc81211cb50696085817f0e5e19c42be8567137a0e8c0af876307520e9c2a785f90a5e1b543829417047e050c350959f058255e41d988d9088223447428025099a06923b1c0030dda13541ce888708da0f120a1c5e50bce050c05a891109be24c425e839d0802231c2e641438ec6137c25e897b0802055402285cd0fba1e640a1476380061334a8689110da602bc01f882913fa26a40a184512af239ea36ac17f021615f42b385f907460ea44de86d50d4255e41d98ecd1a651b562e7815f0c7e153c29787630daa1bb426a86e90e820e7411f88d3016a24c23b1c5cf02be153c2978763047e23fc05a83a703e619c439787551222137c368897b12620e741d982e511c6387403780ad017a2fcc57381fd090124c644380d71df5244600184cd2a1a1b4c41483c51c4a55e425089fd121b1144722482985fa0e7211fc63f047e1b5c3a088911086471c141887d18ad1d8e33886450f3617a4afd88290ec60e7474a87211c29240e38e871f1e6523fe46981dd172a2e7c7ec8b8c91a72264448929110860a0c5c58409911e2e5a11fcb83170210245c2417f8a7615f40bf810b0a5e15b411f8ac711832ac43baca9d0de21dd211fc54f110208fc3ad8353105a1bb4aad82bd072a4c4cb2792d0847f) (ReplayFast.packedGroup 6 0x365c81d8517075e21343b88673252a229c22e82a51ad63a0c238816d24e243c4085423f897214440af823f0e1e49c42818423095e22d406e85018ab60a9c2388d6a847f36142ad84310a2e37fc3b88669114e474c3af81b880ab14440af92a700aa12b4255823f06730d44116423f8a224a9c3a28771114e213494a815f20761bc419c85852d263a0c3038c5d02da0d8202ac511254e1d143b888a71bfe015433483a50b09018e071820918fe32a428880450ade1264297815f19961564b02908b1092208c38c87210e3a1c5483390930856087c2808cdd0972018c2568293047d018e6808d4900c61c2c8e74501ac0a2124411936d176212ccb1283a51885000e0018d1289fb000c68144f780064ff2278c0030d190206001808088bf000c22f44e180063b8226ac00313c90da60018368814b000c05244cf80063962265c0031c5912d600192aa88c7000c23141d78006075a19fc003067d0a3e001828e85ff000c17f425b8006096a250c0031b8512260018da08903000cb10408b8006022a23dc0031a5511e600189488533000c14c4475800624fa238c0030f111196001846482a7000c0a9446d80061e2a11dc00304750966001825888c3000c3c64129800604a222ec0032dd110860019592883b000c30244198006579a1fdc00323f50f96001953687bf000caa143db8006133a1a3c0030bb9079600181e4864f000c193432d80065172182c003243d0bee001846081eb000c07a42f9800622aa17bc00323f10aa600185188507000c316425180061b4a104c0e3041214bc1cf855b0a221bc41d082508413038c02284990a5e332cb02884903eb208c9b683a11761038e2a380e2836f07a442840e38eb6000c28881b70972038c0af80450ade14bc0fa870f24e2140c0938423050612b4428835103d2100c1d280232466015c15382088507000c25788b501ba0a9c19682098f123a6a0fac1f5095a12ac36b82090ab2422c0b1871d0e42424c833821f1bf208fe009969c841330846448c5f0c7e59620b1d08b0e3a1c84849906706ae058a0fac761047d06de022856f0a22038c0af8feb211614bc1418771113607d40db84ad09560d4410441b7836e0d3411641f5808a15bc28880e302be3fac84581f5090612b4255871d0e42424c1499066854f27746bb423f98fa329c0dc837d0dae18fc947422da1160826390906683eb07d42aa8e1683eb1d8427b40e3808a1d6c071414d800612ac25681f50bb9038e07184990a5e0534116820919125814424882326da0e845bf42098c7e10c4104855917be0fd444c881d08b6024404a809f1641082621886d70a2e0cc4424838310460822116c52f036e224442196051bf5053600184b909320e842ee814d095a12ac0fac1f5042b0d541ab8850829b05340d6c761194d05360a685591bf5053621885171092208c3b08cc926da2eba071c75b0a223fac39484990a5e0a0c4248771103a208c44d80e3036e1b5c0a68c9517b2322425986f50bf64db41d0839f05922d120a6c63f0862116c35e8091013d038e001852f0a223fac141884910461ccc2b78499073e0e2c1d0814d0bba1c4410a81ad095a12ac33781f501c60d5490c8914842b32d49b68b9284132f7c9b685ac83eb0e2c08e83c5282a045410a41db91320f5c9fd41ad835a0d1a0dbcdfd194e5b045fb41ad8ec2048428a884d0f5e15542598ca70c7e44ac36b833102da062a0a6c4cd10064b5448a40458a8e0112075ca2f169a2972067c6f1275501a61a2889280ab156cb3686f125c5011602a814d01d6015402280cf0a760f5c297857d00d22a3c5588aa715022a7428a8849109a207494a83fb158626f41d38a2d137229ba034c73d09a2132c29d852f035a26f41d38069036e2a8411f8a86836f1b5c37a81b7096608fc1ed8a732c4a29820dbca6705f629e20d6c761151a189455740cf8746015602280eb09a60154067857c81fb003453040cf8a7614bc067875b1181033e2a78ac706a620b42068929101d01560758045019e15f426884cb0a7614bc2a78055035a06dc00183d7153a2a3c8d98a6f2476229440e83fb158619a4558854f036a0e8451680fd28a906de265852f0a76153c02a875b035b000c26884cb236614ec4408a9f14e210341d081b5035a51541828a2f157602d4112869d1581015644081b703b62a3c5588aa7086212cc8ff88490ee24b743af8ac307ae06d402a8a2d14b6190c8cc8ab907ca505c20c8abf28aa4c542c186f883b71d6c0dbcaa9158e2a4455986d7081a4d8c0da80551b65033e2be80030a76494c2a7873301d6134426580450a5e0e7c1d0836b06da515436986ef0d9a140427e8977088610340da81b70d420a84067866b25c6228492e875b1562533454e40cf91022b1c41d80ce836f000c39988810b9e4faca10868d0d3e19640d692e3114a2284948925d12be53343ad8ab0835b2b1c5488a9f145e20ec43c40cf95222acc5388a2f163a2b02022c0cf008a05362b4857c808b15f406783a7029a011406780eb0996134439e80690a7614bc1d481b6808b033c075814d074e2cec39e84d10996134c034804508da035e727888707622052034c7050cea47cc2e690e9075245d2022c0031676153c26884cb0a761cbc3aa80450da61d841638dad0dae163c30d863f192d0116001872f09961344269873d0eaa)))) (q (q (ReplayFast.packedGroup 6 0x1d6c64a83a7181a0b341af928b0ffa4b043ff929106ba1b5c02b86f72c66323c38291cd284e32042a78c8b089e1ac4ad2435f8eb6325430e8c470456182a02bc75b192a19c402b435d86ba18e43198641191a32444068b0c86bb015c5e7835d161a320430e8c4706ee1d6c64a860f0c3a311c11386410eb632541bb905518c2153c645843522621ac4311435d8eb63254338861d188e2f3c16583770e5e0d7c1f28b7706ba0e9c4de8de70ffe303424c85cf10464a44640930926da323c645870518c10d7e5e7835f0eb6325430e8c4706ee183e38487050c1e30321afcc81179e10b43ad8c950c3a311c165837720aa31842a78c8b06be4da440087710a361ac439d86238c3a311c3ad8c952d66182a30ec75b0746325230dd22b2475183e64783a9068a5b4c5bb4241984a090405f460b87522dda302c851117115ae371854c88af519c22b8705285e1cb42a486e7267a1b94a7d83b50afe1dac25a8dc888af18143058457155a15ac99744578c160ea42d686051532115c4f381910ad23a22305c6051532181455186f5285e2af422b872b28622ab42599257156a1b643188581074e0ea453585ad059a1dca302d42f0c0a182c31145fd8b061cac25984350bfa50a2305c4570c16089c30285830e56196c31b860f075216b41d38a632d664e8c53387cd0f3e46442178a608c1f181430783a714c5183e30586370cb6115c11386050b061cac1d38a6517c221848c8842f28ce2982305c60523720e9c50e46058c0a181e1d485ac8c0b181422b9631285e46e451546058b06115c395942f044e0ea42d6866728ce181432185fb0c0e183c2178a9a8c0f4a5491c45fb83be17ea302c1df151a17eeadd924910dd17762ec8fd888af0e8c4c483a308ae0e9c52f4457874601e49cd8a1f285e29fc2ec94fb0a921b9c92b8371149629ec1a284568b5b51542d68a3d28a602662b39413013214ec2e2c8631c6516b62d685c51476155451a84b3283e28e451984350e062f122e2d4351462291c2fc8761148516b61d394528b530af444192d108b9167e9a388d087832cac5f183c119bd163e2aa8b8e8b0f182c2c2c75b19e5154e1be8e908a8308e46bc43738b0e0dca28ccf671eee061476944e989d613a48a0450f9ce60a7a280c76102fd13be06d83c482ff154c0bf44e78aaa157c65c41a598d2333465c8ce5034a2e6214ecfeb053a156c7f5445b8eb62e7222cc6410c7e2c3a144c0b50fa2208c9b6868705110c9637b93a4835b06b4654424181120a0a07ec0fd14e5085e31a86431455059e2a48166834f1d7c546416780aa0114071845b08b2085c2b790550e121b1435c84a50ce217e425591cd0e5e0ea491988f708e2510c098853b003e0094013882509be0fbc322828304820af46f383c50b9e0dc40b38d39034d059e36b84e702ce02d42778aa314ca0c9453b44ef816a157caef87211e6d059e54281671529139e51d8a371472571c51e421788b60154022856f075248cc8e68547042d120e83f8fcb09d6422a04dc09b1501116e69b84598746015219dce0909ce38ba071c53b01c50ce6b388062842f1dac39788f7074e11c410b812f0d72390a11fc4b92bad085e238812f025639f499b40e3808a15bc02a872f075248cc07184ad0bf219c41d183a7094a11740af821711ed038e2a380e2842f5434a218e9a81c715bc1d491cd0ed648cc1d383a302be038c383814da31649c421191f481c704bc47b40578ec2324202ac0e300aa015c29d8ab080af038c02a8045047e085c02b823f01c60154022856f093214ec64c8cbb0ac610bcb4a84ad0956053419c85630de2358c3a880b52d11085e29e84a52d29015e11f80e300aa01142b7853b0a8e0c5402b9695095a12ac1a882170459015e667856f185e048419d854700ad0cee09092d51cde0cec736816d269a402a221c6ff00c908fe07180550a7633ba085c2bd2e3d038e02a80e30a760d4a071c0e3008a042c02a823e836f1304255870f2882141c2018127036d08fe2b7852f0a7605343ad84a519361b5c31f823f18da0df43a08891238e4de443e8c31074a2e7211fccbd094a326c217863f093208fc5f396c11132207422d8091013e13ba0a6c4b9094a057c10b839f029a4cec5d0969c81c714ec07142998a821c8478740e3808a042c02a829901c50a762b18780853315bc25284ab095a0d443ad8298842f085c0af42999fd60a6414e822c81c7038c1a9c75b15650a760b0925302be110c1b684f685333fac8a9423f8716200c0a642178e66494c031844306da0cb2071c4a50ade1d6c7f580e2841348cc14e829882c71d6c439410b8eb6015429d887281c73344618812100ae4b540af8e6f067639b4277816d071a402a031c3670789015e241950d1f95015602a8057158e14bc3ba40578a8e015c02a80450ade1d6c288815f081a12b454f855902c60d4a02bc055008a15bc24c852f081a12b4255805709720e7c0a6875b0a222a445388a5d068a0b24031838d074216bc15e864b0d9e0f14b34821711ed018e31f8a5d145e03ac6d9876f1132351c55d881d020a1ba4964845880af12643ad8a91153e2aa48bd884910464db4b4340558a8e018c104851101c601142b7852f02be015425c823f095a12ac085870f24e2140c093885103d2100c1d280232466015c280410b8a22057c6c2855b0862) (ReplayFast.packedGroup 6 0xea41d383a3077638941bb873f0e7209841be826884c31c0c130426984d209de0af892c84d304fc5284259843a02941d482a1057a09a41bd873f0bf20b3412c822b22861ffc40087d10ee24ddc28a8b1884d308741db83b307520e9c1d183bb0bf2389412d96391cde11046ca8ec884b7417c390906e84b32b444c28ad3086a1c0c25986d717890876107821d014a0a641db83b307520e9c1dd82a104b60af42fc8e25040a153c12c8b5b16b22d5c56584b3086a089c1bd913084b31b5c12c8af118320dec05a80e084b308ac134837b15da09645774269a31e0cc42098c0a84b70e9c10e876103710966259824c841f159c107424da6ee10d442287cc843b0e9c052829907660ea41dd82a129f62d8460f822b26ee1f3492e919f034a30bc2b38204834b156421a96ae814b0a641db83b307520e9c1d183bb0116029460294fb0ec2301a052c0a50d1a301a052c2bd16a62ba411285f917fe19c41508bfd0cda02d42af93770f9e1f4c0d2924725320e045d980a5045226241fb888f2d6e12542e78c01093258ba0d2cb5317fa02d471280e19e5a1c8479e408b85320edc1d983a9074e0e8c1dd808b01c20af410e8989034a17e411441a5814a1c148e68e250bf2059c2b381a502be3594496873f068a2d1c5e096dd177d08a638286710e5e567c2e683d10bca100447d84f0843b0eec1d183a90766022c070820f0eaa0e9c2d591e5053217e463081a5076e0ecc10e8b6916ce2dac0908fd912a21c7c39f8ff4843b0a840ef82d90e3e1c841459309016a219c62a8c57106e1a12107c29907760812070c29907760384102c1670af5050e3b08b7081c30e8c07083a90286022a0d2d38f0e5e15a40b38e6f0262305c03c8304828726242b485670ec22dc462d8c6302860692070c3bb074e0ea41d983b70532473410790e92b3e488c10280e1084608a2102c02912160812107c3bb07520a64107821d07760a6412683f901c109361dd83a707520ecc14c80e10cea1cbc21594390452537c0e18235010209da114c675239a1cbc8ca856902ce484439e825b04b25672107d21501c3059c2bf40a5841e167a045c3a301161c144c487070dde1ae41db83b307520eec05282bd210e2c245b98c65044a077c33381210c3a1f3c960924706461c7c2d840a58746022c3828989074e47943aa83b707660ea41dd80a501c247542f682290ba617646374229942613bc4ce40e185422dcc63d862d0bb202bc14540a581161d4c38386b907660ea41d383a307761cbc9c78e6f025e24e49cf80e081170a641d983a9074e0e8c1dd82a1056e168404591cd131202948ea8b7318f6317405a9458814b0e8c04591cd0eb218441dd83a707520ecc14c82b70b420a849c5898916e63174239822881170adc0458757074e4e3c1d1872f08ae029459d8d531cdd02961d983bb182e3a1426780a50499022e15b83a70eae0eec1d183a907660a642d0938f0e5e022c070ca81182e3a14267826901c1022e63d8b730e5e0a8473791e12bc224e462e808b057602d432889890ba20a2a070c0e118f62dcc4858939161227d44f885fb12b116869c7868d0bf2059c7378c1715010aee737963909fe537a15bc3bb07460ea41d983b70cb226241d3869d29f6473471286890ace31ac15b8bc9068a3594b1c803929be1104acf85692a610ade33a85a105760adc63388d1061a1734acf81150f89168663d91cd05422c2431b82250ad231940908c5d016a34a42d0469d87760e8c1d483b3076e19644c491cd05321a3434e856718d61c842fc83a307520ecc34482bd161208941508c650d0a20d43e8937718b91a7671286891aca057cafc8c6518ba048405a8ee48d1b059cb0c4689a9f62dca32cc3b307520e8c1dd85ab0cb22dcc8ea8b6d0ba655fc2f68e25133a50c42b48b6b16d23f645b342d9876e0eec16c80db208d19660ef83a70b5647941db83bb054218b405780db05161c7c823462d83be0a8416c87210e3e0a2c84c81811fc50b6684b8f1f03023f7a14cc3b707660ea41d383a307760a84030805f0092011c025950905b22624489895703be0a643aa862d132647542f989870ba60a2c84f81811fcd18b6a8489890ec2263c2fc8c6112fa25fc6a5898285b30edc1d983a9074e0eec16c862d0cb225d4abf805b00be46e4162465986ee0dec49b88e902161d844b8462daa1218b41bb837b06fa16b431682a10d120af432c4689845623f495481df0cce18743e7871f2b6d196602d805f00c20b1487686590ec2251a32cd2770ec227dc4f585d3256d18b602d805f0d1218b432c892e8d13016c02f89fb0cb31b94843939f058918b611582cd03be199c30e87cd233e450a16cd509076e0ecc1d483a707760a8432c86891a1a542402380490c5a24946a885830ad2159c48d82d9123d1a2602f806123aa17cc344871f008e012476446898096012489d900d063643f232cc3a705420ea4487804907760ecc0238d510ace25748c789648c5b08aca84844d0cee1ffc3e893771365189639288748c4715c4071461d938a0f12307c0492635182e18281308bfb1bfc2fe444f8456475c8ef926a84f3178c870946904f10d7e1af8c9106ba1d7c64a435f80ae50bc649435d80ae324c1d18c472372495ca1796e3161a32346488973179d015e30e8c4700ae0df454340578eb63254305861d188e)) (q (ReplayFast.packedGroup 6 0x41c7dc81811de9014e1d483a7002e09f400c817b0ace05742b486712a12003439a805d00b6017c03081b10532345c053869300ae15bc5f48053180506c6a84817b0ce2017c0308573053238720bdc3a302f6011c00c80170092056c47b417b8bf2415438486c50ce25424397800d0e6a016c00c8017003a017c03083a907460a641da815b1c3a345c2ba852700ae16a4b2694fd0b3d041e0259028812719c4141400d801a1fec0068093073e25d41d0892f0746285c04f89bf298e0af42d7923b114a4a4408389fb2612173cb3341078032005c371866f10ca0f7c0ae9582812700341d1800d073e285c00683a1125e1bc43358905009a012c00d805f12ea024cb3286e31ada5a9c2e789ef03a2273c36386d90242572445288a311424b74960925d270656d44a583d707160c3c1a1831f0d6a167c297853b119a277a049c975120a24bc4fd9321137d0036006804b0032005c023805f00c250bc4c9892f0126241415e815b020e0ebc35e89fb02f6252ca1d89ef0be6174c69d905c82f7285c378827d06ea0b2ca5789be820f542433883a713f6379c4ba85cf256d024ea17867d001a24bc049827d00b6005c12191eb13260de41158019008e01240ad96cf0ffe1f444df80b526ee3bec71e8247076a3bcc7788309134a3b4a049c27d00b6005c12191eb13260de4456805d009a006400d80470092017c08b839d1296073c165815b110e346c820819120e205ec0d88e7b1df641ac2ba8571020e024c12380b51bae3a145d5400d87521a741d2800d12121b3c474400d84fa006400b815b00b61a748f583a50752017400d805f001a285ca7c811712a6073c1ac82eb012a1b52006c047056a012c339829f0c320e9491a800c8dd71d744e7400d92ea00344c9445988b2273a367c00d11d91a7611982b30ce64c8a22cc69d137d108e02680490ac2408c8b984eb22fd0d76026804908450c1637589c280af542422c805713f626fc4e786cf1a95015ea8486f91346015c477899906ba245c32083048df318fc29886ff0e021be448c89ad118621248bd46f98b0614c431f87290cca37dc37c962d12c11c063948047009226cc4e38969124a048433680b51a5237da37fc7010dfe23f411289248e03246411288f08dff14c437c822512a223ca37cc53112a2246a22cc9df13ae23d44d7899f08b2259448f872510d51b8e026804b0dc50d761ae812112b51bae4eb83f7135d1b8e2f196648dab519c4d546cf8d9e24ba369c73f1dcd1b3e4fd81df12e90596a8489f7009a006400b85690ace272c4ed816507ee3f6438e907a8d9b017c030875b13820a64a8486928a1f19cc287442388463ffa34ec3f713f509f634e88dd00ba016c00c8017008e012402f806108ae238437886cd0d9e0e5c1cc838f116e22c445f827d02b6506c1d288f7252a16b42a788a927551b3e34e94fb11b91b3634e88dd0d870ed4a7d46bd809a012c33794c08d730134023804912d91a7634e875b11c11a763b08019002e0e9c45d83a90b5a0e8c0ad9509119e077c46a804b009217e446281211f71140e9f8935309b6140c37480f081ff03fc68f815a8d1b158c344c75b1bfd19662b1855919dd18de6ff8cca8c5b0e5493b86eb13aa0d548cb461d94ce14c453040678abe019a2fec65f085e126c2494301845617f2130c4b3059a098439c83008c1f1eb40c746098ae2059a301c5051a0a12e4301923085eb1b942a692570e5a48a417a84710a921b94284870b0a921b94afa85ed0dce1524b5e85491c4653ec1d883b50bff381471042f5adc21b942a685490dca15a4afa92290e5a0bd492b847112c61c3c28442f5a45204142b4875f15061524b5e8a2f2dc6495c52e82f51575142625c850886d30da4240451991ee11c428c45e1a07641cc0b4816d1eee3a0c23893d911ed174639090368b871824a2b45b181f24d2a2d0c14b271e170c095459f8d7237022c7c66f1a2d13c64908ab30ab22a7a17ec2fd04a113be215890689d312e46f144cf82ce183c462445581e6021468e815c889b087c3e2442389d23fea111c2231dd910260cd819900ed0afe25682be87f324b41b3957087a3156c0c5420f8e02083a1b9c671017a345a022c0450afd0c161128782843b401422a9008841f199c0ef95a2817b0eec14c82b7014b083c14c83b307460eec0b3857f02be02945db84572d7a503c5f440a58746083c0af83bb074e0a640b3857f07523894114821d014a0edc1d982a1017a0c145cd8b87172216b45208b4e860b0b341158305228502f609f86c31aca205c05e43058ffe1ff43e892c126ee32cc5ee82d982420c92134c5ff06e508a6107822884b302d4aae4229814a0964114837b06fa09a41be82bb8ec22aba134c2bd144d08a612c821d014a0ea415082290ec209a466085f9173109a62fc8cb88453096410e80a507520e9c1d182a104d20af415d87ff0ffa1f4494892c105b208ac2269377196e32ac6c4822885b30b345c586f702424dd418f81d90e3e08a42048b8285774a3433b8ad484d309a43e6919f0ec2356a134c761173208ac9bb8cb884b3029410e829907520eec150825904d24dac4008771056e1d8437b86d705762e3c2c784b30bc2169215dc2cd089a463c15d95a5096632c215dc54f0aaa473466a426985320eec13482b78ad20812134c2990776059c052821d0766) (q (ReplayFast.packedGroup 6 0x142c5a383bf09d6159c23c44eb89d62d9a285c75f16e650bc5b844eb96d6153c1068b69086a15b4a2b8847258208345b483a705b22d4a1dfc3bf041a2da42af8b66877f2d1c1df8b7309d62dac2858b65088e1b140a1875b18c22dd2285c3bf16e611e45a383a716a60b241a2820d16d20efc5b981210dea0c7c3f4876d2d8216b2275c7250db608345b484b304522d9429891ff0eb6211c5ba83a7239a2d4c9c089888453050c23c86710452345a23cc75b16e90efe99785ad0e5a057c2a494fb05620efc116420d88f22dcc2758b750e0e15a410644eb89d611e4a178b7289d71d7c5b844798286119e3ad85f916e90bee12f82fa85630ac468381050a310cae19588ca88b3379c215955a869f0d3c0e388ca887f1dac2bf443b82ce15fa211c0b50cce15841fb888f092a125c2e784990c1a4dec350433b802219bc19d806d06c5004633784ab0021102605a856d2aa23bb21f0c5df03dd0f7eb0f8ab687ab2a3c22b8a90801b21b40ac9147001903fe1dc8166801b003407f43cb801a1822102c00d040901160068044879300342044393801a188a15bc00d056d0de60068540842b003410a41b7801a06da02ac00d00a90d8e006860482cf00340b340e3801a038a1aec00d1ae50d660068ef686a30034289433b801a382a189c00d0bd50c1600683e085eb00341a842ad801a0ab216bc00d05ad0bae00683d48533003423c4293801a0d8a13ec00d052501f6006807c844700343c2400f801a003a0d8c00d0d4505ee006874e826700340994165801a166a084c00d10b901de006885a80c3003421f405f801a214a02ec00d10a1016e006883880a7003440b404d801a200a025c00d24fd012600687de808f00343eb402b801a1f2a00ec00d0f8d006e006850a80330034015401780ee00360b2801b001a4c2c290851d003a018474c400d809a0594006804b04fa017402d8019002e011c02486b907264ed408b91eb00a501360b2804b0032005c0ad805f009a15fa02fc54902c9015e29a892c80a7272472789a509d63eda006c0530212015c023804b009200342a4892c801b006c006805b0032005c030815b261614742b2836702f6273c02f8bb7095d05ee00d930b001a15944e580530eba274202bc05702cb014c084410798060d9c58d40578a5e015c02f805300360bd400689d10ebe272a02fc04b0036003413e805b0032005c0ad930b0aca26b44e5805f014e266c24d83671851017e00c80172dce056a02bc00d00b6018402b404d8036014c006805b009a012403084af0a9a1afc18591af0ad9014e025800d00b60184029805f0a92014a02fc57f00af519c2574053aa12006c2b385690096005c13e801902ba1ae418280470092014c2b7892d0a6a1162029c0170032057402380492a12003414c83a9074e33c449589f712e2077c02b404b803615c4006801d00c2012c02985670aca12ec4e889cb1d321baa029c01b0032005c0ae80530ada0bd408440538096006c2b489ad13860e8c00d8569032225fc4f383a91235012e00d857300b601740068019002e017c03084e5009605742b68053136a041c05e8bf0820f006c0068165136d014e272801b2892012e00d801d00c215c42b384bb1d32042200dc00d00b6011c0248061009612bc00d88f7020e15e200dc17b00a6016c1dd801d0036005c00c800d00c2012c25781b12be2088c0ad90850d0e416a111c191003a006c00b8019001a57c41cf83a1074625743268ddf138106c60268019002e011c0248467044613ac0908f47016a41fc0ad839f0742243a0bdc05300c2003402d804b095e013402485050032005c023899b135a272c24d8f4d016a246c1e5908480a70134024850500a60e8c02680490a0a05ec00b801902b6504a025c04d00921414942804b02f705ec2aa855f135d05ee4d685591385012e0248047002e0064942815d11ee0134282804b21163f2c83f904d1e0e13ac4d680b512360ee41d28c4120cd042600689d3141e00343ad89d3140d041e29d930a80a704244e0855f13a10036006875b020e06c42b98047001a1b3418985710772014c0bd8933016a08ee7a787211e6906c600b827d00b606c425280a7020e15d402680490a0a0ed4029800d04760cec1be83850e7e108c4cb809f121108ee029823b001906c602680490a0a041c1dc8053001a1b340d8823b8eb627420d8c04d008e157c1ae872108cd05ee08385730ae2016c13e805d00a6003400c801700be018429b85351356278cb50886d1d3e056c0da94b4820f00343ad810700a6017402d804d0096006400b804700be01840bd8649094a27040ad930b286e14f421d89d12ba208eca5a893307be02d433789ff07ee3c841cf972682f7041c00c801702b60e7c02d805304fa041c9858019002e056c00689ab0a6e029c023804902f60d9c48483851aa21474ab8410780a609f402d8017008e012408381b105d6029c4d5817b07922422175c05b00a606c4083801705d647ac1ac837904ca5a621bcc27d0a8e2fa21acc97900ba011c024805f06b2254c1a28d6485d7017402f8053020e1a741d79583071a0af493341b18eb600320bdc0530d3a027c1d74107873e041c023804900ae014c00683a507660ec449a8d650eb61c84499827f1e05041e029800d020e1d6c4cb410784fa011c024837d1d81015e02580470092) (ReplayFast.packedGroup 6 0x9c413a81c70142028c00d813280cf0e5c0338a5a872f1b94a1794fb0a92153452c83971499019e8f8806714b2115c3b08a5a80cf19c40338a5307fe29341fd853d0c550ffe22b8a5b0c7e1c941d38a4900ce294c630870507520e8c52b85ad1496160c0ef822b235a293a033ca4f00ce29442aa8671086a0ea41d185ad049a292a033ca4f0bf24a0c52c85ad00ce2934a1b8a5308ae0e8c52d8a4b0c66144a126c5130c5e08ac25984792c2a09321e1c19903360eec18986a087831734a9885c6871f359c2b6434990261f8c9c1871f089502b6b5e80ad11150c9e37286e70e5a12d419384270b3d02b61c780ac84af39ac0c08e4b27d23a02056c44507e60f0422286e702be064439686e50e8657d430880ad0afe2224a59834904ae007c3b58116869306441a4892c87831cb422286e50e86184405683c107fe222c1c783f3080218bc1b885330dce4cf422880b1165e2c0457086e10bbe0e9c39582cb15e24dac37b87ff0ffa0f0c96e84b124b61642228c38f02be02541da8e70878311141ff888b071e0fcc59e85330dce4cf41e08c688803222c1c78b3d07fe1b9c99e85332d2214cc200875f19bd1006299875f15ca31a21f9c6e7267a0fcc2a143ff88020ffa20bd0590d0e420a200c3b511150ffe47590390dce4cf4222815f07e7565c1f986e518390fce1f786e500e62ce471943278dce045c01384bf1d3102b625080ad01be15fa12ec6ed064e364a066c0cd018e0972066cf25019a39120cfd0f5223209fc79d4137826e067a1f5c3cb099d0f4e1cd8db286f7058424041258dd20492082c07502090bbe36d82ee862b1ccc71a42e78ce2379a14dc0cd0f2d0a0e3248476840733ac63d89e7198d067e52f8a6f06f6287209bc13706fa59ba09bcae9070a301a095c4b907fe25da092c31307d646d2091c3d308c5041637483eb2a4e502207dcdad0ebe2f2a06ec1730819032e280831481831d7451640bb960e2b8a02fc54707da49cc327946100bd0276095812f098a03ec23040898ad2166a043d3d91d0200bc6c8809108e23f2402080870112412c04e9059019a07ec1dc83b520ca41c409c831b04920b9c82180bb2902102c1e482190e3e424204ec3bb010d02261dd8e81211200bc6c884711f9203640a780892106010409d80c1120e3784212907920fa11441e3809c8183420c82c9091018202ee13d93ac811313bc844871d2121021e0488d9108e23f24740903917d2041417283090606410c832808705361e6418c92332106080c0658137008200bc3fb841b2111021e0488be9020a0c0c832830920860b946c8847121123f24825831b04063a0481c80cb026e0104017812321060374919827b024a1ef43b4840b017648cc0118089010e0a0a091c19f0406106c091858d04f6389482c41059d0240e40658be9012200bc0828023003e02240439311022e4194039908907e618246c884711f9204dc0208ead0506420c71f803509ca100483e42838082364401a907d2a56100c27296730b6e1df4141841708d241e2304c09105363ab21f9c1fd0406081c825904307e64162082c2570afd02467ba8e81020a02440b99071076a300a173c1fd033e0b9c27187bb0695181606f950a8bd749f4a4645998b325b122d7c35511b60c3a2cdc70724e1140e25c85028adf4f9c0148e568a8311c428342dd8746015a161c65d0cbe332a156c2ad0466195c4f082710146071c00b424f8e1a0b7412840678cfa114c033840c8367158c2af8aa8829b05846c840678c0e1d84033854f08a606cc05a85fd103e49748cf856715620694161406788a606cc217824f239a05340334043928a04842af83f70085019e3b08abf00ce2a9a0a6c3a90b5a47341d38707056e0ee40cc93ad016a05344058f4a88a753ec2a483978366115c1c78399072e4cf44aa842f0cbe18d43af872b145e297455d82270b0256846f841b383661d8422b8a9c805748840159412849f1d8424d8a9d0ebe115c54f41b38ebe2a7a052c541154a15bc55381b3155229dc05281b31552150455286710ade2a9c3978a7706e2093c1bd8a25057e1164500817b0b52071c1e440a58c0e0e9c5328671059a08ac33b87ff0ffa208c94892c12c662a8c38291cd18c22a4c052854f15424db468b85130ef6114c1af45418366166c2d685411525166e1d48aa88adf06cc22b8aa883671d7c552942f036515062a08aa708ae1d7c554454194ee1d7455486330a2602645504513886a1564b5986b10d4a1aac35990cc8a1712e430194b30a0513ae2ba816685670acc119960c890712946f68d1688f31554a2b412383c21f0c09142298452182a210c59f068108a69c793f0841b38e48b2414381e255d494f408b8aaa120a032d50d026204bc36584dd09b6009c039935480af0efc02b81432dc62dca02bc22916ca0efc1068b6929f22dcc36b80570c962b340458b6b0aaa01949b1408b80ae0efca7c8b730eb62dd429d939480cb0e142d64057877e53e45b9875b16ea19c41d3872f0dda08345b3824100ca262419d91cd0e0a06642b3860b02ce2dac21080570b5901961068b69077e53e45b9875b16ea0e9c5a9812104522d9437a842f0abe0fdc332808b09320194248871d104220cc27a408b877e53e45b9875b16ea19c41d38b5301161a7a114c3bf283208a45b943bf968e0efc275856716ea))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc2bc4185830a1c8438e8eb2830b3abc38f8eca8307235c6444165976202d4665415da28a05d47cd4159a0c61c748344105820a44720a2c20d1f5205d475d41118c2235fa082cea302ea3e4207ed6fd21b20bb489b40f1a1f203b40b48f17213609fc85240ed9f2a3e3c13f8edc80b7013406f82370e66016cac1836f0d821b1c26580ed014e008c0788075020a072407e410580ea08dc1b7953f0ca203f61f792fe81e3013406f80ed014e008c11b805b06de1b1c1cf82e126960d44ac187330d82132c08483b907465014078953f0ca24bfca10829d22a503c606f80a70046074c0788105079103c6a7e92fe81db08dc02d836f0d8e560c39986c109961b44a26804c80b7013406f82372a0a03b40e3955f037a08641dc9623073e16c41d196e12cce454c078850d00b6111a078c07f02ba032c0808e7481db013406f82372a0a0ee4b118605023a03b401281011cee074a076c04d01be01fc296815c81bb01b43ea40c7879e136a026c3a3046e58244f08315164e50fc076804d0d8e1bbc1b780dd07424b1402c8587078a06449109253018e15d4042879d016a03c424d8ced0e4215647a840f18e423d2a06ec0ed046e0134363836f0dde0e8cb048315164e0e841e2819128be48842c380850f3a56340b18cee818f386c2cf409397ce0d1461840858c6e1d6c6fd404d810a03740768237287e09bc049940506de01340e986c100e21622049d55f0789021606380dd01da0e8c11b9609062a2c9c591943f04de1ccc121958305a6071c0e0834700b60e7c1d080f118ce17b437681e502ba02141e283db0972133420680cb117a0f248b4840b01264612063c2372c122c8ca1f826f018e31d4078c39f07424d1a063d43f046e582407e80c7068e0374593958304de070402d80ed074608dcb0489e1062a50fc078405ba37a016c28f84c681e303c423980590e3e14dc25c84cd0196453a07ec23701ba03b41728733078a557c1b786c1099503761cf826f287e2c8c11b960901da17c418b8c7501fa17b41d183150222037423980f1074239742d8945f0eb65be41c191391fea061c79640dd9d6644ec06e8f9e82230e8407685f1062a08dcb0483a3081a044449d8bf70eb62fd2088c71f01da17c4137943f164608dcb04831718ea03f42f683a3062a04443af96f28223161c0888ebd1f56348c0ba915d09d6459a088c2e91a2a26047cb8e6528be13ac0bc833481fb03b41e240f1a96e5262076c3b90409031e3a38bee818b3ce43908f52812705e47598ecb1d523a841888e4c80f7561c4ca8ed103061542037d57702c901ae3978092806f0b041dd806b006e15fc02e82bd0d2a1294a07868f00de0eec0048c03077a05840aa80f91a7a0da2037c2c1077601ac01b857f00ba1a3c25282bd281e1a5408883b317d20584154406b806e0eec2bd4061854e178201bc3bb02cd00ce07e8a90800306740c28033000203b2019c0011fe205140194001873e00dc0008ff103c63d8c77590090712019c1768fdd074203c201bc001008e109c5d0806280033fc4775804702b2055c03e8037084e00047ea832f1a86078201bc04702b2055c03e86c51fe23bac6b785f104ba11241d083b9268e3f547f2838904fe16b2000c047084e3f5477583a1006e000406286f2806f40247f88e6b04de05b403d93471fc900061d18047084e3f5414b80011a8625bcaa08193081900060238eeb1fe2109c7ea800112de1d2c03591c48003011c9ef806d00de05640ab807d07220b94063836d00c200dc1358001238907861978ffd04860b940f0807c83c7109c7ea419d808e05641d080be830b0edc1ff4145a01209141248fdd1cd611bc77583a1073e03c62d69347089503b60238ff1201200cc1248e6b0b723f541228fdd0712031642f80628067109c7ea8033028a4072019cff1008e109c7ea83e7018a0d0c0198fd51dd606141cf83a1074628742d68a2f04fe0a0437e83232586474a062c42700c6011a019d009071205b442f8e6b1fba44f40198201202e1a1ca52841b203901ae7f8836d00fe03cc77580c507ce090c0ce8da727be405c037806d00d62ce4172807d281a00041358fdd0066080434394a5044210540784001848603cc6b7957b0552217c7fe81e11fee3f9407687d9000217cc20041e186320cf49028fe50fea1f6c076419d84863fc41b6836b00fe03cc0628d6f0cae11ec27e827110be3ff40f0819d0dda0a8c03e81e31fca0cf47fb41e3840e090c6b780ed0fb21fcc1a5831905ee1c44000c5ab0b6a17040f190252022000410542f785ee0c120cec85f1ffa2ce40398071203a4bc40e98317033a3f940f185ab0e4617cc81241e190be3ff410382e5167201c497881d3062e06747f2827f01da1f643e0834503c111460798e970db9112e13f8fe4884f0ee41ffc3ff1ff910066e5901c87ff1c8480e40f1a01e03c480841ad8d1a18dc2af8cdc80b301640d643fba7c64b421f3c04113d90e5e2a480ac8183519c51680c10ec228aa060c0c106e628ba060c397018228aa1cbd42f0eb628b2060d46701810aee15d839709520f9c978886d2ba64f4c2ce806d09050e5ea3382bb10f6103215dc2bb072d0d66a3483c085770aec1ac8397a8ce2ac21acc37306a508e61cf8a70814359fc2d6401b8dda37cc32b86ed0546006c11c837902260d6200dc6570546) (ReplayFast.packedGroup 6 0x7fe12e8cca80d31c846c040398ebe02b43b0806900720e9ca159283041e07fc2ec8241256e0a02120c3a7041e15a49418b9b170e022415b85590482022e1dc822c807301a43af80ad0ec2022c2b38289052e0ea40ff80bd06321c1433a812f0ec209ac090835b054600e2097c12f026201c4013802503da0f0201cc6750e0a3f1c7f780392c721a0c1e094df27ce4082151c121059a1bdc39587210e320c7c10b87e92d162e6a14bc08b00d20a242b3875f015a176495b83a90ec209ac5cd85dd170d0a263af80ad0ec20ea42b383a716c20a0660f825d185d09ae5c88cb304ba333a0ffcce717520974662408b80d20d6c3af80ad0ec20e9c8e6820503364ebc0cc81ff187a309c2ec8099185e057c2aa808b045a113484941ff874e08149d7819107524734034835b0ebe02b43b0809906b6057c1358b9103fe2e6a135c2cd2c62450c6738cd710021554a0840698ebe02b43b08069074e0e8c603406987520b743af80ad0ec201a48e6942b0a9e159c1d18c6518d61e8462e40698fd60c643af80ad0ec219f42ec81df2c4e17ec43487f107462c240348bc9072a313413586a9058e0b3c3168c710bda215c87e80bd070e439440287b909c509ae9be92430232022463242638ab214cc9a4881b249909862aa87030e4a098439b821684bb09743ff884903490976115828884af02d4330849503e21a043e79247111d0936b418d00836306c4109850e848b127ca8b40f781ee14ec2b284c70982595c28290a10aed03de33e853b0aca50dc07b85b1115e4782120c5b10409083e2b294370e6214ec1078602847b10ac073801684630ea402b421b8b8a504a10bc2cd0966472c23c84b32c4908369c7820c841f11c4106c50300c907fe09085551f9504fea869373027d01e62bf933d00f2519ca1796e1064e0fcc0a895ab02be17fa0f2c5490aee15ec0a78326837b06f48f3834d05ea17a418b41bd8bca178c0f0831681a7034c86180c91e31069e37682fc81774d2c99c83c480f302c43298079270e019a03cc079016202b405d8399034e15ac0de41a783fe02c205dcbb7016101e605880bb0b5a02b437894f900ce5b9c0d387490a8a49841b8854f110a01e20d3c0b12dce53e403380bb0b5a02b4378874d034e57d4b0c807906e213c444241a78a9602c6a1780b1034e02b205dd6e3016202b403380bb03ca152c0d341e5816207940ff83a114e507feb7380790a99079605696bd267a019c0de80bb8162191c132969724ea173c1d084eb14e64cf4b5e8901151502c63729257015a1bc4b7080b1273602eca7c864700ce57d484384eb06e249d42d681e514f62aac1068a9683cb19ac378863b03fe2a545118a75086207920ffc63b0cd61c9c21781ff144e287c106c557110907fe2c082250efe07fc40982a110b102ee056845304c62a6c55b8a7f042e28ac21794fb06e2079433140b1adc202b4229872711ca14fc9cd80672bea085c05d8a2b04c62a6c55b8a7f044e10bc2c082cb0161082e1d285ac83cb089c16585810e4e02c61a4877e815b495c37296e1015a02c454196e300ce0794105939b145d082e4b98aba83cb50bc05680b1158902b61cb80ac816302b41cb8456815b5b840f2820b28ce02b492b8c4a815b5b8ca7d83990dca495c5e980b128361ff496085490e8618441d391fd015a0b641af420b83ca519c92b8ca083cb5b840f2820b28ce314a105d6e3074e519ca188c49177a2fec1a286f70b661ca436c858107520efc24e898928560d7c09084b30d6e0c92100c0b518b507960f29467285e5b8c36c8581286208045ea8bd10c62082c5da86e529f6152410683710b4a0d7a106c5691a5d082ea188bd1075a2d242898bcc840350c422b86d90b020dd48dc82010ad20d7c1d3820b04621694587420b95d625cc0dc4201874e47341d4820115d606e41f08b5484030d14165823116262c44a8c8ace83cb519c39a83d503ca53e45ec82cb06ea1b94b1e8b170c7a586a0f2d467194e5b8c5ec897323722c5a056c1e5187202b41008c3483cb079461180ad0bf230d20f2c0ad186a080461c867103ca30441058c2b0aaa10c460d83a907462d741268c00841702b461a8201187219c439784e50ace48848e683a91836185c2f78c3316ba090444f41e5815a30d433881e51a2d02b60568761186d02b660d80ad28ce3042056d6e114d21d7c61c9431185602b40af84eb079658ea100d42f0eb630da0f2c03714d1072e29a9604824b072c092801683c70b4c0158e7306de1a846ac83910c965564b2d8b23054619bc26b807f0be64ae421282ea838300ac21d41bf80ea01b4471810f802e09f46d14055844a083a015c2d300560854909402b83820b4c02a83550b5e0c3c2b981bf0055015602a814f00b901560e086ed210e0e8c3998215040a015402e83c5008e043c3478695055107861ab8355002d07060e083a30ada0b4c2558215040a0a7418783c90432454a0e8c2571d2507060f082d303820dbc1cf91e103a216bc2b985750c0507460f0805c8383078416986ed046e08f40f181c106ba07442ea41e385a6188430c81e12d4a079407383b903c6005a0f2c2d303c216bc02e41e38c42186418782190d3507861ab81150239072610f8da28383086c46441bd8e9a1d7c1ef8dc6836f1c748a8419d8a761cc42b280f7098e180c281846d271e)) (q (ReplayFast.packedGroup 6 0x1c847b981751cfd08a62b2821782be0e7c2d8421389b613a40119253241e300a0f2c6e903c907fe79f8187201107e60208139139903060608a2083eb525c5a041f1a7aa02020f7c5290a4a13241bd40e7ace2039c95741e5837655941ac40c789d61a7a03cc0790a921b0c2bf40798dca1534275925700f2031c26e407989d61d0c32a96e31cc607942b9807883d70f1c12240b18cb232ec2ad8cca80531a8421285bf04264f9c70e8029066502b654f875b01622a7202ac0ad158d002e9f9840709561a82003c54909d6002c0038044801713ac1e5857d077214ec27891290e424442003c00b011215c429d85490aea47341d183a9074e0ed40af80a50b5a414c0f589bd0d42001c09b85cf00aa1eca0f5c01501362abc56182610371002e2b88549077200541d183a7076a4ebc05d85a1230e36b400541ad874602620c0d2392536515a0a1c129041d04ce12e820e82570e340c040f786fa4eda077ceed07963baa065d2c5010d01f629a92f30a2900e696283671e2100d67df902f27b23ac200dc0b50da6000200ac75f00721d84056801b17f207ac18c801519de03dc66e81210cfa06b401a83250c1e1fba01ac75f007202b43b0816507421d7c01c8761015a006c5fc81eb0632005467780f719ba048463f83250fd2467c2dd8ac6803707ac3af80ad0ec200e418c801519de03dc66e81210e6219f4376803518fe14ec114872b010a0b0c0d6869100fa006caae818f0c02183411587ab1762208c30985fd0b2a12dc654401b872a1bb409080ad02ca0abca8f8c1d00365234a1089d880fb1d7c3b08c7f059a048437b8b432e42089c4dc955d0ffa4b04419831f0e4213cc27a86b1091608ba01ac1eb0ebe02b43b080390632005467780f719ba048433e838b0742103409f8587006a2d0c0428165035a4e8c30787d2806b0b4c936867d0722560c67c81570bbe01f436282d30a760594aa880011dde3b9c0b881791b4a56ac0df8ee31c7604ccb1140158cfa1d7c3b080ad007207ac01a8c7f002a144407780cb19ba0e2c16983a10256161a077c7610ebe02b401c8015006a31fc0a1839119f2177c36c867d0742161c1c582d30dda1ccc0f580ef0d0e06041e5808526da2084a2792311026210467f40ef815a0e842c38165051603bc67f4181840a0eec02d414383d61d7c05680390cfa1d8401a8c7f002a0e842c38b430bf633fc077875f015a00e433e8761006a31fc00a83a10b0e0e2c169851103d6032c66e812b827e04842048cca802b19f43af8761015a00e40f58bf9081a0d1401a8c7f002a0dc41cd812b07760ee402d857307424eb40b28f230d0e3cc2095c0ad040a10ec1d0854f0932161c0b2808526da207c413925d0f5e58140b8818c802b19f43af8761015a00e40f58bf9081a04ac1a282c9006a31fc0428015071a2d0c473826304d633e200ac75f015a00e433e876103d62fe4206812b06320054042843b0932059c1a2803518fe050c1928119030259c476184af252e33e42fb85df20ea2e845944181878a250c76440158ebe02b401c867d03d61d845fc8345006a31fc288831907760ee41da951120be442438d83a10b0e517c61d801482571444065812b19b9050e05681f50fd904ae16486db0e521bdc09084b3064a1fa492e85c310fd00d628881eb0ebe1d840568039142219f41ad812b17f20d140a182050876153c24c8085058610d41a282cd06b61bdc20694d302be16ec3ff87fd10461f8c960849309220bbc192831d016606040fc8035206d050e01c875f015a534c0af83b9076a417a095c75f015a00e43b0812b0ab2332a095c75f015a00e43b0812b19fe196c288835b03d6057c33e81f103de050c0ff84351995050e3af80ad00721d8467f85d90cfa103437684b92a3e0e5415785ed211a2fc4849872109d615cc834923109ba2cc40a88355256504ae3af80ad03d60c6401c86ed0cfa1d840f884b903de14443858085058610d432c81ff2a3e0e540a1938f022a49c409583cb055a14220a1d51f0dda263426f84dd0a8e050a0ffc35b16865c84113822f0d6244c20f8c2cd0e52144437b80cb19ba12cc10b83650e3220c434241ef8ebe02b40f5831900720d6c3b081ff1c1d07ae3af8039015a1d840f78c43074a1d7c0568761007231fc0f58cef0cfa07fc2c341ef8ebe00e40568761073e310a0f5c0390ec21d7c0568c43073e00e43b0875f015a310c1208cff03d619f429d83a502ca161c6f78bf9010a12ec3988c7f045607bc67c92f10dd2016412780770a9e49ac8d485fc83df08ac3af80390ec202b45fc82cb058619f4042853b03de176c66e81ad24d61bd489187ff0ffa237c3e8882309da07c20f7c72b00721d7c05687610cfa10b495d87ff04ad07ae3af80ad007219f41d285870ec237bc5fc86db09761cc438682db04a21ba467c86310bbe0e7c63f822b03de2d0c11a81eb0352164c42a91c724d5090601c87610ebe02b462182410f4509ae94b8ca884bb04a43bb42418ebe02b401c876118860e941204257881a0d6c5fc80fb05964a2a120c72b06b600e43af80ad0ec219f42c3822b048209745fc82cb010a095ca1b80590c6a10bcad887ff25d64a2a12ec75f015a00e433e8587048204a412bc75f015a1d8401c8cdd0bb219f404281ad111e0fdc433929904ad09063af80ad007219f42c3876119de) (q (ReplayFast.packedGroup 6 0x2cfa048c0791571006617080188113022480381351f49022609d8140804f4f04a868d92804b01e4044814b0ad2473411f8fe923fa17e41dd83a3076a0ee41d380bb0b4202749c78027004a007c37484db080617b42a380750e36548c579803d04d101be0d98287153d011607e8d3e805b35dc0b78d0a80530e2c0e040058122011401485690aca00140d88146800b01e404880af01920114014806f0ad20e4c2b28535000a24b4078815f269a0fe40e083830eb62d42002c079005214d404880c9006e01142b483930aca153c0c8857303320ed41dc83c30d42173c06580b50166072c424884d0ee24b743d7889b031600b40709511073e30ec3ad86d716c62e94b6f815d0c72551c2c8910f228a0fd420a800482bb1c8418d910081c3057c2a9846681970ee429a80cb02be0572065c3b9076a14d401b80e101960576844872120c9032e1b580ca81c3457c390913681970e141c1875b17be2c840df81e2812301e40648045005201bc1c985650122051c29a80cb1e0a057c9a68f3f070603841dc823a81c3032c07881c11695024603c80c9008a00a41c985650a9e041c04893ad076a0ee411d873f01c1024603c85650ad20324022802908b601bc1c98091019603c2048c0c9005215a42b2853708260242078c037125a057ca97934d00c60e7c0e08441174203c2083c0370a6a072c065884d1e0a1ebc0af934d031a3cfc0c8816900c607045d08edc819301e40228393005203242b4854f010a16140e580b5042503262b2856902c600a2022c045005215a42b28163002a01e406483930052041c02285690eb60ed41d0855318f903262b2878e808b15943c780790726041c2b28569005219cc022815d0ae613940cc83bb03360f0c350850f107e3784064415d9022021a083c079005201bc2b483930aca041c0b1853502c9041e03c806f0726159433983a102be07ac01485690aca011629a8106805301e40378569072615940ae804504ca00a41d28217074201e40af8e8d1ac614cc0c4892c842f01e401483930afd07ae043892c805301e40f5815d008a19cc13280370ad20e4c2b2854f0ae606640cd921b1252185410b8029028e31ac59686690de2472210bc3a1008900a603c80370d4213940af8029010e580c2998023003e3a3425c8153022e3a72014c079006e1a842878de100520e9406485331d1907ae03c815d008a09942b4856519de32a429981eb032215cc4948b4307424d0c63f41eb80f215a42b28cef02ba01141328ca90a6601bc1c981658afe06241d08276808b01e40ae803700de15a41c985650a9e05940a38cef173619a437892e3114a4a440f586a11ab2173c02286491a2e11dc3378fe919ce4c24617870f272d011603c815d006e153c2b28165028e15a46778b9b0de207ac35085cf0cd24b8c452882325ba02d40378393193210bc24b83f100f2011418583c319c21b6431d92650b2107ae03c8499094a248c2178c9882cb01e40ae803700de15a41c9854f03d6332c0b28bb104264d2465484a50c92104c68b96671ab211dc0c8866f0b9e3fa40c68cff272e1eac38792912612310a109c849109a208c3d7936d031a126465741eb80f2057401b806f0726153c0f58b870de24eac45288a1252249749a48c87094a192468b96671ab211dc33785cf1fd233149cb93090e1e307a0f5c6f100f210d4b36815d006e01bc2b483930a9e4b8c6b881eb114a228435392dd24ba4d245be84a50c924a5c68b96671ab211dc5d1866f0b9e0f5c7f495b5272e2b6438781b51c1d07ae03c81ea82bb01e42b485650a9e00540428ceb1a0210d4378815d0742161c0f5c79d1246064424c804482bb01e468086f118f609346b886bb272101be037847129664e3c0b08d8d069a01a2083c53702c600dc68b80918eb6326a037c0790ad20e4c2b28091028e01bc05781070afe052c1dd84db002a066c0ae81630d42378428781b1816a116a0aec079015e33ac05a86a11736012c21481b080df01e41c9856500de15cc0f5828527d22c12037c07900de0e4c2bf80790aca0e4c0ae83b9042e12f49ec8721195905760ae8175042639241428f0284274f644088e7e82bb3dcc4088eda80df01e427f83930aca01bc83e916d050a2ee41dc8721227d01be03c83930aca01bc083857f210645dc1428ec707721c840ae410780f215941c98573020e07ae1098c02820f01e42b983930aca057c142810683134fa4043406f8122051c24c8487090a01e41c9857f02960eec0c88091023215a42b2854f033607ac3ad86d702c61a841e18d590312173c67187ab0f4e18e496e876d264e164c3a096df07ae06a41b88b2f00de32fa0f5c079032233bc0c486f10f5e44120a3c0790ad2159465d875b197903268448f0520fa420c20b90790822032424381ea812301e404883930aca08a403c839301224f6427f822f1a8a159414284e50ae60ee41dd90891e0a3dd4841906520b2051c0648031040e38fa117c0790aca13ec08c85690726153c29a822f03220eec26e86ed03161ea43d387af2582467c4548241046a0a943448c090b1e3312120c07917f20c942dd8818846b10d41e887a70f5e4974454851b0d5a5a4a117c0790aca02441c98229808a084e26d846b0425024603c856507260244601810702bd05ae70c816b02de397a048c3b900f208a41c98cad0122) (ReplayFast.packedGroup 6 0x3f5204ac6a10b321a7a037c0a5002302541538095015e01540648051153e026c2d6866d00de2acc0088ac10602019c40696f71fb1004604a84e501920af4037891d015e2acc32580550dae19bc00881ab1a2e0f24548817b05864d8a037c09b012a032415e864b00de019c1ca83af069a0d3c6c9810b08a2066402e8d59091901be04d85ad00a202bc04a80c9153e02d4272806f0cda08ac33e80550486092c3ff88010fa21eb4146937703f602d4227818f01a2046c956409b815e025406482bd153e192c02a84e50ce609942de89291522173c24c842f00de110c560961306760e9455d819914e205ec09080ef00ce0c9439887ed25ba026a077c095015e01540288261156502be04a82a70ac2014406482bd025e1bec04a80ef00ce06941b888850b5a099405686fb0ac2019c44285ad1252126433986690d5e229445188a110464b048cf83610c1a124c057967b03b24dd43ad823e834b0324325812f012a0ebc9708929037a13e40cc92ae81df03240978095072a03bc1d7412f8eb6025415380c90df6085c35788a5252204bc033839528760d34048810b2d6e06641118228825f025415380c9057a085c02886fb0aba1abc452929110461f44325824305ca0e942d68423110a08a413b826b03d2004424182530425009e013834081df19cc27c819902f5032604a80c901de014451782ed00aa21dc272806f054e28bc11387ff025e0adc54f412f80aa28bc32082270e562acc15d8a91153e10bcad88ac11bde1c34033827913f103be04a80c900aa28bc3208051044e0bb42728a71059a1c0c15386d700de04849468261164a45bc3ff87fd15660aec29781d90f924a4496088330d220c9418f8a9f00ce1c7c39086ed111e13d456083f1236219bc2e494211839032604a82a70192126425280ad0eb6157433486fb012a01443958241016e084c11386af0c8610bc45288232b1256c4248858104520fc4048866f0e1a5942064c095054e1bec028872b019202b4334875b0482084c1138643085e1abc45295892b6216041149417012103263ad82650b5a085ca8088a124ba467c0d282ba812b0054028809503c60e9c11f83a90b5a03241228555030210d410b40c98b5a08fc3388217008608a43829426812b181c0648099017a19c468b83a700a202545338a610c7e144c5314095812a057c05e86711a2e0e9c028812104561394ad4955d0ffa200405792c10f5a4dd40c5827f0322001c032893481930e9c028827b09ca06e406481b90ace473417b40c984c22aba04dc0c92a9216f2028c22f002a1d6c04d8a830ce20e9c2fc829314be0ea40528a730dee04842d68a750086157c05a89890e0a04bca138a790a62014407783f10f321732149c37314fd07f614984d88183289c1208531018107e60fe81f8837b192c15e82330ce616f44b594db057e06f4aff42798dd209e2083c5e3020d0c2e29a8c0e86030ddc36f82cb06010bde54d8abd154a010c2d642b78966566a101c20303190ace01282b6840706e40ae8165008604d20efc25128de48b42d340c98ce6192c119892901020aca02bc05718a61d6c06441078cde191437491b50b464d1cac7965e80af032417b835f04060e9c5fd81df18921554622830b131247341d483cb00ae02d40838a728617010c11841df874e2fec17b835f0ace47341d4898900ae3114021c1df0cce010a17bc2f70bf2313a17bc7610191080e00a8c4e82fb083430140ff8eb603c204ac5550abe2a52045c3a92759016629d820302c6151c02c82a7002a14bc07f81470ab64d2442687a5252a022c1b890f102820e3404e809502fa06440b3408b802a03fc10181470de214ec0b1855b054e151c02c93490ee2229c9d5815d07960e8404540ff84060a9c2a38059002a0f2c297875b0dae18fc17b8167061606e407f83110256596463e4311a7622d041c280951d561c8475b430b8c7e005436b875b074a0e7c14496b518f9058e00a816302750c161cf814081170a9c0af8d970116178217bc3b502cd080e1d183cb0a8e14ec00a8203079614ec0af81670772009411689670abe1564666420385ee0a240af820302cd0bf66cb85e08407021400a81910772080c116855902c50bde1d482a7010a01642178015074a1a6403c875b0ab2162a179c54f0932001417980b50ea210d412242f3800a01520b8c1711d7d079e21281e685df11c4496424d883e41ca03cc079049902c603c80b0813701e404d405980f20162176c07925c90b7603c9720826f01e409b40fb80f203ea101c0790405021603c8084816f01e405b42db80f20e4a134c07904d1038e03c80e2859f01e4b4142c780f20f4a161c07929a50ab603c8d62854f01e420642a580f235ea151c0791d1d0a5e03c8dae851701e456f428980f2161a143c0791a690a0603c91ec84ef01e4179426b80f22952131c07926b5095e03c8b4e849f01e45ee424580f22ac2120c079145908fe03c8a6e847701e4553422f80f22a02114c079157d085e03c8a9c842701e454741e380f22b0a0e0c07918d506ce03c8cce836301e45fa418d80f233620c4c079187d05a603c8cf482cb01e4663415d80f22eb20a5c0791995051e03c8d00828301e463d413b80f233aa09ac07919f503f603c839c81e301e45f240e180f23052065c07917ad032603c8c50816701e456c409d80f2)))) (q (q (ReplayFast.packedGroup 6 0x1e4151400d806e0e8c008805f004e1d6c66d812100820d6c1e6853b0dee0c64436800f001a39bc67b801b16820e14042838b17ee0b2449d803b0eca1f943f085cf0e3a174c1eb87e7105613d467e96a306420fc43088196810b02141d082892aa25b6a00dc08507420e341449551003501e629b8001071a57f40fa8e6a808300dc1d182a6806f004437b805f004e0264020807902421d6c0428c7d059a01bc1be93790ffa200496088330f5a0c9418f818b031e2fdc1a18721032200dc27a84f3072a123c24586b11682190457e407980be00440138c6319b632c491d88a1233e4de4037405f80f20e8c02f816280f30acc02f801106321a6202fc0110632083a008c01100f2017a04dc70f0a8101e612e81b88023004402fcc2d074e058a008c1b9004e1d6c00883a7074a2eba008c39f074e0174664866d016a336c5068a090976010401386d70e621c9463e822b00221ffc3fe88010fa24a443d693bd051a07ec56280f706fa212c0ca818f0546047c9788cf70ff21604b5b887119fa10cc21b894d17ee0b2c1a4950f055606bc3b3401198fa009c43e801080bb1d6c013405380120f1201bc0370789007628b9493086a32c2007c00f07da151c26d400f8376003c0e183ed0dd2151c0fe400fa4c6007494b83ed0dd2151c02980730856017c007859f0c4e0be42bf40538a8e06ec931821907da17d42cf85470376498c10c81cf00420fb40f28beb05e2129c8f5401d8a8e0fb426d81bb038a1ba40898115003a017a027c1bf0479009e013807900ba014c0f18005014a0ee4027822c80f3009c0b28079028e062491d88a124ba0174029813b03c60014b0280a50a5e06443018119046901e6159802680bb014c09d855902c9014e0138053041e0e9c0a3856302c9014e013820f060a0e940ae8027025206c4029814705961bc4b754053804e0e9c107402780a606240c6805d02ba009c0ec8079028e1bec2b08165016a2234182407980a60a02013c053031201e40c68561031a1bec02e815d03c6009c0d88e01017a0502013c1e3004e01740ae866b031a1bec0298189073e4eac0a088a523924a4404e943b02d25adc0b2402780a6062409a870d031a1bec02e815d275622848cf80bd02820304168834d0136009a060c0bd028201740ae818d0df606c470081e2817b014c1cf81888137078c1ca91ab013901e61d3814680bb014c1d2818880a70c6402e8053028d017602e831907420b3a02ec18d02ba158438193ab114e1eb4090818f016a0592029c05d0e0a014a02ec165031a06e402e813b0ace509c8e68679040501762af843507520e8c0ae81810281014e1d48202809312ac21d400987760edc1d98009006e0b0421d805d09d604540bd403d9b2604741d74037807a00241d983bb087603a401b83a105a616bc1624037877610ec074807902ce00f400480bd07660edc01b8049242a014c08a81e880f300f400483b3074a5b6477f403d807a00241d983b70776059c21d80492872014c0e681a480931c6c39f83fd036e452201ec03d055e02f41dd82a1002a0a240c481470de20e7c0a0822b040a153c9d588a50fa24ddc042403d855e02f41dd82a1051200540a386f7040a10ec2a78499010a186c3068922806f005403c4009817a0edc1dd80c100120a9c160803702c210ec0b3805d0d2a1a3c2bd815501f20aa201bc16101e610ec0b386950d1e0aa42bd40098182036c00a83b3076e0eec01b80d100122ce401e893904c60a441d28ea51d9100f6060803700122ce402483bb00b203cc06880bd07660edc157843f040a001469e8059002a058432b847f05521cf41f6803d0cf656ac18b85cb0e3606140dc817902da026a024c3bb0876036c05e83b727a62ccc6d382af25e20a2404295ab016a240c062400981a203041d983b7077610ec0b3815501d2002458d804909464f7a068c0c107660eeca5980f902ce081458d80051e120e7c09840c1817a0eec0b894b303d206f415382c10876017406083af024e01ba060c171296607a40de85ad017a0a9c1dd843b094a02b40b3857b0d2e0af403383b3076e5014023946d0ada011406080d10e360e0417941bd87660eec0de41e9817a0ecc1dd82b5055e0a9c02c800882e3005405e83b3077605c415a82af052a0a9c1318ec082e30ecc1db83bb03d210ec0b3923303d635940b885d083d302f41d983b70776019c15382bd03d213941f5843b24663b046b2892d04d21cfc1cf8345047d07a605e83b3077601bc399804703d215b447b41e9817a0a9c1dd828f087506f60b38c1680f73c3c174807a808f011c1e58108834b0ecc1db811506190676169830e82f749bc90940d99ce619bc22f4087810e11c4126808b8772096a043c0870af613ac2be8087a7b2021c22a83b91cf21c8473f4087829e021c08b801f2c05021e1b8845501b2022c04383a105a6553c05c408788aa05e404393d9077234742ba83bb06e205ec591955b00b105ee16e822d0eb6156c14e8153055904e639083b91f7903b687c80ed05d23cd4877827f221d0106b729506805f01040178139053504be5d3832a823750dc0ce410b8dda14ec2bf8c1d07860eec34894210d4103be014838b00560f0a068c7170e261c548a640c9894a15fa057c3950c9600a4015809f2b06016c34f81b52c460f2cabb40a581c615ea04dd0b11daa) (ReplayFast.packedGroup 6 0x16e4b118015023901ce0ff803f030e3d7c0ba8e68807f3b5c0ba8e44805b34dc006401384f600640d892a10816241a005cbbb01f2130403b4003800600340af8033005a004c7628ba100a5000e00a800901fa01640098243001a565c6aa815f02c200cc00194b301f22dbc8cd837b06f2030c046805f00f20174139807d075e020428e85211606387c58285db10120cfc0df80e5007e002c03985970115020607e8059001a000c07c837b00be01e4004816102be3554acb801306f209cc1d784bb067e165c07e8059001a000c07c837b00ba565c0b080090032428402f807902be3554009837904e60ebc19f807709a204b40388af280fb250499d94790e1e130419486e904a1000e1d8802d001a058407e815f0a3a004c0408059006601f400184d51c3e1c8404e407d8a3a15fc03e80a91a4a1c7473040a98e421c7c1fe818502de4322045ce1f02060cdc054408180b208240cb92c4802710ec006807f1d2e0432006c013001a00b60528032801b00b40098033001a03f412f826d01c6020439881e28103004c016800d01fa097c136803301c6022c040861f025102a610391c301521c8438f916a811700b49ec800d01fa099c0198005011600cc16d800d01fa00b4133801319a652cc67840e38e5e1d5c040843a805b00cc00980d7002652cc0718033005a2fa41d88d6502271c84753402d8066004c0718be9296607ac016811281c7004c0718032822703f408f9233124e00540894129891a078a08fc013087500d60cb83ae801b00cc006801301c50036009800d00662fa460b94b30069039e14e822c819700540134013876a004a045c17f091a0712009c08b001b00cc1b88269002a00341dc801300b200240cc80e90ae60b6c002811f02aa187c02f92d1038a202429583af03421b446c74013806600341dc8015001209a41b882970332047c0aa82a5275a02d4009873128b6070409886bf0da21b1426081a108ea0d040a383ae8027032c2ac8f06801b0054019826906e20a5c00982c30ac60bf4019837104d2005400981e300b20f2c60b805302a204a4006848d0c3e06aa009c16300be0e9c0dc83a92466014c0dd80e7043e37e40098c17079623da0f1c0050ad907060f196628197032c5e180f081970e0c1ba81c080af1434b31404980ae0df41ba80ca806707740f281e906a6014403381e906ee1b7c0f28015059600cc2d69143252a2274024875b152205a454f819113cd07c609a8a908067019c0f486df00a20ddc9829295113a01240f28015026a0e9401941e983ca077402880670596091402a80b70ab61bc4b75820a83cb005409d806e83c7149c2328b2683bb005408d806e83b7090c1b383a1258a3ae488e824721ba51a487c85ac83b314dc9428c88839f305c60182fb04da07c2024c63f2d950036024800c8237046c006410b82160032064c0c9001903be077800c815f02bc00640d981b20032083c1070019025604a800c839b0a0c00641cb900e0032014c0290019039e073800c8017002c00640c7818e003204cc099001900ae015800c80d701ac0064125824a00320e2c38f0019070e1e1800c837f574c00641bd8bd6003201bc67d006d06ee22c800c83730b9c0064085810a00320dbc33b001906d62d4800c8363143c00641af842a00320d5c363001906960da800c8347068c0064197925200320cac47d0019063627b800c83173a7c00641899ce60032091c12300190606189800c82ff3564006417ba55e003204fc09f001905c64c5800c82db5934006416baab200320b4c4130019059eb3c800c82cb06ac0064163937a00320aec45d001904ce33e813282ab088c006414d9a2e00320a3cc610019050620e800c827717e4006413584ca0032098ccbf001904a615c800c824f49d4006411f89f2003208ec41900190466b09800c822b19f4ab5411387ca003207dd55b001903de196800c81d7415400640e9a436003206dc5e7001903462f2800c80fb1a2c00640798ce6003202fc67100190176337800c80b3192c00640418c920032013c4a500190076256800c803712ac00640198d420032007c2df0031003600783a3001e003401383a70372006c1308231001a003c1d381b9004e006c13084b30aaa04841008c5b086a5ab200dc04118c6003400783a703720ea45c7923910021dc4013801b1962007439d851280830acc007c027001a0104007853500b10106013804100be0df402c4041804e01641c2804100ba0014095405d804e0034288839f03720e8403e873f02fe01e40909493109a1ebc0c780b500b903162ab8d708183158c49140bd8c3a08fa04ec16b1c21026e3a6829c81330e2c01540858012599a02ec05d199101f602e8bae80f3017466d405f80ba31f202cc05d1589010602e8b40806f03ec153401181d60152007c05d158a01740068027002211140078cc903ba48bc0e5401180ba00dc66d80050022016425c814d0136140a008c05d194e00dc66d80050022341402c820c8023017401b8cdb000a0044006802700b21b5c2bb92310e8212640ed4037801a004401386d700f9006e00685550ab232c2008c05d004e18fc31c800f994e003c67b400d801a006c634801106321a6402f8ccd07522e641158cb909ce096200dc00d0746058a006c05f00220c6401384bb0a7600dc1d180410eb6336c090800d00ca)) (q (ReplayFast.packedGroup 6 0x13e00186ed0a76086a018c133023500be0a1806e804b0e9c1d18024805b0a1c18580e0804b04ec0d6805f0e5e057c001806f000e1bb41e587550c1600b42b983b900120ea40b1819b03320ed400c8123002e07cc12d8137004a1c8483281791cf100b600186ed0c16057c03781eb0afe0074013815d18062fa46ab87210606008200bc0db01a2005a012d04920c60c6c7e34007a826001c1028025076a1b1c001836f0c4218641cf83a30776066400a8189004e06dc063850b0e21009600386c7040a0ed41dc8199004a013c0ac8025040a0ee40cc83b5000e1b1c0278e04804b016c00386c7040a0ed41dc921308e20eec0cd8199005a0e8c012875300de00540a6816b010e00649d8810f081600c4030802f0e42415a030d5d51df100be390906f1f8e00bc73f4031a0b63f2c8339073005e3a0a016c01500b6001c3638205076a0ee49098471282a0eec0cd81990032405428280e6800f08141da83b90776066c0cc805b00c213ac00386ed002a03ac0c48019030205fc016847101ea1334283854709a60d1c244825105fe01bc0da83af05aa021c9d88079053e023ca7182ea805b484c1868bdb007a1b440a081d6800f018410283b507720eec0cc805b000613841d1802d000e422c7b9906320de0ba4163855b01fd001e10283b9076a001c390905e800f08141dc83bb000600b41d0839f0746018402d819909c213ac1da82c700d200c482d800720a23dac2ad8e0305d203c2034d0851ee241842ad82e915c203c41c280668063501406a841b0d0e062400c836f18763944170934b277e026c7bb8fcb209a419c33f803103f101862bb80cb040a0ee402d801501d608b414e850b02a605f202dc205077201a46c6404d873e000a022c39f00dd003e007854f0255003e004800e804335949ec8e20801f01f4007802100b601349ec8061002a0112010c3a300fa003c11b82db000a008400a805902e215b429180450ae6588c0d28476808b01f411b8171073e0234031967102d24f7a011cba12abe018a010c3a300fa007e02381e2801f0e8400f80bf0116007c004807d046e008c007801f001201f40108157008a018c02d80df0ae215cc69e8405002a0692022c39f011a59c41dc806d014d0086007801f00120e7c0468021008a0ee4036c0cb087501161d0839f00fa54440f6800f16660a1400485ad011a019c022805b00f63772022c07d2a2202340048237073e007c00780210cae09c40e983cb008a128c1f49577002a03ea022c3c900c5008605396230671003e00f8009074201f41cf808d046e0dbca02800f0042022c0368071014e59c4022407185c21b4436386c100fa023411b87330cae0a64051827127ca10e41f181df0b6e40542128115033204ac1e580c880db01f4011c06d014e225410c80150109008604693d901ba02e200fc00900fa023411b80230042007c04e836f01264f6402689e10faa50fc1e5807500e20fbc08b8306812701f411b809d06de1b4400f8009073e023421e809f008a0ee499c931111ee0f2c00a83d90345011603e823706de011c1d0839f011a1ccc02283cb0059011636386c1014a011417c82ee808b019c04993470089029636386c100ce02f41a2926f29660be46b2409f964e130a04ec07f0115024e03380ed0b59023600a8009015d022e00a809e810310bc060407d872a0e340014033872a014c0d7843a80570d9c015402d871a016c029401380060e8c009802d0012003401991390e424582016c02d0ac615842ad8b83041e2e02016cb890abe15645c9820f1739004e00183a300120034009802d0066014c02d807d016a15647968093237a548401f853b1e7d01f60c8814b17be2c8412d85b100fa32f40ec8787250a060a03ec51124e20a72019c3b5014900b600183a300120034399803306ce0ed41c6802d016a3c1a019cddd1e824d1c05a88f917bd004e00183a30012003400980a5076a00cc6ee934711f21d6c1274033800600cc0848037897614ec9428ca31bc615da019c75b016100b628c8d6b05621efc06980191e0e00b4853827f213a30ec0f9802101b202aa016c03103262b5c82d906704fe081c8268dd70ade41fa009c563016a3d041b38f06801b000c1b8805300b60b1c006828b0016158c05a9240801b019c2d680130ac602d400640138eb6085a006cf3705d23b7a005c00b07060dfc059400b95920e1412b4003802a00b401b8003033606641da83bb001a004ca2f80332abe565c6aa815f001600b4001819b076a0eec0068d5502be16e4b11850d029a009c04283fb0399002e03e80190ae6002c039407d837e0604a1084da809344640cf8a3f0f262b2201bc003076a0eec006801328be557c0af803304d20a9401b853d09d6588c0248b2301f60a5c05a849b1db205cc723403784d200340af807d272a00dc02c407d800600340af83b504d20eec03e8b27164609d40f7862b006e03a203ec01300660a940018191001a057cb1188b302020a5c50282c300ef1bc43ce40138066000c006955f077235540af8161005a20441dd83b50332066c1d285b1002609a4119814100ee588c459850d2a0a195c08085250ae65a7c9f1817680ef4dfc13796110221004e0cd819907762044729808900ee39540828207002615cc039c0730289004e0668de5020a004c3438fa322b605d475a407782be) (q (ReplayFast.packedGroup 6 0x140078002800b00141da8008800b10ec0028015004e503a002c00501ad00260028013110e001c0088017271a005400680090772484c18682d500520ebc03c85730129004e0088017271a005400993b12a420104041806b002a003409a83ae8027001c0028012802f001400180070016004e1e58c168023004400a80090c42186407480068023005400486210c52186400280c700220622002c00505b6001a002c015004a001400383bb002500160028017002a001c0128dbb03c5005e00a800f0066000a002c005000e005401281bf03c50016006938f001200140038015004a07ac009c57302fe04a2002c009000e001400a800d271e005c2b9817f091a004c7e3800d271e04e200bc009000e0014006938f002a005c009843b00360074089802104fa059c24640179f6e05bc7334013801a00b4090835f0a6614dc0d940119806073c250400d809a0e7c008800d26e63bfc1a682d10336004c1e58573000a04fc1d280171bde06841a086c5003200540c5810a80333a5c02b4017809a0e7c0af801100260d340068005027e15cc1e5819b07764dcc0a782d1002e07240258015038607140978420802f2fc400c4013800e00dc0af4011801a0d34029400d876a08141da839f00060d341e5807d0afe00bc00a8027281e3a9c3908e2080170ed41dc8011033a002c006955f000d00360cd8015076a0ee4008819d001600241d0839f0746003400c801f0b62517c0008013033200dc00b92530e22079c282401f8016001a006c00b000e0054000800f0b720e84a2f839f0b620ed41dc8011033a002c00483a30aea00dc00d8ca3001a004c0a286c513220a72008c00b001e0ed41dc800907420e7c1d18199033600dc00080072a5e16c4a2f85b9002a004401e81d503860034275807280230024011802b024a5b1400c400b802a000400780110b720e84a2f839f0b620ed41dc819100120e8c00f819d2abe15cc00282e30332066c1e58019002e4fcc0f989f309b6012c0fb800b020a0334024808900624a846f48211081e05d47d04031820a43e401f822104fe43ca005c001058e002c03b828a803f003c1da80090332066c1e5857303860064a1282192d8a012c3768c1d2a2100461da83a3003e0006008803b000200a402a86f1042e00dc018803903221e74b43403180220004018823b0052015437882170ac619a497188a3258200ec023839f071608fc16c8066806300c4008c001048a085c21a802900aa1bc4393801104820054b4988a51046010c2d6936d2cfe126404881c30875010e1d0803b800200a402a8011048201440ee8227048a1bc410b9693018a228435a9392805300540124011802a0094000800f03ba09140288015000602dc0198217074a06444f385ac80031d6c00a8025008a00540218ac100ba000455980090e4a053408c8a91157610c402c8a2f00b600a403382c70022226444b87e3007629c454f83ab014100a60048099005200640cc819b002d016e00a80431582016402280011566014416e805b09e2581c2d6405980ba002402c807d001e03ec0b681bb02ca000c0d783c902f5011600a8043158201740008ab3001214c40a68a9080871b5c0008ab3002a0024021852f0a622a440f88085004e05342d68a9f0b9e05fcabb927307ae2aec31c859110aa20bcad695390456017a021c04500b616b454f8667008a28bc0218abb0b061b5c0008ab30e4a10d4b3f877911322184364953900bf08e4028405b802a1b5c0008ab303e20e8416e84f10661010e0228a2f0b06000455980430006004444c8a9f086a1894b434043802a03bc0228a2f0c821b5c0008ab300a2089c02186c8808b0054004807d001e000c0e5800f00a2000c2d58001156600540048abb2dee016c0e380450032006c1e4803280b701f400a805912d6175c2d692b714e101160078051002a01640d482192a8e17cc42a842b024e016c63b85ac808722646a78a9e8003017c018806100de003c5178aa90a22002425d82bb008a57f45488a7100ca010c09080010c2e0dc41c581db2a250186037800f006e28bc554851109760aecafe8a910e7e011453880650242010c30b9513005e00e41da821c80870e8454f85ad0cda089400a8a7100862b040db810703322aec014825500cd017e1e5803680b7153c01b84f080730f2c2bf802f802a006c013801d004a017c027802f00b60a842b984990a9e018c04c83a106860bd45d0933b027a16b4033800f015a19b405a80610072025c3d88795109e01a4249936d085e052429c40699042209c41187e30f5e22940c780cf14e21b6c1ee958480c31cfc16382130de2020202fc04f005e003c89e805b05424fa42b9849907960054012801d004e006c056806301320e8417a85ad26760fe40e882c704921bc4060842f1441016e02d804f005e005400480990045016e02d9253002a0f2c012802709d215b202dc04f005e0db402d816127d215cc2b3852302ae005401380f7031a02b41cf83a10b5a02d479480bb0e3a34c2017c003005e057a02dd34d06ce1594037404f8796013c9a683670a42000c37684dd009e0d9cacb8003269a148c29081610796016c0d38309002a009c0c681bd0b3d016e1b684d4809f15cc1e5804f1636032c6d3404f802a15cc00e801b00a607845d04037802a0814003853b009e00dc2bb80992abd) (ReplayFast.packedGroup 2 0x2001c0058007000a057c01b8005001201f42dc800280130014004807f000700142918b3b000600542b981950215002600295970006056c07983b905ad001e0028205009e10ea002c009000a00540198007000a0024ac18015004a00342b980348013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36390 : (runProg 6 (evenMask 217) (s36390,get4 s36390 0) p36390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h60 h64 h78 h79 h95 h96 h103 h106 h108 h112
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36390 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z7246,(R u1 Z6 1)⟩,⟨(R u4 Z982 4),Z4713,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1813 u103 103),Z5425,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2725 53),Z6538,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R (R Z7383 u13 13) u108 108),(R u65 Z207 65)⟩,⟨Z1139,(R Z4824 u78 78),Z1139,Z1139⟩,⟨Z1976,(R Z5654 u103 103),Z1976,Z1976⟩,⟨(R u64 Z2876 64),(R Z6775 u13 13),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4182,(R Z7623 u108 108),(R u65 Z431 65)⟩,⟨Z1325,Z5107,Z1325,Z1325⟩,⟨Z2234,Z5871,Z2234,Z2234⟩,⟨(R u57 Z3014 57),(R Z6926 u13 13),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4390,(R Z7844 u108 108),(R u15 Z710 15)⟩,⟨Z1518,(R Z5259 u103 103),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6252 u13 13),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,Z7075,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R Z7285 u108 108),(R u65 Z29 65)⟩,⟨Z1018,(R Z4756 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1848 68),(R Z5463 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z6642,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,Z3882,Z7424,Z264⟩,⟨Z1182,(R Z4868 u78 78),Z1182,Z1182⟩,⟨(R Z2056 u48 48),Z5697,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2910 u128 128),Z6816,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4230,Z7650,(R u15 Z512 15)⟩,⟨Z1365,(R Z5147 u103 103),Z1365,Z1365⟩,⟨Z2334,(R Z6010 u108 108),Z2334,Z2334⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6964,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4490,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5299,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2607,Z6306,Z2607,Z2607⟩,⟨Z3424,Z7130,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3732,(R Z7310 u13 13),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R Z4779 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1917 117),Z5505,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z6718,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,(R (R Z4005 u78 78) u103 103),Z7475,Z334⟩,⟨(R u96 Z1226 96),(R Z4897 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2121 121),(R Z5741 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),Z6861,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4290,Z7715,(R u4 Z561 4)⟩,⟨Z1391,Z5189,Z1391,Z1391⟩,⟨(R u106 Z2379 106),Z6078,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3183,Z6998,Z3183,Z3183⟩⟩,⟨⟨Z895,(R Z4552 u103 103),Z895,Z895⟩,⟨(R u96 Z1646 96),Z5331,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2656,Z6386,Z2656,Z2656⟩,⟨Z3501,(R Z7180 u13 13),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R Z7347 u13 13),(R u68 Z163 68)⟩,⟨Z1113,(R Z4801 u78 78),Z1113,Z1113⟩,⟨Z1954,Z5554,Z1954,Z1954⟩,⟨(R u53 Z2810 53),Z6744,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4048 u78 78),Z7567,(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z5080,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2187 106),Z5826,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2955 57),(R Z6901 u13 13),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4336,(R Z7760 u108 108),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1471 u13 13) u31 31),Z5220,(R (R Z1471 u13 13) u31 31),(R (R Z1471 u13 13) u31 31)⟩,⟨(R u15 Z2420 15),Z6182,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7048 u108 108),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z938,Z4646,Z938,Z938⟩,⟨(R u106 Z1743 106),Z5386,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u60 Z2680 60),Z6462,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3563,Z7220,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,Z7253,(R u1 Z13 1)⟩,⟨(R u4 Z989 4),Z4717,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1817 u103 103),Z5430,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2731 53),Z6554,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R (R Z7388 u13 13) u108 108),(R u65 Z214 65)⟩,⟨(R Z1153 u31 31),(R Z4841 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1986,(R Z5662 u103 103),Z1986,Z1986⟩,⟨Z2882,Z6782,Z2882,Z2882⟩⟩,⟨⟨Z461,Z4188,Z7633,Z461⟩,⟨Z1331,Z5113,Z1331,Z1331⟩,⟨(R Z2239 u108 108),(R Z5966 u13 13),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3038 121),(R Z6930 u13 13),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 (R Z727 u13 13) 15),Z4402,(R u15 (R Z727 u13 13) 15),(R u15 (R Z727 u13 13) 15)⟩,⟨(R Z1526 u32 32),(R Z5267 u103 103),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6270 u13 13),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3378,Z7080,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R Z7294 u13 13),(R u65 Z33 65)⟩,⟨(R u53 Z1036 53),(R Z4763 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1860 68),Z5480,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z6662,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z277,Z3886,Z7432,Z277⟩,⟨(R Z1207 u32 32),(R Z4875 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2072,Z5707,Z2072,Z2072⟩,⟨(R u57 Z2918 57),Z6827,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z535,Z4238,(R Z7679 u108 108),Z535⟩,⟨Z1370,Z5166,Z1370,Z1370⟩,⟨Z2345,Z6033,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6977 u108 108),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z864,Z4510,Z864,Z864⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5305,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2611,Z6326,Z2611,Z2611⟩,⟨Z3463,Z7134,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3738,(R (R Z7327 u13 13) u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R Z4784 u78 78),Z1090,Z1090⟩,⟨Z1929,Z5524,Z1929,Z1929⟩,⟨(R u117 Z2782 117),(R Z6726 u108 108),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4027 u78 78),(R Z7481 u108 108),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),Z5057,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z5749 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),(R Z6874 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4306,(R Z7723 u108 108),(R u68 Z574 68)⟩,⟨(R u60 Z1404 60),Z5196,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6106 u13 13),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R Z3208 u128 128),Z7020,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z903,Z4606,Z903,Z903⟩,⟨(R u1 Z1668 1),Z5338,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2662,Z6406,Z2662,Z2662⟩,⟨Z3531,(R Z7184 u13 13),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3792,(R Z7351 u13 13),(R u68 Z167 68)⟩,⟨Z1118,(R Z4807 u78 78),Z1118,Z1118⟩,⟨Z1962,Z5562,Z1962,Z1962⟩,⟨(R u53 Z2820 53),Z6754,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4132,Z7581,(R u68 Z379 68)⟩,⟨Z1300,Z5088,Z1300,Z1300⟩,⟨Z2196,Z5831,Z2196,Z2196⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6912 u108 108),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z664,Z4352,Z7766,Z664⟩,⟨Z1481,Z5226,Z1481,Z1481⟩,⟨(R u112 Z2433 112),Z6206,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3323,(R Z7055 u13 13),Z3323,Z3323⟩⟩,⟨⟨Z952,Z4678,Z952,Z952⟩,⟨Z1750,Z5403,Z1750,Z1750⟩,⟨Z2704,Z6478,Z2704,Z2704⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7274,(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z4729,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),Z5448,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6606,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z3873,(R Z7393 u13 13),Z228⟩,⟨(R u95 Z1160 95),(R Z4848 u78 78),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z1998,Z5676,Z1998,Z1998⟩,⟨Z2897,(R Z6788 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u106 Z470 106),Z4198,Z7640,(R u106 Z470 106)⟩,⟨Z1337,Z5133,Z1337,Z1337⟩,⟨Z2295,Z5978,Z2295,Z2295⟩,⟨(R Z3050 u124 124),Z6936,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z758,Z4414,Z758,Z758⟩,⟨Z1531,Z5283,Z1531,Z1531⟩,⟨Z2581,(R Z6280 u13 13),Z2581,Z2581⟩,⟨Z3388,Z7108,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,(R Z7299 u13 13),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4768 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),Z5487,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),(R Z6682 u108 108),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z3980 u78 78),Z7440,(R u15 Z289 15)⟩,⟨Z1211,(R Z4881 u78 78),Z1211,Z1211⟩,⟨Z2083,(R Z5721 u103 103),Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z6835,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4250,Z7690,(R Z545 u79 79)⟩,⟨Z1375,Z5178,Z1375,Z1375⟩,⟨Z2356,Z6042,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6986,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z875,(R Z4530 u103 103),Z875,Z875⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5312,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2635,Z6342,Z2635,Z2635⟩,⟨Z3470,(R Z7163 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,(R Z7332 u13 13),(R u4 Z153 4)⟩,⟨Z1098,(R Z4790 u78 78),Z1098,Z1098⟩,⟨Z1937,Z5530,Z1937,Z1937⟩,⟨(R u117 Z2786 117),Z6733,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4034 u78 78),Z7499,(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),(R Z5062 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2179 106),Z5795,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2944 121),Z6884,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4311,Z7728,(R u68 Z586 68)⟩,⟨(R u96 Z1425 96),Z5207,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2412,Z6126,Z2412,Z2412⟩,⟨(R Z3237 u31 31),(R Z7028 u108 108),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z913,Z4620,Z913,Z913⟩,⟨(R u65 Z1698 65),Z5355,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z6426,Z2667,Z2667⟩,⟨Z3540,Z7192,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R Z7358 u13 13),(R u68 Z171 68)⟩,⟨Z1124,(R Z4812 u78 78),Z1124,Z1124⟩,⟨Z1968,Z5575,Z1968,Z1968⟩,⟨(R u117 Z2834 117),(R Z6764 u13 13),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4148 u103 103),Z7586,(R u65 Z415 65)⟩,⟨Z1311,Z5094,Z1311,Z1311⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6917 u13 13),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z668,Z4356,(R Z7825 u108 108),Z668⟩,⟨Z1500,Z5231,Z1500,Z1500⟩,⟨(R u112 Z2484 112),Z6222,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3337,(R Z7062 u13 13),Z3337,Z3337⟩⟩,⟨⟨Z967,Z4690,Z967,Z967⟩,⟨Z1765,Z5410,Z1765,Z1765⟩,⟨Z2715,Z6494,Z2715,Z2715⟩,⟨Z3579,Z7234,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,Z7280,(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z4751 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5456 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6622,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z250,Z3877,(R Z7418 u108 108),Z250⟩,⟨(R u95 Z1169 95),(R (R Z4854 u78 78) u103 103),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2030,Z5685,Z2030,Z2030⟩,⟨(R Z2906 u128 128),Z6795,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z493,(R Z4212 u103 103),Z7646,Z493⟩,⟨Z1341,(R Z5139 u103 103),Z1341,Z1341⟩,⟨(R Z2320 u13 13),Z5990,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6943,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),(R Z4472 u103 103),(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u96 Z1541 96),Z5288,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2599,(R Z6286 u13 13),Z2599,Z2599⟩,⟨Z3417,Z7118,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3725,(R Z7303 u13 13),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4773 u78 78) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),Z5498,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z6713,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3990 u78 78),Z7449,(R Z328 u79 79)⟩,⟨Z1221,(R Z4892 u78 78),Z1221,Z1221⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5728 u103 103),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2930 121),Z6844,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4258,Z7694,(R u4 Z554 4)⟩,⟨(R u95 Z1379 95),Z5183,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2372 u48 48),Z6062,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u64 Z3171 64),Z6990,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z888,(R Z4545 u103 103),Z888,Z888⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5325,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2646,Z6362,Z2646,Z2646⟩,⟨Z3491,(R Z7175 u13 13),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,(R Z7339 u13 13),(R u4 Z158 4)⟩,⟨Z1103,(R Z4795 u78 78),Z1103,Z1103⟩,⟨Z1945,(R Z5537 u103 103),Z1945,Z1945⟩,⟨Z2806,Z6738,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),(R Z4042 u78 78),Z7518,(R u68 Z365 68)⟩,⟨(R u121 Z1274 121),Z5071,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5812,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6895,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z645,Z4322,Z7751,Z645⟩,⟨(R Z1444 u124 124),Z5213,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u15 Z2416 15),Z6158,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3258 u128 128),(R Z7037 u13 13),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z917,Z4634,Z917,Z917⟩,⟨(R Z1734 u42 42),Z5362,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u60 Z2671 60),Z6442,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3547,Z7200,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z175,Z3829,(R Z7373 u13 13),Z175⟩,⟨Z1128,(R Z4818 u78 78),Z1128,Z1128⟩,⟨Z1972,Z5580,Z1972,Z1972⟩,⟨(R u117 Z2847 117),(R Z6768 u13 13),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4166,Z7593,(R u65 Z424 65)⟩,⟨Z1316,Z5101,Z1316,Z1316⟩,⟨Z2226,Z5862,Z2226,Z2226⟩,⟨(R u57 Z3010 57),(R Z6921 u13 13),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z672,Z4368,(R Z7834 u108 108),Z672⟩,⟨Z1508,Z5250,Z1508,Z1508⟩,⟨(R u112 (R Z2502 u108 108) 112),(R Z6238 u13 13),(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩,⟨Z3352,(R Z7066 u13 13),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z973 4),Z4702,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1787,Z5417,Z1787,Z1787⟩,⟨(R u53 Z2721 53),(R Z6514 u108 108),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3589,Z7242,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7250,(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z4714,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1814 u103 103),Z5426,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2726 53),Z6542,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3839,(R Z7384 u13 13),(R u65 Z208 65)⟩,⟨Z1141,(R Z4825 u78 78),Z1141,Z1141⟩,⟨Z1982,(R Z5655 u103 103),Z1982,Z1982⟩,⟨(R u64 Z2877 64),(R Z6776 u13 13),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z436,Z4183,(R Z7624 u108 108),Z436⟩,⟨Z1326,Z5109,Z1326,Z1326⟩,⟨(R Z2236 u108 108),Z5954,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3015 57),(R (R Z6927 u13 13) u108 108),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4392,(R Z7846 u108 108),(R u15 Z712 15)⟩,⟨Z1519,(R Z5260 u103 103),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6254 u13 13),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3372,(R Z7077 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7287,(R u65 Z30 65)⟩,⟨Z1023,(R (R Z4757 u78 78) u103 103),Z1023,Z1023⟩,⟨(R u68 Z1851 68),Z5475,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z6646,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z270,Z3883,Z7428,Z270⟩,⟨Z1185,(R Z4871 u78 78),Z1185,Z1185⟩,⟨(R u112 Z2067 112),Z5698,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2911 u128 128),Z6819,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z517,Z4234,Z7671,Z517⟩,⟨(R Z1366 u31 31),Z5159,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2336,Z6014,Z2336,Z2336⟩,⟨(R u60 Z3072 60),Z6971,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u65 Z845 65),Z4496,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5301,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2608,Z6310,Z2608,Z2608⟩,⟨Z3456,Z7131,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3733,(R Z7316 u13 13),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R Z4780 u78 78),Z1076,Z1076⟩,⟨(R Z1919 u103 103),Z5508,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2763 53),Z6719,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4008 u78 78) u103 103),Z7476,(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),(R Z4899 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),(R Z5742 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),(R Z6864 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4294,Z7716,(R u4 Z563 4)⟩,⟨Z1394,Z5192,Z1394,Z1394⟩,⟨(R u106 Z2380 106),(R Z6082 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3205 u128 128),(R Z7017 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z897,Z4592,Z897,Z897⟩,⟨(R u96 Z1649 96),Z5332,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2659,Z6390,Z2659,Z2659⟩,⟨Z3505,(R Z7181 u13 13),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R (R Z7348 u13 13) u108 108),(R u68 Z164 68)⟩,⟨Z1114,(R (R Z4802 u78 78) u103 103),Z1114,Z1114⟩,⟨Z1957,Z5555,Z1957,Z1957⟩,⟨(R u53 Z2817 53),Z6745,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4122,Z7568,(R u68 Z373 68)⟩,⟨Z1282,Z5084,Z1282,Z1282⟩,⟨(R (R u106 Z2188 106) u108 108),Z5827,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u121 Z2977 121),Z6902,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4338,(R Z7761 u108 108),(R Z650 u78 78)⟩,⟨(R Z1472 u13 13),Z5221,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u15 Z2421 15),Z6190,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z7049,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨Z940,Z4648,Z940,Z940⟩,⟨Z1744,Z5393,Z1744,Z1744⟩,⟨Z2693,Z6466,Z2693,Z2693⟩,⟨Z3566,(R Z7222 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,Z7254,(R u1 Z17 1)⟩,⟨(R u4 Z990 4),Z4718,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R Z5443 u103 103),Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6558,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3861,(R (R Z7389 u13 13) u108 108),(R u65 Z218 65)⟩,⟨(R Z1154 u31 31),(R Z4843 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1990,Z5672,Z1990,Z1990⟩,⟨Z2891,Z6783,Z2891,Z2891⟩⟩,⟨⟨(R Z462 u42 42),Z4190,Z7636,(R Z462 u42 42)⟩,⟨Z1334,Z5114,Z1334,Z1334⟩,⟨(R Z2240 u108 108),(R Z5968 u13 13),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3039 121),Z6933,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u31 31),Z4404,(R (R u15 (R Z728 u13 13) 15) u31 31),(R (R u15 (R Z728 u13 13) 15) u31 31)⟩,⟨(R u96 Z1527 96),Z5277,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6274 u13 13) u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3380,Z7089,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R Z7295 u13 13),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R Z4764 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),Z5482,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z6666,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3892,Z7434,(R Z279 u78 78)⟩,⟨(R Z1208 u32 32),(R Z4877 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 Z2073 112),(R Z5717 u103 103),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2920 57),Z6829,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4240,(R Z7680 u108 108),(R Z540 u79 79)⟩,⟨(R u95 Z1372 95),Z5168,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2346,Z6034,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6980,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z869,Z4512,Z869,Z869⟩,⟨(R u95 Z1590 95),Z5306,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2613,(R Z6330 u108 108),Z2613,Z2613⟩,⟨Z3464,Z7135,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3739,(R Z7328 u13 13),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1091,(R Z4785 u78 78),Z1091,Z1091⟩,⟨Z1931,Z5526,Z1931,Z1931⟩,⟨(R u117 Z2783 117),Z6727,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4028 u78 78),Z7484,(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z5058,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2167 106),(R Z5752 u103 103),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2940 121),(R Z6876 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4308,(R Z7724 u108 108),(R u68 Z577 68)⟩,⟨(R Z1415 u32 32),(R Z5197 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2388 112),Z6110,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3209,(R Z7022 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z905,Z4608,Z905,Z905⟩,⟨(R u65 Z1689 65),Z5339,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,Z6410,Z2663,Z2663⟩,⟨Z3534,(R Z7185 u13 13),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R Z7355 u13 13),(R u68 Z168 68)⟩,⟨Z1121,(R Z4808 u78 78),Z1121,Z1121⟩,⟨Z1963,Z5564,Z1963,Z1963⟩,⟨(R u53 Z2821 53),Z6760,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z384,Z4134,Z7582,Z384⟩,⟨Z1302,Z5090,Z1302,Z1302⟩,⟨Z2198,Z5833,Z2198,Z2198⟩,⟨(R u121 Z2981 121),Z6913,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z665,Z4353,(R Z7810 u108 108),Z665⟩,⟨(R u95 Z1485 95),Z5227,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2439,(R Z6214 u108 108),Z2439,Z2439⟩,⟨Z3325,(R Z7056 u13 13),Z3325,Z3325⟩⟩,⟨⟨Z958,Z4680,Z958,Z958⟩,⟨(R u106 Z1752 106),Z5404,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2705,Z6482,Z2705,Z2705⟩,⟨Z3575,Z7228,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7275,(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z4730,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z5450,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R Z6610 u108 108),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z242,Z3874,(R Z7395 u13 13),Z242⟩,⟨Z1161,(R (R Z4850 u78 78) u103 103),Z1161,Z1161⟩,⟨Z2001,Z5678,Z2001,Z2001⟩,⟨Z2898,Z6789,Z2898,Z2898⟩⟩,⟨⟨(R u106 Z476 106),Z4200,Z7641,(R u106 Z476 106)⟩,⟨Z1338,Z5134,Z1338,Z1338⟩,⟨Z2316,Z5982,Z2316,Z2316⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6940,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u15 Z759 15),Z4416,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1533,Z5284,Z1533,Z1533⟩,⟨Z2582,(R Z6281 u13 13),Z2582,Z2582⟩,⟨Z3412,Z7112,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,(R Z7300 u13 13),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4769 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1883 53),Z5494,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2755 53),Z6690,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z3984 u78 78),Z7441,(R u15 Z290 15)⟩,⟨Z1212,(R Z4882 u78 78),Z1212,Z1212⟩,⟨(R u57 Z2095 57),(R Z5723 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6837,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,Z4252,Z7691,Z546⟩,⟨Z1376,Z5179,Z1376,Z1376⟩,⟨Z2357,Z6046,Z2357,Z2357⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6987 u108 108),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z877,(R Z4536 u103 103),Z877,Z877⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5313,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2639,Z6350,Z2639,Z2639⟩,⟨Z3471,Z7167,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,(R Z7333 u13 13),(R u4 Z154 4)⟩,⟨Z1100,(R Z4791 u78 78),Z1100,Z1100⟩,⟨Z1938,Z5531,Z1938,Z1938⟩,⟨(R u117 Z2787 117),Z6734,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4035 u78 78),Z7502,(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),Z5064,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2180 106),Z5806,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2945 121),(R Z6885 u13 13),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4312,Z7730,(R u68 Z589 68)⟩,⟨(R u96 Z1426 96),Z5208,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2413,Z6130,Z2413,Z2413⟩,⟨(R u95 Z3255 95),(R Z7029 u108 108),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z914,Z4626,Z914,Z914⟩,⟨(R u65 Z1700 65),Z5357,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 Z2668 60),(R Z6430 u108 108),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3542,(R Z7197 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3808,(R Z7359 u13 13),(R u68 Z172 68)⟩,⟨Z1125,(R Z4814 u78 78),Z1125,Z1125⟩,⟨Z1969,Z5576,Z1969,Z1969⟩,⟨(R u117 Z2836 117),(R Z6765 u13 13),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4156,Z7590,(R u65 Z418 65)⟩,⟨Z1312,Z5096,Z1312,Z1312⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z6918 u13 13),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z669,Z4362,Z7827,Z669⟩,⟨Z1505,Z5233,Z1505,Z1505⟩,⟨(R u112 Z2489 112),Z6226,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3339,(R (R Z7063 u13 13) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z968,Z4692,Z968,Z968⟩,⟨Z1773,Z5411,Z1773,Z1773⟩,⟨(R Z2716 u124 124),Z6502,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3583,Z7236,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,Z7281,(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z4752 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5458 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z6630,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z251,Z3878,Z7419,Z251⟩,⟨(R u95 Z1172 95),(R (R Z4855 u78 78) u103 103),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2033,Z5686,Z2033,Z2033⟩,⟨(R Z2907 u128 128),Z6796,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z500 15),Z4220,(R Z7647 u108 108),(R u15 Z500 15)⟩,⟨Z1349,(R Z5142 u103 103),Z1349,Z1349⟩,⟨(R Z2321 u13 13),Z5998,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6944,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4480,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1544,Z5290,Z1544,Z1544⟩,⟨Z2600,Z6294,Z2600,Z2600⟩,⟨Z3418,Z7122,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3726,(R Z7304 u13 13),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4775 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),Z5499,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),Z6714,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z3992 u78 78),Z7450,(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1222 96),(R Z4893 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5730 u103 103),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2931 121),Z6845,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4266,Z7695,(R u4 Z555 4)⟩,⟨(R u95 Z1384 95),Z5185,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6069,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R u64 Z3172 64),Z6995,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z890,(R Z4546 u103 103),Z890,Z890⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5326,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2647,Z6370,Z2647,Z2647⟩,⟨Z3493,(R Z7176 u13 13),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,(R Z7340 u13 13),(R u68 Z160 68)⟩,⟨Z1105,(R Z4797 u78 78),Z1105,Z1105⟩,⟨Z1948,(R Z5538 u103 103),Z1948,Z1948⟩,⟨(R u53 Z2807 53),Z6740,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4043 u78 78),Z7525,(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),Z5072,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5813,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6896 u108 108),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4324,Z7755,(R (R Z646 u78 78) u79 79)⟩,⟨Z1447,Z5214,Z1447,Z1447⟩,⟨(R u15 Z2417 15),Z6162,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7038,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z924,Z4636,Z924,Z924⟩,⟨(R Z1736 u42 42),(R Z5369 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u60 Z2674 60),Z6450,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3548,Z7205,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3830,(R (R Z7378 u13 13) u108 108),(R u1 Z176 1)⟩,⟨Z1129,(R Z4820 u78 78),Z1129,Z1129⟩,⟨Z1973,Z5582,Z1973,Z1973⟩,⟨(R Z2857 u103 103),(R Z6769 u13 13),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z427 65),Z4167,Z7594,(R u65 Z427 65)⟩,⟨Z1317,Z5103,Z1317,Z1317⟩,⟨Z2228,Z5864,Z2228,Z2228⟩,⟨(R u57 Z3011 57),(R Z6922 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z675 u13 13),(R Z4378 u103 103),(R Z7835 u108 108),(R Z675 u13 13)⟩,⟨Z1509,Z5253,Z1509,Z1509⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),(R Z6242 u13 13),(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩,⟨Z3353,Z7070,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z976 4),Z4704,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z5419,Z1789,Z1789⟩,⟨(R u53 Z2722 53),Z6518,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3591,(R Z7243 u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3601,Z7251,(R u1 Z10 1)⟩,⟨(R u4 Z986 4),Z4715,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z5427,Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z6546,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,(R Z7385 u13 13),(R u65 Z212 65)⟩,⟨Z1148,(R (R Z4838 u78 78) u103 103),Z1148,Z1148⟩,⟨Z1983,(R Z5659 u103 103),Z1983,Z1983⟩,⟨Z2878,(R Z6777 u13 13),Z2878,Z2878⟩⟩,⟨⟨Z440,Z4184,(R Z7625 u108 108),Z440⟩,⟨Z1328,Z5110,Z1328,Z1328⟩,⟨(R Z2237 u108 108),Z5958,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3036 121),(R Z6928 u13 13),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4398,Z7849,(R u15 Z714 15)⟩,⟨Z1520,(R Z5262 u103 103),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6262 u13 13),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,Z7078,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7288,(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z4759 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z5477,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6647,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3884,Z7430,(R Z275 u78 78)⟩,⟨Z1186,(R Z4872 u78 78),Z1186,Z1186⟩,⟨(R u112 Z2070 112),Z5703,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2916 57),Z6823,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z523,Z4236,Z7674,Z523⟩,⟨(R Z1367 u31 31),Z5163,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2342,Z6018,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6972,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4498,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5302,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2609,Z6318,Z2609,Z2609⟩,⟨Z3458,(R Z7132 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3735,(R Z7317 u13 13),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R Z4782 u78 78),Z1087,Z1087⟩,⟨Z1924,(R Z5521 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2780 117),Z6721,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4016 u78 78),(R Z7479 u108 108),(R u4 Z339 4)⟩,⟨Z1231,(R Z4900 u78 78),Z1231,Z1231⟩,⟨(R u121 Z2125 121),(R Z5745 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z6865,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4298,Z7719,(R u4 Z564 4)⟩,⟨(R u60 Z1398 60),Z5193,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2382,Z6086,Z2382,Z2382⟩,⟨(R Z3206 u128 128),Z7018,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z899,Z4598,Z899,Z899⟩,⟨(R (R u96 Z1658 96) u128 128),Z5335,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2660,Z6394,Z2660,Z2660⟩,⟨Z3527,(R Z7182 u13 13),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R Z7349 u13 13),(R u68 Z165 68)⟩,⟨Z1115,(R Z4804 u78 78),Z1115,Z1115⟩,⟨Z1959,Z5557,Z1959,Z1959⟩,⟨(R u53 Z2818 53),Z6746,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4126,Z7576,(R u68 Z377 68)⟩,⟨Z1288,Z5086,Z1288,Z1288⟩,⟨Z2189,Z5828,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6906,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4340,Z7763,(R Z651 u79 79)⟩,⟨(R (R Z1473 u13 13) u31 31),Z5223,(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R u112 Z2428 112),Z6194,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3317,Z7050,Z3317,Z3317⟩⟩,⟨⟨Z941,Z4674,Z941,Z941⟩,⟨(R u106 Z1746 106),Z5395,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2698,Z6470,Z2698,Z2698⟩,⟨Z3568,Z7223,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z7255,(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z4719,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z5445,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6562,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R (R Z7390 u13 13) u108 108),(R u65 Z219 65)⟩,⟨(R Z1155 u31 31),(R Z4845 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1995,Z5674,Z1995,Z1995⟩,⟨Z2892,Z6786,Z2892,Z2892⟩⟩,⟨⟨(R Z464 u42 42),Z4194,Z7637,(R Z464 u42 42)⟩,⟨Z1335,Z5129,Z1335,Z1335⟩,⟨Z2241,Z5970,Z2241,Z2241⟩,⟨(R u121 Z3040 121),Z6934,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u15 (R Z729 u13 13) 15) u31 31),Z4406,(R (R u15 (R Z729 u13 13) 15) u31 31),(R (R u15 (R Z729 u13 13) 15) u31 31)⟩,⟨(R u96 Z1528 96),Z5279,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2560,(R (R Z6276 u13 13) u108 108),Z2560,Z2560⟩,⟨Z3382,Z7091,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7296 u13 13),Z35⟩,⟨(R u53 Z1039 53),(R Z4766 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1871,Z5484,Z1871,Z1871⟩,⟨(R u117 Z2752 117),(R Z6674 u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3966,Z7437,(R Z280 u78 78)⟩,⟨Z1209,(R Z4878 u78 78),Z1209,Z1209⟩,⟨(R u112 Z2076 112),(R Z5719 u103 103),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2921 57),Z6831,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4246,Z7683,(R Z541 u79 79)⟩,⟨(R u95 Z1373 95),Z5170,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2347,(R Z6038 u13 13),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6982,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z871,(R Z4520 u103 103),Z871,Z871⟩,⟨(R u95 Z1597 95),Z5308,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2623,Z6334,Z2623,Z2623⟩,⟨Z3465,Z7154,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3741,(R Z7329 u13 13),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R Z4787 u78 78),Z1093,Z1093⟩,⟨Z1933,Z5527,Z1933,Z1933⟩,⟨(R u117 Z2784 117),Z6729,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4031 u78 78),Z7486,(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5059,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2169 106),Z5792,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2942 121),Z6878,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4309,(R Z7725 u108 108),(R u68 Z580 68)⟩,⟨(R u96 Z1421 96),Z5204,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u106 Z2391 106),Z6114,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3211,Z7024,Z3211,Z3211⟩⟩,⟨⟨Z908,Z4614,Z908,Z908⟩,⟨(R u65 Z1692 65),(R Z5352 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6418,Z2665,Z2665⟩,⟨Z3538,(R Z7186 u13 13),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,(R Z7356 u13 13),(R u68 Z169 68)⟩,⟨Z1122,(R Z4809 u78 78),Z1122,Z1122⟩,⟨Z1965,Z5565,Z1965,Z1965⟩,⟨(R u53 Z2822 53),Z6761,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z387,Z4136,(R Z7583 u108 108),Z387⟩,⟨Z1305,(R Z5091 u103 103),Z1305,Z1305⟩,⟨Z2204,Z5834,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6914,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z666,Z4354,(R Z7823 u108 108),Z666⟩,⟨(R u95 Z1487 95),Z5229,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6218,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3331,(R Z7057 u13 13),Z3331,Z3331⟩⟩,⟨⟨Z964,Z4686,Z964,Z964⟩,⟨(R u106 Z1755 106),Z5407,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2713 u124 124),Z6486,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3577,Z7232,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7276,(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z4731,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5452,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z6614,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z248,Z3875,Z7400,Z248⟩,⟨(R u95 Z1163 95),(R (R Z4851 u78 78) u103 103),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2002,Z5679,Z2002,Z2002⟩,⟨Z2901,Z6790,Z2901,Z2901⟩⟩,⟨⟨(R u106 Z482 106),Z4206,Z7644,(R u106 Z482 106)⟩,⟨Z1339,Z5136,Z1339,Z1339⟩,⟨(R Z2318 u13 13),Z5986,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6941 u108 108),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u15 Z760 15),Z4418,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u96 Z1537 96),Z5286,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2585,(R Z6282 u13 13),Z2585,Z2585⟩,⟨Z3413,Z7114,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3721,(R Z7301 u13 13),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4770 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z5495,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),Z6694,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z3986 u78 78),Z7442,(R u15 Z301 15)⟩,⟨(R u96 Z1217 96),(R Z4889 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2100 57),(R Z5724 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),Z6842,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4254,(R Z7692 u108 108),(R u4 Z548 4)⟩,⟨Z1377,Z5181,Z1377,Z1377⟩,⟨Z2358,Z6050,Z2358,Z2358⟩,⟨Z3158,Z6988,Z3158,Z3158⟩⟩,⟨⟨Z882,(R Z4538 u103 103),Z882,Z882⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5315,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2644,Z6354,Z2644,Z2644⟩,⟨Z3472,Z7168,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3775,(R Z7337 u13 13),(R u4 Z155 4)⟩,⟨Z1101,(R Z4793 u78 78),Z1101,Z1101⟩,⟨Z1939,(R Z5533 u103 103),Z1939,Z1939⟩,⟨(R u117 Z2788 117),Z6736,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4036 u78 78),Z7512,(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),Z5065,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2181 106),Z5807,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2946,Z6886,Z2946,Z2946⟩⟩,⟨⟨(R Z595 u108 108),Z4314,Z7746,(R Z595 u108 108)⟩,⟨(R u96 Z1431 96),Z5210,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2414 15),Z6138,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u95 Z3256 95),Z7032,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z915,Z4628,Z915,Z915⟩,⟨Z1706,Z5359,Z1706,Z1706⟩,⟨Z2669,Z6434,Z2669,Z2669⟩,⟨Z3543,Z7198,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3809,(R Z7360 u13 13),(R u68 Z173 68)⟩,⟨Z1126,(R (R Z4815 u78 78) u103 103),Z1126,Z1126⟩,⟨Z1970,Z5577,Z1970,Z1970⟩,⟨(R u117 Z2843 117),(R Z6766 u13 13),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4160,Z7591,(R u65 Z421 65)⟩,⟨Z1313,Z5098,Z1313,Z1313⟩,⟨Z2214,Z5858,Z2214,Z2214⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6919 u13 13),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z670,Z4364,Z7830,Z670⟩,⟨Z1506,Z5234,Z1506,Z1506⟩,⟨(R u112 Z2495 112),(R Z6234 u13 13),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3341,(R Z7064 u13 13),Z3341,Z3341⟩⟩,⟨⟨Z969,Z4694,Z969,Z969⟩,⟨Z1777,Z5413,Z1777,Z1777⟩,⟨(R Z2717 u124 124),Z6506,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3585,Z7238,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R Z7283 u108 108),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R Z4753 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5460 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R Z6634 u108 108),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z254,Z3879,Z7420,Z254⟩,⟨(R u95 Z1175 95),(R (R Z4857 u78 78) u103 103),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R Z2052 u48 48),Z5693,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2908,Z6800,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z505 15),Z4222,Z7648,(R u15 Z505 15)⟩,⟨(R Z1363 u31 31),(R Z5144 u103 103),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2325,Z6002,Z2325,Z2325⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6953,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z811,Z4482,Z811,Z811⟩,⟨(R Z1551 u78 78),Z5291,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2601,Z6298,Z2601,Z2601⟩,⟨Z3420,Z7124,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3727,(R Z7305 u13 13),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4776 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z5501,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),(R Z6715 u13 13),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z3994 u78 78),Z7451,(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),(R Z4894 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5731 u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2932 121),Z6846,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4278,(R Z7713 u108 108),(R u4 Z557 4)⟩,⟨(R u95 Z1385 95),Z5186,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u112 Z2376 112),Z6070,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u64 Z3173 64),(R Z6996 u108 108),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z891,(R Z4547 u103 103),Z891,Z891⟩,⟨(R u96 Z1643 96),Z5328,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2648,Z6378,Z2648,Z2648⟩,⟨Z3498,(R Z7177 u13 13),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3783,(R Z7341 u13 13),(R u68 Z161 68)⟩,⟨Z1108,(R Z4798 u78 78),Z1108,Z1108⟩,⟨Z1949,(R Z5540 u103 103),Z1949,Z1949⟩,⟨(R u53 Z2808 53),Z6741,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4044 u78 78),Z7527,(R u68 Z367 68)⟩,⟨(R u121 Z1277 121),Z5074,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5816,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u57 Z2951 57),Z6897,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4328 u103 103),Z7757,(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1469 u31 31),Z5216,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2418,(R Z6170 u13 13),Z2418,Z2418⟩,⟨(R u64 Z3266 64),Z7042,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z930,Z4642,Z930,Z930⟩,⟨(R Z1738 u42 42),(R Z5371 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u60 Z2675 60),Z6454,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3550,Z7211,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3833,(R Z7379 u13 13),(R u65 Z202 65)⟩,⟨Z1130,(R Z4821 u78 78),Z1130,Z1130⟩,⟨Z1974,Z5583,Z1974,Z1974⟩,⟨Z2859,(R Z6773 u13 13),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),Z4172,Z7595,(R u65 Z428 65)⟩,⟨Z1320,(R Z5104 u103 103),Z1320,Z1320⟩,⟨Z2232,Z5865,Z2232,Z2232⟩,⟨(R u57 Z3012 57),(R Z6924 u13 13),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z676 u13 13),(R Z4380 u103 103),Z7838,(R Z676 u13 13)⟩,⟨Z1510,Z5256,Z1510,Z1510⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),(R Z6246 u13 13),(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩,⟨Z3355,Z7071,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z978 4),Z4706,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,(R Z5420 u103 103),Z1790,Z1790⟩,⟨(R u53 Z2723 53),Z6522,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3593,Z7244,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3603,(R Z7252 u108 108),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),Z4716,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1816 u103 103),Z5429,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2729 53),(R Z6550 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3841,(R Z7386 u13 13),(R u65 Z213 65)⟩,⟨(R Z1151 u31 31),(R Z4840 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1984,(R Z5661 u103 103),Z1984,Z1984⟩,⟨(R u64 Z2879 64),Z6781,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z452,Z4186,Z7628,Z452⟩,⟨Z1329,Z5111,Z1329,Z1329⟩,⟨(R Z2238 u108 108),Z5962,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3037 121),(R Z6929 u13 13),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4400,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1522 u32 32),(R Z5266 u103 103),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6266 u13 13),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,Z7079,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,Z7290,(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z4760 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z5479,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),(R Z6654 u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3885,Z7431,(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),(R Z4874 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 Z2071 112),Z5704,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2917 57),Z6825,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z529,Z4237,Z7675,Z529⟩,⟨(R u95 Z1368 95),Z5164,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2344,Z6022,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6976,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z859,Z4506,Z859,Z859⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5303,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2610,Z6322,Z2610,Z2610⟩,⟨Z3462,Z7133,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,(R Z7321 u13 13),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z4783 u78 78),Z1088,Z1088⟩,⟨Z1925,Z5523,Z1925,Z1925⟩,⟨(R u117 Z2781 117),Z6725,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4018 u78 78),(R Z7480 u108 108),(R u4 Z340 4)⟩,⟨Z1235,(R Z4903 u78 78),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z5748 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),Z6870,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4300,Z7721,(R u4 Z566 4)⟩,⟨(R u60 Z1403 60),Z5194,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6094,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R Z3207 u128 128),Z7019,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z901,Z4604,Z901,Z901⟩,⟨(R u1 Z1663 1),Z5336,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6402,Z2661,Z2661⟩,⟨Z3530,(R (R Z7183 u13 13) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3791,(R Z7350 u13 13),(R u68 Z166 68)⟩,⟨Z1116,(R Z4805 u78 78),Z1116,Z1116⟩,⟨Z1961,Z5561,Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R Z6748 u13 13),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4130,Z7578,(R u68 Z378 68)⟩,⟨Z1299,Z5087,Z1299,Z1299⟩,⟨Z2194,Z5830,Z2194,Z2194⟩,⟨(R u121 Z2979 121),Z6907,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z663,Z4346,Z7764,Z663⟩,⟨(R u95 Z1476 95),(R Z5224 u103 103),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u112 Z2430 112),Z6202,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3319,(R Z7053 u13 13),Z3319,Z3319⟩⟩,⟨⟨Z942,Z4676,Z942,Z942⟩,⟨(R u106 Z1749 106),Z5396,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2699,(R Z6474 u108 108),Z2699,Z2699⟩,⟨Z3572,Z7225,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7268,(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z4720,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),Z5446,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z6602,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,Z3868,(R Z7392 u13 13),Z225⟩,⟨Z1158,(R Z4847 u78 78),Z1158,Z1158⟩,⟨Z1996,Z5675,Z1996,Z1996⟩,⟨Z2895,Z6787,Z2895,Z2895⟩⟩,⟨⟨Z469,Z4196,Z7639,Z469⟩,⟨Z1336,Z5130,Z1336,Z1336⟩,⟨(R (R Z2264 u42 42) u48 48),Z5974,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z3041 121),Z6935,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u31 31),Z4408,(R (R u15 (R Z731 u13 13) 15) u31 31),(R (R u15 (R Z731 u13 13) 15) u31 31)⟩,⟨(R u96 Z1530 96),Z5281,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2576,(R Z6278 u13 13),Z2576,Z2576⟩,⟨Z3384,Z7103,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,(R Z7297 u13 13),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4767 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z5486,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R Z6678 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z281,(R Z3978 u78 78),(R Z7439 u108 108),Z281⟩,⟨(R u96 Z1210 96),(R Z4879 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2079 u103 103),(R Z5720 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2922 57),(R Z6834 u108 108),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4248,Z7689,(R Z544 u79 79)⟩,⟨(R u95 Z1374 95),Z5171,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2348,(R Z6040 u13 13),Z2348,Z2348⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6985,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z873,(R Z4524 u103 103),Z873,Z873⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5309,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2634,Z6338,Z2634,Z2634⟩,⟨Z3467,Z7161,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3743,(R Z7330 u13 13),(R u4 Z152 4)⟩,⟨Z1097,(R (R Z4788 u78 78) u103 103),Z1097,Z1097⟩,⟨Z1935,Z5528,Z1935,Z1935⟩,⟨(R u117 Z2785 117),(R Z6732 u13 13),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4032 u78 78),Z7491,(R u4 Z347 4)⟩,⟨(R u57 Z1250 57),Z5061,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2171 106),Z5794,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2943 121),Z6879,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4310,Z7727,(R u68 Z583 68)⟩,⟨Z1422,Z5206,Z1422,Z1422⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨(R u64 Z3219 64),(R Z7027 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z911,Z4616,Z911,Z911⟩,⟨(R u65 Z1694 65),Z5354,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6422,Z2666,Z2666⟩,⟨Z3539,Z7191,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3805,(R (R Z7357 u13 13) u108 108),(R u68 Z170 68)⟩,⟨Z1123,(R Z4811 u78 78),Z1123,Z1123⟩,⟨Z1966,Z5573,Z1966,Z1966⟩,⟨(R u117 Z2833 117),Z6762,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4144,Z7584,(R u1 Z389 1)⟩,⟨Z1310,Z5093,Z1310,Z1310⟩,⟨Z2207,Z5837,Z2207,Z2207⟩,⟨Z2999,Z6915,Z2999,Z2999⟩⟩,⟨⟨Z667,Z4355,(R Z7824 u108 108),Z667⟩,⟨Z1498,Z5230,Z1498,Z1498⟩,⟨(R u112 Z2482 112),Z6220,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3335,(R Z7058 u13 13),Z3335,Z3335⟩⟩,⟨⟨Z966,Z4688,Z966,Z966⟩,⟨Z1761,Z5408,Z1761,Z1761⟩,⟨(R Z2714 u124 124),Z6493,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3578,(R Z7233 u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z7279,(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z4732,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z5453,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6618,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z249,Z3876,Z7412,Z249⟩,⟨Z1165,(R (R Z4853 u78 78) u103 103),Z1165,Z1165⟩,⟨Z2003,Z5683,Z2003,Z2003⟩,⟨Z2904,Z6791,Z2904,Z2904⟩⟩,⟨⟨(R Z487 u78 78),Z4208,Z7645,(R Z487 u78 78)⟩,⟨Z1340,Z5137,Z1340,Z1340⟩,⟨(R Z2319 u13 13),Z5989,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6942,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4420,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u96 Z1539 96),Z5287,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2598,(R Z6284 u13 13),Z2598,Z2598⟩,⟨Z3415,Z7116,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3722,(R (R Z7302 u13 13) u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4772 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1887 53),Z5497,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2757 53),Z6702,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z304,(R Z3988 u78 78),Z7447,Z304⟩,⟨(R u96 Z1219 96),(R Z4890 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2102 57),(R Z5727 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),(R Z6843 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4256,Z7693,(R u4 Z551 4)⟩,⟨(R u95 Z1378 95),Z5182,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2368,Z6054,Z2368,Z2368⟩,⟨(R u64 Z3170 64),Z6989,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z885,(R Z4540 u103 103),Z885,Z885⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5323,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2645,Z6358,Z2645,Z2645⟩,⟨Z3489,(R Z7173 u13 13),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3776,(R (R Z7338 u13 13) u108 108),(R u4 Z157 4)⟩,⟨Z1102,(R Z4794 u78 78),Z1102,Z1102⟩,⟨Z1942,(R Z5534 u103 103),Z1942,Z1942⟩,⟨(R u117 Z2789 117),Z6737,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4041 u78 78),Z7516,(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),Z5067,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2182 106),Z5809,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6891,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z644,Z4316,(R Z7749 u108 108),Z644⟩,⟨(R u96 Z1432 96),(R Z5211 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2415,(R Z6150 u108 108),Z2415,Z2415⟩,⟨(R u95 Z3257 95),Z7034,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z916,Z4632,Z916,Z916⟩,⟨Z1712,Z5361,Z1712,Z1712⟩,⟨Z2670,Z6441,Z2670,Z2670⟩,⟨Z3546,Z7199,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R Z7371 u13 13),(R u68 Z174 68)⟩,⟨Z1127,(R Z4817 u78 78),Z1127,Z1127⟩,⟨Z1971,Z5579,Z1971,Z1971⟩,⟨(R u117 Z2845 117),(R Z6767 u13 13),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4165,(R Z7592 u108 108),(R u65 Z422 65)⟩,⟨Z1315,Z5100,Z1315,Z1315⟩,⟨Z2215,Z5859,Z2215,Z2215⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6920 u13 13),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z671,Z4366,(R Z7833 u108 108),Z671⟩,⟨Z1507,Z5249,Z1507,Z1507⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),(R Z6236 u13 13),(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨Z3351,(R Z7065 u13 13),Z3351,Z3351⟩⟩,⟨⟨Z970,Z4696,Z970,Z970⟩,⟨Z1782,Z5414,Z1782,Z1782⟩,⟨(R Z2718 u124 124),Z6510,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3586,Z7241,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R Z7284 u108 108),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z4754 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5462 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),Z6638,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z257,Z3881,Z7421,Z257⟩,⟨Z1178,(R (R Z4858 u78 78) u103 103),Z1178,Z1178⟩,⟨(R Z2055 u48 48),Z5694,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2909 u128 128),Z6802,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z506 15),Z4224,Z7649,(R u15 Z506 15)⟩,⟨(R Z1364 u31 31),(R Z5146 u103 103),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2328,Z6006,Z2328,Z2328⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6960,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4484,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5298,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2602,Z6302,Z2602,Z2602⟩,⟨Z3422,Z7126,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,(R Z7309 u13 13),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4778 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z5504,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),Z6716,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z3996 u78 78),Z7470,(R (R Z333 u79 79) u103 103)⟩,⟨Z1224,(R Z4896 u78 78),Z1224,Z1224⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5739 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2933 121),(R Z6858 u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4282,Z7714,(R u4 Z560 4)⟩,⟨(R u95 Z1386 95),Z5188,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u112 Z2377 112),Z6074,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u64 Z3174 64),Z6997,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z892,(R Z4548 u103 103),Z892,Z892⟩,⟨(R u96 Z1644 96),(R Z5329 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2649,(R Z6382 u108 108),Z2649,Z2649⟩,⟨Z3500,(R Z7178 u13 13),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R Z7343 u13 13),(R u68 Z162 68)⟩,⟨Z1110,(R Z4799 u78 78),Z1110,Z1110⟩,⟨Z1952,(R Z5541 u103 103),Z1952,Z1952⟩,⟨(R u53 Z2809 53),(R Z6743 u108 108),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4046 u78 78),Z7528,(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z5077 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5824,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u57 Z2953 57),Z6898,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4334,(R Z7759 u108 108),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1470 u13 13) u31 31),Z5218,(R (R Z1470 u13 13) u31 31),(R (R Z1470 u13 13) u31 31)⟩,⟨(R u15 Z2419 15),Z6174,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7043,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z935,Z4644,Z935,Z935⟩,⟨(R u106 Z1740 106),(R Z5372 u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u60 Z2677 60),Z6456,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3551,Z7216,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3835,(R Z7380 u13 13),(R u65 Z206 65)⟩,⟨Z1135,(R Z4822 u78 78),Z1135,Z1135⟩,⟨Z1975,Z5586,Z1975,Z1975⟩,⟨Z2869,(R (R Z6774 u13 13) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z430 65),Z4174,Z7621,(R u65 Z430 65)⟩,⟨Z1322,Z5106,Z1322,Z1322⟩,⟨Z2233,Z5868,Z2233,Z2233⟩,⟨(R u57 Z3013 57),(R Z6925 u13 13),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z677 u13 13),Z4388,(R Z7843 u108 108),(R Z677 u13 13)⟩,⟨Z1517,Z5257,Z1517,Z1517⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),(R Z6250 u13 13),(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩,⟨Z3357,Z7072,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z980 4),Z4708,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,Z5422,Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z6526,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3594,Z7245,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36390 ok36390)
