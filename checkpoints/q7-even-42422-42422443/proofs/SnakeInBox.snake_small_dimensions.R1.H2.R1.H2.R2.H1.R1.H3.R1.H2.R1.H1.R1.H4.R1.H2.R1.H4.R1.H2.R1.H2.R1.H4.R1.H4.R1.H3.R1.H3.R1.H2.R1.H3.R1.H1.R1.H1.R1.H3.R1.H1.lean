import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s16357 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16845881406) (lf 155659) (lf 155659)) (lf 31339772698647) (lf 53332287299617) (lf 3424567)) (node (node (lf 10805715085) (lf 114358739402766) (lf 10805715085) (lf 10805715085)) (lf 112163609419970) (lf 136904835915945) (lf 3473779)) (node (node (lf 1269901) (lf 96767358402586) (lf 1269901) (lf 1269901)) (lf 8707854109071898083468) (lf 62129722499121) (lf 8855446057362144362542)) (node (node (lf 7046832169) (lf 107763951239216) (lf 7046832169) (lf 7046832169)) (lf 9076770979996205891734) (lf 136905775325369) (lf 1022431474152505358))) (node (node (node (lf 1188989886728962064) (lf 1044959922616074328) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 8120639543) (lf 1013431976714698912) (lf 3342663)) (node (node (lf 14161207443) (lf 990882087907393556) (lf 14161207443) (lf 14161207443)) (lf 5436416071) (lf 909387) (lf 3506559)) (node (node (lf 158336117121040) (lf 101165807632416) (lf 158336117121040) (lf 158336117121040)) (lf 132505178579145) (lf 1085498367650955440) (lf 8486466156383682871372)) (node (node (lf 3288637453) (lf 108863999754296) (lf 3288637453) (lf 3288637453)) (lf 1117015867454570696) (lf 1720444884026638398) (lf 15234940950))) (node (node (node (lf 11476787339) (lf 82472767504396) (lf 11476787339) (lf 11476787339)) (lf 4228309039) (lf 134705543946405) (lf 3473755)) (node (node (lf 1253401) (lf 14765162516) (lf 1253401) (lf 1253401)) (lf 15638077641) (lf 1663147) (lf 139650191573046)) (node (node (lf 12013887651) (lf 990893084097576996) (lf 12013887651) (lf 12013887651)) (lf 14430134467) (lf 1859795) (lf 126458199326806)) (node (node (lf 105015240155279) (lf 8560226106682844512324) (lf 105015240155279) (lf 105015240155279)) (lf 9224362949183415074970) (lf 3260681) (lf 1130525562998865952))) (node (node (node (lf 11678113930) (lf 6493974567954688507918) (lf 11678113930) (lf 11678113930)) (lf 1450145) (lf 9076870067985174806694) (lf 3228009)) (node (node (lf 14563877013) (lf 7674674279463350894614) (lf 14563877013) (lf 14563877013)) (lf 114912724082885) (lf 7584210991) (lf 126459138850916)) (node (node (lf 127005338427555) (lf 101166210285606) (lf 127005338427555) (lf 127005338427555)) (lf 52232641372183) (lf 17114800375) (lf 139653412798566)) (node (lf 132503030849705) (lf 8523604059) (lf 3244315) (lf 1044959919260631078)))) (node (node (node (node (lf 1161964990027153418) (lf 1022431477910601798) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 101717107859607) (lf 123710025212113) (lf 3309881)) (node (node (lf 14027071633) (lf 5903633724897170210836) (lf 14027071633) (lf 14027071633)) (lf 125358017413317) (lf 136904835899593) (lf 3408249)) (node (node (lf 1319053) (lf 122056126218266) (lf 1319053) (lf 1319053)) (lf 6375923727) (lf 13577312605488510795824) (lf 139649654702126)) (node (node (lf 12416524455) (lf 8560226095687728234544) (lf 12416524455) (lf 12416524455)) (lf 6510288983) (lf 136904835801273) (lf 1022431474555158548))) (node (node (node (lf 1384601) (lf 1802339) (lf 1384601) (lf 1384601)) (lf 12416639129) (lf 843875) (lf 3440975)) (node (node (lf 10201768082) (lf 990888684977258516) (lf 10201768082) (lf 10201768082)) (lf 7047028805) (lf 1941731) (lf 119858445107246)) (node (node (lf 15100813465) (lf 107762877497376) (lf 15100813465) (lf 15100813465)) (lf 132506252353737) (lf 2023669) (lf 123158993305676)) (node (node (lf 34637904994343) (lf 122058139484216) (lf 34637904994343) (lf 34637904994343)) (lf 9150593986187843141784) (lf 1148555360443678942) (lf 1022435873004388378))) (node (node (node (lf 7453250302387237781643) (lf 7674566187574735667212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 17114325175) (lf 9003056068993060733092) (lf 3408225)) (node (node (lf 5972893719) (lf 84672461881366) (lf 5972893719) (lf 5972893719)) (lf 6107537483) (lf 7584194637) (lf 136353133035596)) (node (node (lf 827429) (lf 114360215797796) (lf 827429) (lf 827429)) (lf 981902380672499858) (lf 16712114405) (lf 9371954915616207143002)) (node (node (lf 131404458745999) (lf 114362497499206) (lf 131404458745999) (lf 131404458745999)) (lf 14832853197) (lf 3244301) (lf 1022408385884373028))) (node (node (node (lf 3288473615) (lf 91268994875406) (lf 3288473615) (lf 3288473615)) (lf 4765294659) (lf 66528037642343) (lf 3441003)) (node (node (lf 7969822190145161576596) (lf 990896381692985366) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 121510062301381) (lf 1040495) (lf 1884262)) (node (node (lf 1035923583082487970) (lf 7674737338654227218470) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 103367511432038389123694614) (lf 17114783975) (lf 1022413881831981068)) (node (lf 16174686353) (lf 140202833862871) (lf 3277089) (lf 124809335144496)))) (node (node (node (node (lf 1335443) (lf 15235334214) (lf 1335443) (lf 1335443)) (lf 105015642742935) (lf 123710025113761) (lf 3473723)) (node (node (lf 1812111379) (lf 82473304375316) (lf 1812111379) (lf 1812111379)) (lf 12027736550504451858498) (lf 9150666052579048063176) (lf 3187075)) (node (node (lf 14832279693) (lf 90170691190816) (lf 14832279693) (lf 14832279693)) (lf 7583965261) (lf 132507057856721) (lf 8486466144289054965814)) (node (node (lf 15637749925) (lf 14765391920) (lf 15637749925) (lf 15637749925)) (lf 103972048137830297584074776) (lf 9187586568371679461560) (lf 16845537300))) (node (node (node (lf 1138699) (lf 15571116136) (lf 1138699) (lf 1138699)) (lf 16711622825) (lf 1859747) (lf 3375445)) (node (node (lf 10256777044238889312274) (lf 101165002326036) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 13490512069) (lf 1958115) (lf 112162400469046)) (node (node (lf 15100813465) (lf 114359947362336) (lf 15100813465) (lf 15100813465)) (lf 1080978823225868432) (lf 2007219) (lf 8265123247394833252438)) (node (node (lf 11142328850567662002214) (lf 1044956072580546622) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 12765570287405265141786) (lf 9408965512754617893054) (lf 1022408385615937568))) (node (node (node (lf 112159850864778) (lf 96766418878476) (lf 112159850864778) (lf 112159850864778)) (lf 1564857) (lf 108203214782563847118798918) (lf 3375461)) (node (node (lf 3825475609) (lf 87970996813846) (lf 3825475609) (lf 3825475609)) (lf 13758980235) (lf 893005) (lf 125358956118106)) (node (node (lf 15302197413) (lf 6789194543922755797030) (lf 15302197413) (lf 15302197413)) (lf 186922882973764) (lf 8121147479) (lf 8486529217773582450784)) (node (node (lf 8781505959233624260750) (lf 14765654096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53332690034775) (lf 3162391) (lf 1022431475628900388))) (node (node (node (lf 5435957261) (lf 8191210130727875624974) (lf 5435957261) (lf 5435957261)) (lf 13624729795) (lf 108807751488355205487591464) (lf 3375473)) (node (node (lf 14698111115) (lf 114359276273686) (lf 14698111115) (lf 14698111115)) (lf 130306155323533) (lf 17114734831) (lf 2031736)) (node (node (lf 1384489) (lf 122056931524646) (lf 1384489) (lf 1384489)) (lf 135804653084887) (lf 16577781943) (lf 1022435872064864268)) (node (lf 100067571941522) (lf 1144037465621479638) (lf 3375405) (lf 16845766704)))) (node (node (node (node (lf 204817) (lf 1044959922079203408) (lf 204817) (lf 204817)) (lf 9076626847213796245654) (lf 123709622460577) (lf 3547567)) (node (node (lf 12013707411) (lf 6789122476433113088020) (lf 12013707411) (lf 12013707411)) (lf 126458200129735) (lf 9150666052578913616040) (lf 3383707)) (node (node (lf 1318945) (lf 7674638256163890004000) (lf 1318945) (lf 1318945)) (lf 62128917192781) (lf 1085498367919587536) (lf 125356540198966)) (node (node (lf 8560118009301034123428) (lf 990896383974686776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 136903762043081) (lf 2056411) (lf 1022431474689376278))) (node (node (node (lf 9597722763) (lf 78074720927756) (lf 9597722763) (lf 9597722763)) (lf 21072691226) (lf 13134568226422340206628) (lf 3227993)) (node (node (lf 117657945956498) (lf 107762072190996) (lf 117657945956498) (lf 117657945956498)) (lf 14027399365) (lf 1859787) (lf 126456051843126)) (node (node (lf 11476967587) (lf 127554087092256) (lf 11476967587) (lf 11476967587)) (lf 712787) (lf 2023603) (lf 9371954913417183887446)) (node (node (lf 105015240155307) (lf 8191246189211708604484) (lf 105015240155307) (lf 105015240155307)) (lf 122610245001371) (lf 3383707) (lf 1022425977802244128))) (node (node (node (lf 95667176464522) (lf 14765096972) (lf 95667176464522) (lf 95667176464522)) (lf 12819308705) (lf 9076870068535266394310) (lf 3506533)) (node (node (lf 10805780631) (lf 91269531746326) (lf 10805780631) (lf 10805780631)) (lf 1679437) (lf 131957302001868) (lf 125359358771296)) (node (node (lf 10847144912192706764834) (lf 96768163708966) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 52232775720983) (lf 8523800631) (lf 126458870415456)) (node (node (lf 62125695688721) (lf 122060286967896) (lf 62125695688721) (lf 62125695688721)) (lf 69825498701911) (lf 3293463) (lf 1022418281623388198))) (node (node (node (lf 9731956877) (lf 8191237152325639897102) (lf 9731956877) (lf 9731956877)) (lf 5167980613) (lf 136905372803303) (lf 3482023)) (node (node (lf 1319067) (lf 127553416003606) (lf 1319067) (lf 1319067)) (lf 8117504253868195217548) (lf 17114718383) (lf 8265060175009817395246)) (node (node (lf 7046766631) (lf 8560118009296671146032) (lf 7046766631) (lf 7046766631)) (lf 135804653068439) (lf 1693419988264484952) (lf 16845471756)) (node (lf 20669825044) (lf 1843297) (lf 3244337) (lf 1130525564609478712))))) (node (node (node (node (node (lf 286731) (lf 1022425980218163268) (lf 286731) (lf 286731)) (lf 34638307581975) (lf 1585320401457315920) (lf 3473719)) (node (node (lf 11879456909) (lf 14765113358) (lf 11879456909) (lf 11879456909)) (lf 1026932878649893058) (lf 136905372803301) (lf 3506547)) (node (node (lf 14832328845) (lf 7674737332057157451802) (lf 14832328845) (lf 14832328845)) (lf 6376005703) (lf 62129454063665) (lf 123156980039726)) (node (node (lf 7046897705) (lf 990900781484392496) (lf 7046897705) (lf 7046897705)) (lf 9076798002144061472918) (lf 136905641238745) (lf 15234875406))) (node (node (node (lf 1253521) (lf 14496325720) (lf 1253521) (lf 1253521)) (lf 66524279136297) (lf 1013431976446263456) (lf 3375437)) (node (node (lf 12013756563) (lf 90169885884436) (lf 12013756563) (lf 12013756563)) (lf 5973286983) (lf 811083) (lf 3539327)) (node (node (lf 1297089471455625232) (lf 990896382364074016) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 132506252353741) (lf 1085497268139327664) (lf 117661435084876)) (node (node (lf 164933992316964) (lf 114361557975096) (lf 164933992316964) (lf 164933992316964)) (lf 1008925627905540248) (lf 14093884494345342271550) (lf 16845553686))) (node (node (node (lf 13624270987) (lf 7674539165976971395084) (lf 13624270987) (lf 13624270987)) (lf 8523341879) (lf 9003074085041039229124) (lf 3490139)) (node (node (lf 1677910037) (lf 122055723565076) (lf 1677910037) (lf 1677910037)) (lf 15638143177) (lf 9224444023323630321834) (lf 117661435084876)) (node (node (lf 8338730055520019054755) (lf 104464611000356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14430134419) (lf 1859763) (lf 131955757547606)) (node (node (lf 131403519221903) (lf 14765555780) (lf 131403519221903) (lf 131403519221903)) (lf 9224371956382669815962) (lf 3293449) (lf 1044959918857977888))) (node (node (node (lf 1187857) (lf 7674566188674247294990) (lf 1187857) (lf 1187857)) (lf 12416589985) (lf 1908841) (lf 3309929)) (node (node (lf 12416458905) (lf 990893083158052886) (lf 12416458905) (lf 12416458905)) (lf 121510062301387) (lf 8523735143) (lf 136354743648356)) (node (node (lf 127005875298467) (lf 7674701309857208188966) (lf 127005875298467) (lf 127005875298467)) (lf 65427317907479) (lf 16712130791) (lf 1022395190134030348)) (node (lf 11879702673) (lf 8523604055) (lf 3178785) (lf 15235072038)))) (node (node (node (node (lf 1204363) (lf 1022435875957178438) (lf 1204363) (lf 1204363)) (lf 135802102669463) (lf 123710025212065) (lf 3359035)) (node (node (lf 14027202705) (lf 6789077440436839301140) (lf 14027202705) (lf 14027202705)) (lf 1630279) (lf 136904835899561) (lf 3424633)) (node (node (lf 14832377997) (lf 127553684439066) (lf 14832377997) (lf 14832377997)) (lf 12322920488879407054918) (lf 132507192074449) (lf 8265060179407863906358)) (node (node (lf 15637749927) (lf 114361021104176) (lf 15637749927) (lf 15637749927)) (lf 8120901719) (lf 1121531563521933528) (lf 1022435872601735188))) (node (node (node (lf 1646745) (lf 1859804) (lf 1646745) (lf 1646745)) (lf 16711622839) (lf 1876195) (lf 3457359)) (node (node (lf 1237015) (lf 96766955749396) (lf 1237015) (lf 1237015)) (lf 5973352521) (lf 2056429) (lf 126455514972206)) (node (node (lf 1319057) (lf 7674737335355692335136) (lf 1319057) (lf 1319057)) (lf 132506252353681) (lf 2056437) (lf 125358016593996)) (node (node (lf 26941189316623) (lf 127555697705016) (lf 26941189316623) (lf 26941189316623)) (lf 1117015867454455960) (lf 1148555360443678910) (lf 1044959918455324698))) (node (node (node (lf 1207006482650996746) (lf 87970325725196) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 17114325167) (lf 9003074083391570215076) (lf 3473761)) (node (node (lf 2214797333) (lf 6789122477532624715798) (lf 2214797333) (lf 2214797333)) (lf 745547) (lf 925805) (lf 1671244)) (node (node (lf 11275640994) (lf 999920074561929252) (lf 11275640994) (lf 11275640994)) (lf 5973368901) (lf 16645005540) (lf 125358956118106)) (node (node (lf 8781505959783715651750) (lf 122059079008326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101305037) (lf 3162383) (lf 1022413883442593828))) (node (node (node (lf 5435957263) (lf 7674638246268285353998) (lf 5435957263) (lf 5435957263)) (lf 13356277955) (lf 66528037642341) (lf 3457387)) (node (node (lf 1269787) (lf 104463671476246) (lf 1269787) (lf 1269787)) (lf 114912724033677) (lf 8523735087) (lf 136355548954736)) (node (node (lf 1035927981128999074) (lf 108862791794726) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 122610110882003) (lf 17114783959) (lf 1022418279878557708)) (node (lf 1080961229026295952) (lf 140202699612375) (lf 3227943) (lf 1130525564072607792)))) (node (node (node (node (lf 1597587) (lf 1022435876628267088) (lf 1597587) (lf 1597587)) (lf 7010591510958326464662) (lf 123709890961617) (lf 3506491)) (node (node (lf 1812127763) (lf 7674539170375017906196) (lf 1812127763) (lf 1812127763)) (lf 117661167575234) (lf 9150666052579048063144) (lf 3219847)) (node (node (lf 1810581) (lf 6789149504627947126816) (lf 1810581) (lf 1810581)) (lf 7583965257) (lf 132507057856689) (lf 9150548930943806783542)) (node (node (lf 12416589993) (lf 122057602613296) (lf 12416589993) (lf 12416589993)) (lf 123709622509769) (lf 1121531562716496056) (lf 1022405086409916438))) (node (node (node (lf 1006739467) (lf 5903597691702104670220) (lf 1006739467) (lf 1006739467)) (lf 16711622809) (lf 1876069) (lf 3424597)) (node (node (lf 1252047979033067543) (lf 8191210134026410508308) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 14027399367) (lf 2056431) (lf 117659958689846)) (node (node (lf 15100813457) (lf 118757993938976) (lf 15100813457) (lf 15100813457)) (lf 1080987069898653840) (lf 2056439) (lf 119861129461846)) (node (node (lf 11142328842871013425166) (lf 122058542137406) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 122610379350227) (lf 3195139) (lf 1022413883174158368))) (node (node (node (lf 3154255887) (lf 990893082486964236) (lf 3154255887) (lf 3154255887)) (lf 1564849) (lf 108203214782563847118798886) (lf 3391845)) (node (node (lf 5972959257) (lf 990882088041611286) (lf 5972959257) (lf 5972959257)) (lf 14698504387) (lf 16175177957) (lf 126458467762266)) (node (node (lf 1368103) (lf 7674638259462424887334) (lf 1368103) (lf 1368103)) (lf 186922480205844) (lf 8121147447) (lf 8855464099248444571744)) (node (node (lf 1450033) (lf 122059750096976) (lf 1450033) (lf 1450033)) (lf 6510338139) (lf 3211543) (lf 1022435873675477028))) (node (node (node (lf 3288604689) (lf 104463134605326) (lf 3288604689) (lf 3288604689)) (lf 14161600707) (lf 108807751488355205353373736) (lf 3408241)) (node (node (lf 119857170497674) (lf 1044956069896192022) (lf 119857170497674) (lf 119857170497674)) (lf 121509793800333) (lf 16175194287) (lf 2080894)) (node (node (lf 2751782949) (lf 127554489745446) (lf 2751782949) (lf 2751782949)) (lf 122610110881943) (lf 16577650871) (lf 1130525561656688652)) (node (lf 3825508373) (lf 139653010940122) (lf 3440941) (lf 1022421581366280248)))) (node (node (node (node (lf 335889) (lf 13959454800) (lf 335889) (lf 335889)) (lf 9076653869361651826838) (lf 1013431976714764496) (lf 3195205)) (node (node (lf 14161191059) (lf 7969714097152671875092) (lf 14161191059) (lf 14161191059)) (lf 126458200121538) (lf 893027) (lf 3408255)) (node (node (lf 158331889188880) (lf 990888685782564896) (lf 158331889188880) (lf 158331889188880)) (lf 62128917192777) (lf 1085498367919587504) (lf 9150620988537844842550)) (node (node (lf 11745452195) (lf 104465953177656) (lf 11745452195) (lf 11745452195)) (lf 136903762043033) (lf 2089087) (lf 124809334931478))) (node (node (node (lf 11476770955) (lf 990873291277369356) (lf 11476770955) (lf 11476770955)) (lf 2572314) (lf 13134568224772871192612) (lf 3359067)) (node (node (lf 963870386017198226) (lf 108861583835156) (lf 963870386017198226) (lf 963870386017198226)) (lf 14564270277) (lf 1859755) (lf 131953610063926)) (node (node (lf 12013838499) (lf 7674593222366639472676) (lf 12013838499) (lf 12013838499)) (lf 745555) (lf 2056419) (lf 8486529212276024311894)) (node (node (lf 97318524510351) (lf 8560181070686570725444) (lf 97318524510351) (lf 97318524510351)) (lf 9224371956933029675210) (lf 3178761) (lf 1022431475360464928))) (node (node (node (lf 9664848010) (lf 122055186694156) (lf 9664848010) (lf 9664848010)) (lf 12819243169) (lf 9076870068535266394278) (lf 3408231)) (node (node (lf 12416393367) (lf 7674638250666331865110) (lf 12416393367) (lf 12416393367)) (lf 44535388872717) (lf 7584211047) (lf 136354475212896)) (node (node (lf 100617059377319) (lf 7674674288259443916838) (lf 100617059377319) (lf 100617059377319)) (lf 65426915254343) (lf 7986798679) (lf 139653010145376)) (node (node (lf 7583703081) (lf 15571058792) (lf 7583703081) (lf 7583703081)) (lf 8523620447) (lf 3326231) (lf 1022424878693253158))) (node (node (node (lf 10805715087) (lf 107761669537806) (lf 10805715087) (lf 10805715087)) (lf 6778626117) (lf 132506789404873) (lf 3359091)) (node (node (lf 14832378011) (lf 6493974574551758274586) (lf 14832378011) (lf 14832378011)) (lf 8707800064226900869260) (lf 1144046262788341934) (lf 112161863598126)) (node (node (lf 3825541157) (lf 101166881374256) (lf 3825541157) (lf 3825541157)) (lf 9076798002144061571270) (lf 1693419988264353848) (lf 1022405085873045518)) (node (lf 1499191) (lf 53332690018385) (lf 3375413) (lf 1044959920468590648))))) (node (node (node (node (node (lf 548875) (lf 15235317828) (lf 548875) (lf 548875)) (lf 11437512784544570728470) (lf 1585320401457315872) (lf 3227961)) (node (node (lf 14026940557) (lf 122055320911886) (lf 14026940557) (lf 14026940557)) (lf 125357748953282) (lf 132506789388489) (lf 3252619)) (node (node (lf 1810587) (lf 114359544709146) (lf 1810587) (lf 1810587)) (lf 5436399631) (lf 13577312605488510992464) (lf 125356003328046)) (node (node (lf 11342766245) (lf 108863462883376) (lf 11342766245) (lf 11342766245)) (lf 9076798001593970114710) (lf 136905641238713) (lf 16845488142))) (node (node (node (lf 1384593) (lf 15235481688) (lf 1384593) (lf 1384593)) (lf 66524279136281) (lf 1013430876934635680) (lf 3457357)) (node (node (lf 14161240211) (lf 91269397528596) (lf 14161240211) (lf 14161240211)) (lf 7047028807) (lf 1630363545496207434) (lf 100067235512366)) (node (node (lf 1297089471455625232) (lf 8191210140623480274976) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 123709085556881) (lf 974947) (lf 119860458373196)) (node (node (lf 164933992218636) (lf 1044956072177893432) (lf 164933992218636) (lf 164933992218636)) (lf 1117015867454570648) (lf 140204310257855) (lf 1022407285701640218))) (node (node (node (lf 11476885643) (lf 84671790792716) (lf 11476885643) (lf 11476885643)) (lf 8523341871) (lf 9003074085041039229092) (lf 3318163)) (node (node (lf 2214797335) (lf 127553281785876) (lf 2214797335) (lf 2214797335)) (lf 1663051) (lf 1941613) (lf 123158993305676)) (node (node (lf 303139) (lf 990899681167441956) (lf 303139) (lf 303139)) (lf 14698569923) (lf 1728691) (lf 139652339056726)) (node (node (lf 105015105904807) (lf 127556503011396) (lf 105015105904807) (lf 105015105904807)) (lf 123709890977997) (lf 3326217) (lf 15235022880))) (node (node (node (lf 1140973581) (lf 990879888481452046) (lf 1140973581) (lf 1140973581)) (lf 104465954111648) (lf 62129454243941) (lf 3359083)) (node (node (lf 14563942553) (lf 101165136543766) (lf 14563942553) (lf 14563942553)) (lf 114912724082829) (lf 909415) (lf 1867876)) (node (node (lf 127005875364007) (lf 990896382766727206) (lf 127005875364007) (lf 127005875364007)) (lf 103367511432038939215151174) (lf 16712130775) (lf 1022407284762116108)) (node (lf 16174686383) (lf 123710025195735) (lf 3211553) (lf 16845684774)))) (node (node (node (node (lf 1335435) (lf 1130525565549002822) (lf 1335435) (lf 1335435)) (lf 105015642841255) (lf 123710025179345) (lf 3391803)) (node (node (lf 7674638256168252850316) (lf 7674521155976508391444) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 5839069255) (lf 136905372803273) (lf 3449251)) (node (node (lf 1810593) (lf 7674584212968361459744) (lf 1810593) (lf 1810593)) (lf 1712209) (lf 132507192074417) (lf 112162400469046)) (node (node (lf 11879653541) (lf 118759067680816) (lf 11879653541) (lf 11879653541)) (lf 66526963769431) (lf 1121531563521933496) (lf 1044959918052671508))) (node (node (node (lf 1646761) (lf 2056412) (lf 1646761) (lf 1646761)) (lf 136901614297257) (lf 1892579) (lf 3490127)) (node (node (lf 1252030384833749010) (lf 7674674278363839266836) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 7047094345) (lf 1941707) (lf 136351119769646)) (node (node (lf 15100813457) (lf 108862389141536) (lf 15100813457) (lf 15100813457)) (lf 1080987069898653896) (lf 2007267) (lf 126457528238156)) (node (node (lf 34637904994319) (lf 114361960628286) (lf 34637904994319) (lf 34637904994319)) (lf 1794139) (lf 1148555360443547838) (lf 15234973722))) (node (node (node (lf 13758472331) (lf 990882087370522636) (lf 13758472331) (lf 13758472331)) (lf 140200551833775) (lf 1892455) (lf 3490145)) (node (node (lf 3825410069) (lf 7969714098252183502870) (lf 3825410069) (lf 3825410069)) (lf 13758980291) (lf 7315693645) (lf 125358687682646)) (node (node (lf 125355601207458) (lf 1044956070835716132) (lf 125355601207458) (lf 125355601207458)) (lf 5973368853) (lf 8523817079) (lf 126458467762266)) (node (node (lf 8781442908838841073806) (lf 127556637229126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 123160135155916) (lf 3244303) (lf 1022418281489170468))) (node (node (node (lf 2214731789) (lf 8560081961807954444302) (lf 2214731789) (lf 2214731789)) (lf 13624713411) (lf 62129454227497) (lf 3506539)) (node (node (lf 1270064574753816586) (lf 7674737329858134196246) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 130306960662733) (lf 909359) (lf 1966192)) (node (node (lf 1035927981531660455) (lf 114360350015526) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 119311441748119) (lf 17114783927) (lf 1022425976460066828)) (node (lf 12282388643) (lf 1144037465621479638) (lf 3260711) (lf 11811971120)))) (node (node (node (node (lf 1597603) (lf 124809335406672) (lf 1597603) (lf 1597603)) (lf 9076653869361651925158) (lf 123709890961569) (lf 3522875)) (node (node (lf 10134659219) (lf 84672327663636) (lf 10134659219) (lf 10134659219)) (lf 126457260597442) (lf 8855486620552901755048) (lf 3416479)) (node (node (lf 1810573) (lf 990883188224344096) (lf 1810573) (lf 1810573)) (lf 7584096337) (lf 132507057660081) (lf 123157516910646)) (node (node (lf 15637815465) (lf 127555160834096) (lf 15637815465) (lf 15637815465)) (lf 136904298930391) (lf 1121530463204868280) (lf 1022407285433204758))) (node (node (node (lf 1812045835) (lf 6493893502061884063756) (lf 1812045835) (lf 1812045835)) (lf 1116994424628641944) (lf 57731139018789) (lf 3424599)) (node (node (lf 118209782161559) (lf 104463537258516) (lf 118209782161559) (lf 118209782161559)) (lf 14564270279) (lf 1958091) (lf 123157516910646)) (node (node (lf 1335331) (lf 14765260832) (lf 1335331) (lf 1335331)) (lf 1080987069898621072) (lf 2023651) (lf 9371927891819419615318)) (node (node (lf 11142328850567594819598) (lf 127556100358206) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 122610379350171) (lf 3416479) (lf 1022418281220735008))) (node (node (node (lf 1215997189231337482) (lf 8191210129628363997196) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 1564833) (lf 108203214782563297027211302) (lf 3424613)) (node (node (lf 5973155865) (lf 7674593214670058078230) (lf 5973155865) (lf 5973155865)) (lf 14698504331) (lf 16175177933) (lf 1785946)) (node (node (lf 56628540203047) (lf 990888686185218086) (lf 56628540203047) (lf 56628540203047)) (lf 1761367) (lf 8523800679) (lf 125359358771296)) (node (node (lf 7583703087) (lf 127557308317776) (lf 7583703087) (lf 7583703087)) (lf 69825498701915) (lf 3227927) (lf 1044959919126413348))) (node (node (node (lf 5436088337) (lf 7305793436785970806798) (lf 5436088337) (lf 5436088337)) (lf 8338874188302428700867) (lf 132506789404901) (lf 3441009)) (node (node (lf 10805797013) (lf 14765178902) (lf 10805797013) (lf 10805797013)) (lf 130305886822541) (lf 17114718439) (lf 7527091332868290822190)) (node (node (lf 3288670247) (lf 7674674293757002055728) (lf 3288670247) (lf 3288670247)) (lf 119311441649815) (lf 2039929) (lf 1044959917515800588)) (node (lf 20669988900) (lf 139653010940118) (lf 3457325) (lf 1022431476971077688)))) (node (node (node (node (lf 598033) (lf 15235416144) (lf 598033) (lf 598033)) (lf 1515577) (lf 8302034753247350751392) (lf 3227973)) (node (node (lf 10403111059) (lf 990879888884105236) (lf 10403111059) (lf 10403111059)) (lf 1646665) (lf 893003) (lf 3441023)) (node (node (lf 1297089471455625232) (lf 96767761055776) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 101553901350691461164236816) (lf 8892402629997261095088) (lf 9371981917422762115126)) (node (node (lf 11745452171) (lf 990899682509619256) (lf 11745452171) (lf 11745452171)) (lf 136904298930377) (lf 1720444884563640414) (lf 1130525562327777302))) (node (node (node (lf 13624254603) (lf 81373255860236) (lf 13624254603) (lf 13624254603)) (lf 21072691226) (lf 134705812644037) (lf 3391835)) (node (node (lf 117659959230615) (lf 114359142055956) (lf 117659959230615) (lf 117659959230615)) (lf 15638012101) (lf 2056395) (lf 136351656640566)) (node (node (lf 11476983971) (lf 91270471270436) (lf 11476983971) (lf 11476983971)) (lf 6107619411) (lf 2056403) (lf 125358687682646)) (node (node (lf 105015240155303) (lf 108864805060676) (lf 105015240155303) (lf 105015240155303)) (lf 9224371956933029675162) (lf 3211529) (lf 1022435873407041568))) (node (node (node (lf 95667176464522) (lf 127552744914956) (lf 95667176464522) (lf 95667176464522)) (lf 1515697) (lf 8781695141208057757862) (lf 3424615)) (node (node (lf 14563877015) (lf 990888685111476246) (lf 14563877015) (lf 14563877015)) (lf 12249124497688531386436) (lf 8523751535) (lf 1835104)) (node (node (lf 127005875314855) (lf 990893084231794726) (lf 127005875314855) (lf 127005875314855)) (lf 48934106488855) (lf 7986798647) (lf 126459138850916)) (node (node (lf 11216124826914795094032) (lf 127558247841886) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6376087639) (lf 3162395) (lf 1022431475763118118))) (node (node (node (lf 11879456911) (lf 108861181181966) (lf 11879456911) (lf 11879456911)) (lf 11953940561512800755778) (lf 132506789404841) (lf 3391859)) (node (node (lf 1269909) (lf 87971265249306) (lf 1269909) (lf 1269909)) (lf 8707854109071898132620) (lf 1974385) (lf 117659421818926)) (node (node (lf 7046766629) (lf 8560145030894435418160) (lf 7046766629) (lf 7046766629)) (lf 8191327264458147414166) (lf 136905775456473) (lf 1022407284896333838)) (node (lf 34638441930791) (lf 53332690018337) (lf 3424565) (lf 15235219512))))) (node (node (node (node (node (lf 286739) (lf 16845930564) (lf 286739) (lf 286739)) (lf 101717107957911) (lf 123710025212121) (lf 3277113)) (node (node (lf 11879587985) (lf 127552879132686) (lf 11879587985) (lf 11879587985)) (lf 125358017388738) (lf 132506789388457) (lf 3375481)) (node (node (lf 1319061) (lf 14765211674) (lf 1319061) (lf 1319061)) (lf 6376005647) (lf 13577312605488510992432) (lf 126455514972206)) (node (node (lf 11879653543) (lf 990906279042613296) (lf 11879653543) (lf 11879653543)) (lf 1777753) (lf 136905641107641) (lf 1022407285298987028))) (node (node (node (lf 1646737) (lf 16846094424) (lf 1646737) (lf 1646737)) (lf 11511308765289750265880) (lf 827491) (lf 3490125)) (node (node (lf 7748434236364146507923) (lf 7674638249566820237332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5436416069) (lf 1958125) (lf 117659421818926)) (node (node (lf 1319065) (lf 104464342564896) (lf 1319065) (lf 1319065)) (lf 132505178579089) (lf 203417570787410) (lf 8412724216084984234060)) (node (node (lf 1433647) (lf 14765457464) (lf 1433647) (lf 1433647)) (lf 1117012018962432152) (lf 140203773386943) (lf 1022431474957811738))) (node (node (node (lf 13624369291) (lf 6493974566855176880140) (lf 13624369291) (lf 13624369291)) (lf 12819292335) (lf 8707908163813707907236) (lf 3375457)) (node (node (lf 3825410071) (lf 7674539171474529533974) (lf 3825410071) (lf 3825410071)) (lf 630859) (lf 7584194661) (lf 126457528238156)) (node (node (lf 335909) (lf 107763145932836) (lf 335909) (lf 335909)) (lf 14698569875) (lf 9224480056518695862450) (lf 123159932829786)) (node (node (lf 105015105872015) (lf 8560226107782356140102) (lf 105015105872015) (lf 105015105872015)) (lf 15101305051) (lf 3195149) (lf 16845635616))) (node (node (node (lf 2214731791) (lf 87970459942926) (lf 2214731791) (lf 2214731791)) (lf 1597507) (lf 66527500755045) (lf 3391851)) (node (node (lf 14564139161) (lf 7674701301061115166742) (lf 14564139161) (lf 14564139161)) (lf 112713566560397) (lf 7449927727) (lf 136354877866086)) (node (node (lf 819750800968704162) (lf 104464745218086) (lf 819750800968704162) (lf 819750800968704162)) (lf 103367511432038939215151126) (lf 16712130743) (lf 1022408384273760268)) (node (lf 16174686377) (lf 140202833862875) (lf 3244321) (lf 1022418282294476848)))) (node (node (node (node (lf 1597579) (lf 1044959921408114758) (lf 1597579) (lf 1597579)) (lf 105015642841239) (lf 123710025179297) (lf 3440955)) (node (node (lf 1543675923) (lf 7969669061156398088212) (lf 1543675923) (lf 1543675923)) (lf 6912925767) (lf 136905372803241) (lf 3506553)) (node (node (lf 1220749) (lf 990882088712699936) (lf 1220749) (lf 1220749)) (lf 6510223437) (lf 132507191877809) (lf 9371864823832450269238)) (node (node (lf 12416524453) (lf 999920075367235632) (lf 12416524453) (lf 12416524453)) (lf 8120967257) (lf 1121531563521802424) (lf 15234924564))) (node (node (node (lf 109962438312080) (lf 16846143582) (lf 109962438312080) (lf 109962438312080)) (lf 136901614297241) (lf 1859779) (lf 3260753)) (node (node (lf 1252047977019793426) (lf 990893083023835156) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 7047159881) (lf 1941675) (lf 1425454)) (node (node (lf 1843361) (lf 8191291205416773091360) (lf 1843361) (lf 1843361)) (lf 1008921229187940496) (lf 2007251) (lf 139651667968076)) (node (node (lf 34637770711055) (lf 118760007204926) (lf 34637770711055) (lf 34637770711055)) (lf 1558297154224275530) (lf 1148555359906676926) (lf 1022407286104293408))) (node (node (node (lf 13758505101) (lf 7674638245168773726220) (lf 13758505101) (lf 13758505101)) (lf 139650796011694) (lf 57731273252903) (lf 3514795)) (node (node (lf 5972893717) (lf 990879889018322966) (lf 5972893717) (lf 5972893717)) (lf 14698520779) (lf 893029) (lf 1753174)) (node (node (lf 15302172834) (lf 14765293604) (lf 15302172834) (lf 15302172834)) (lf 5973254165) (lf 8121147495) (lf 139652607492186)) (node (node (lf 8781505959783715651726) (lf 118761215164496) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1826911) (lf 3260687) (lf 1022425978070679588))) (node (node (node (lf 3288473613) (lf 96766553096206) (lf 3288473613) (lf 3288473613)) (lf 14161584323) (lf 66528037642313) (lf 3285391)) (node (node (lf 14698111123) (lf 108861718052886) (lf 14698111123) (lf 14698111123)) (lf 121510062301325) (lf 16175194343) (lf 139654083887216)) (node (node (lf 1035927981531652258) (lf 118758396592166) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 122610110881991) (lf 16577781975) (lf 1022431474018287628)) (node (lf 12282388627) (lf 123160269373654) (lf 3309863) (lf 15235153968)))) (node (node (node (node (lf 106663500726410) (lf 1022439175163199568) (lf 106663500726410) (lf 106663500726410)) (lf 9076653869361651925142) (lf 123709890896033) (lf 3350935)) (node (node (lf 10403094675) (lf 6493974571253223391252) (lf 10403094675) (lf 10403094675)) (lf 1035945575462789314) (lf 9150666052579047833768) (lf 3359103)) (node (node (lf 990879889287708812) (lf 91270202834976) (lf 990879889287708812) (lf 990879889287708812)) (lf 7583965201) (lf 132506789224625) (lf 9150611981338590085174)) (node (node (lf 15637881001) (lf 7674701319752812838968) (lf 15637881001) (lf 15637881001)) (lf 123709622509721) (lf 2089211) (lf 1022418280549646358))) (node (node (node (lf 1812062219) (lf 7674485122781442850828) (lf 1812062219) (lf 1812062219)) (lf 2572350) (lf 13134568226422340206660) (lf 3490135)) (node (node (lf 100065759912082) (lf 990899680093700116) (lf 100065759912082) (lf 100065759912082)) (lf 15638012103) (lf 1958059) (lf 125356540198966)) (node (node (lf 11208532131) (lf 122056528871456) (lf 11208532131) (lf 11208532131)) (lf 8855446076609772716176) (lf 2023635) (lf 123159664394326)) (node (node (lf 97318524510375) (lf 7674737355146901635140) (lf 97318524510375) (lf 97318524510375)) (lf 122610245066907) (lf 3514795) (lf 1022424878290599968))) (node (node (node (lf 96216999387275) (lf 114358605185036) (lf 96216999387275) (lf 96216999387275)) (lf 12819308721) (lf 131407143297191) (lf 3457381)) (node (node (lf 10268893333) (lf 990883187553255446) (lf 10268893333) (lf 10268893333)) (lf 981896882577490058) (lf 15906676941) (lf 139652607492186)) (node (node (lf 10846928735012546469922) (lf 8560081975002093977638) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 52232775721031) (lf 8523800663) (lf 8855473106447699329120)) (node (node (lf 62125695688745) (lf 14765719640) (lf 62125695688745) (lf 62125695688745)) (lf 6510338135) (lf 3277079) (lf 15235055652))) (node (node (node (lf 5436219409) (lf 7674728318260832927758) (lf 5436219409) (lf 5436219409)) (lf 1613893) (lf 136904835916005) (lf 3457393)) (node (node (lf 10805797005) (lf 122055857782806) (lf 10805797005) (lf 10805797005)) (lf 8707854109071898132676) (lf 16040911023) (lf 100067235512366)) (node (node (lf 3825541159) (lf 990893084902883376) (lf 3825541159) (lf 3825541159)) (lf 122609976631447) (lf 66527500640313) (lf 15234859020)) (node (lf 20669988884) (lf 139652943790294) (lf 3457327) (lf 1022435875017654328)))) (node (node (node (node (lf 335897) (lf 124809335472216) (lf 335897) (lf 335897)) (lf 3825655849) (lf 1013431976714764448) (lf 3293511)) (node (node (lf 12013723795) (lf 87970862596116) (lf 12013723795) (lf 12013723795)) (lf 4899528773) (lf 909411) (lf 3473791)) (node (node (lf 158336117121048) (lf 990893083829141536) (lf 158336117121048) (lf 158336117121048)) (lf 123709085556937) (lf 1085498367919390896) (lf 139650191573046)) (node (node (lf 95668988559498) (lf 7674737348549831868472) (lf 95668988559498) (lf 95668988559498)) (lf 136904298930329) (lf 1720444884563640382) (lf 1044959918186889238))) (node (node (node (lf 10403045515) (lf 7674521151578461880332) (lf 10403045515) (lf 10403045515)) (lf 1564735) (lf 128108474179749) (lf 3440987)) (node (node (lf 117659959222418) (lf 1044956069761974292) (lf 117659959222418) (lf 117659959222418)) (lf 14564335817) (lf 2056363) (lf 1490998)) (node (node (lf 12013854883) (lf 96768029491236) (lf 12013854883) (lf 12013854883)) (lf 14698602707) (lf 2056371) (lf 9150621006130030886998)) (node (node (lf 97318524477583) (lf 8191291225207982391364) (lf 97318524477583) (lf 97318524477583)) (lf 9224371956933029609626) (lf 3227913) (lf 124809335013408))) (node (node (node (lf 11678122127) (lf 82472901722126) (lf 11678122127) (lf 11678122127)) (lf 1515681) (lf 9076843046387410583718) (lf 3457383)) (node (node (lf 12416393365) (lf 96767089967126) (lf 12416393365) (lf 12416393365)) (lf 12249124496039062568972) (lf 925807) (lf 139653010145376)) (node (node (lf 100617059360931) (lf 8560118003799113007142) (lf 100617059360931) (lf 100617059360931)) (lf 52232641470487) (lf 7986667575) (lf 139653278580836)) (node (lf 11879702697) (lf 69825364451415) (lf 3195163) (lf 1130525563401519142))) (node (node (node (lf 14026940559) (lf 8191291195521168441358) (lf 14026940559) (lf 14026940559)) (lf 125907840311491) (lf 136904835915977) (lf 3424627)) (node (node (lf 14832328853) (lf 7674638252865355120666) (lf 14832328853) (lf 14832328853)) (lf 8707854107422429315212) (lf 62129856913489) (lf 119858445107246)) (node (node (lf 3825606697) (lf 104465416306736) (lf 3825606697) (lf 3825606697)) (lf 9076798002144061571222) (lf 136905775456441) (lf 1022413881966198798)) (node (lf 34638441930775) (lf 53332689952801) (lf 3473717) (lf 16845832248))))))
set_option maxRecDepth 524288 in
private def p16357 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10b422e445b885a116a22cc42d08b1111e2158446889710ac225471589a61c52526c59914992a064b9850312d909ce14b842f04e6151a024c547014e12ec25c8049145d278e27184528c5b278c3164a7f80fe010a138c271052929f629685350b15010e021805a87c70f8c3674a7b8a92120c2c54a79899e05240d14a77884e10a43ae48738aaa155c3a0422f90e606ac4b3422d845e08b2221c54913de110a53ac3db0b2929b627584e30e0d29862b28a5986fa0dfc13982948b2b0f843a345938b2614a42ca40e98b0a160c0744a23884a19f61ce867c93f3037406d858e845b08b401749478852139c2ae815508a520360668a22900f14bc1b6858e8bf7109c32885fb087207d4231821d0b191fe621687f8900315843a245ff83ea068c2ff85f58cf217d23fcc4790ac61ce23f5c4790fc313bc28d462b8cf218aa3efc3df0b391f0612082368caf07d432b86790bfd17ce32a868d0be51e764fc852682e705cc3f0453d8a7a00823b9c27b128d1d1627885aa8e7313bc22d463b8c761a6432384028e6f15941ca858a8e6b13cc0f2851a8e6308ac2b3858c8e2b10ac38a465d8cba1a3431447158a92120c22146918cf2195a2dfc6850b7e00820dec1bd02d1174634885d08cfb0e7c017463d8d2a19f42934605823a17e63a285d48a7b298c2de45338bce0492295c08f015d0fc61e983e107ba1ce21f6c3e30e6107761eb873480bb296423c848f14c212cc38a851f100e14cc295858f096612fc2cb859914e2200429e805d048e07740e6816b002a004414a83f3101a084606e80b683bb069c299852b0b1e29c42cc859709fa15d403f81c7005e03041cd80e501ba0fc439b87f90fd61e743e087df02fe01cc10081dd044e18142fc405d8a6614ac2c785970b3229b4538863d042201fc01780c10736039439b807f0b32165c02e832f07da00c401c82d90fd61f043b980730096287608d85c7943a171a31eca710e121bfc381870707aa138c2aa85a30d361a5431e8a7386761f9616583ae842314cc295858f100208443f2878503561fc2108ca710b32165c29e853302da08440b4801507e60a54406c80d070a1cda406c5990b2e14f429983f3052a0e1440686cf051e1ba2538c39f14df0cac01748018a6614ac2c7880114db08fc536802f01ca0992536c23f01120992535c24304821c2238fc5550aba1c7a300c68d0c0119fe346867f0a4d18e6342863894cf178c2e5c6910b95299608e86390e8b1a142f347378b32165c39b874f07ba1d1238aca610e2a2992518c55509c60e041bf83cf0516168c518845094cb14cc295858f0466294a38aca59091e1c54530859714ca1d6c533859903d200bc1cd83ec94d3090438f4a678b2e16643a783d3105d29962cb87150b321d3c1ca8745105a101c1ee882e8e2b166438a83950e6e20bc203882c94c71a4c2e3473787c20f8c39947158b321c543a383db14c51c5652c858908f22984532875914a60e6c06e873707be155427181d30a7e14cc0f28703048a06c40a9815504321c52532c3d514c7298441785990b2e0fb41cd8a52810f0394043802e8def090c12286f694b312cc28d852b0a662962530c533096614ac2468519057e162a52fc089005d2976073858c904f171c34985d2900f297c2c4848d14ba097441684b30a3e044c4138791069e201c174828894bf12cc12e851a94bb14cc259852b14b7120c28d8a5984ba163252bc07f005d2956073802e94a707a40f3802e81ab031c06a836694a3165c2b484f50b5518d634686348c33022c01746158c32185232fc6790cbd293e1218236949b12e42a083c094970a3c2284a4980fa016a523c5e30bbb1a442ee4a458bd217062e080208c0b1a1430246098c8a1822521c33d06cd290626e859c947f13cc28f466b8cd6129251ec4f10b5128ee2b585a8946b0c44284464d946a130a2dbc6990c750e962db864c8743027405f4383874200ac1d2437d870614dc1be445588521152126c24d0b5528e60c5818508891996216843102d116e62dc86650949190e2db8642946f1a5431e4a3585a20b3400b4333866618f2519c46508a528c6514869c945f10bc2188016945b155c1f1859c8c4b19e43124a2b89ba167a514c68d0cb9199e33384a48363168c51481b08c4718ec34c86228bef19e42fb4a298bee19e434f4a2782ce13dc0b54a25812a02a2511c2270042181c2e0c66f0b8128860f785470142085a50fc26b0529287634985e494370cfc1de409b80da046a04cc09b0132151a4f0c57113c128661598330942f0dac1b88546942b037c0174457885a115c2614a1389ae135424a4a1184e20a4a4efc9df05320ac415982f6941f062401742b7856e00ba506c9390a0624c2505c42d0b2e15a42a34a09830a04dc0b54a07830e05b2502c5970ac22802501c31f005d280627c824b0b5527fe1188233005d27f6160802e8937126c4fdc527046e27e633f868d0c1d182e01183a28b6b1a6430543338b6a1a6a196c32d004e0cca4f5c427099e27aa4fbc42b088527d62ea86850b9927ce2b9854693e3166416783c093df0aec2c546978d2e191a4f6c69b0c1b1a5430649eb829210ea4f4c30f0805279e15e84968ccf1a5433349e586760eba34bc6990d2d278e2db86a093c310b427b816508c1277e138829a89270f5c163828f06151246248802d0925) (q (ReplayFast.packedGroup 6 0x1ea420087a68c770cec31d4b8d88021fda5c4c0c3011e02b20b9cb8902e61f523c5c0790f152bd6215843115e92e2e07083aa971305f40bc87c8970f01b403a876e970b0bcc1434b8390321004410478b807201623c4c78b08021e22592c5c702391d5e59285e28ea710ac218818e8ea31d4c3a8846b0ead1d4e23384690ea51ede21a87b6970303140574b7f8a6a1504216842f052a0e025bec831104a15dc3fe4b7b902a100440f4645885610bc14245bd8c8a16f25bcc825103a10043e2428385d20ae41414b7784021e4a5bac2bf163a0cd25b9c2b905090cde042833696e3123428c418f831e05322cdc43503e90fb62cd83f107d92dbe215842d005600a424a4b6d8582145c5b5c08b06692da607880ef002d2d9e25384af039d2d96044832e96c709ac1424b61831205aa512c0d714492d7e09b814a954f118455384588a2b112c0c889f68a1f145428784c287630cf41d84b5d884604c40998b59091a2d6e29082630b252d664ff802f091e164a5abc2cf07752d5627784790a312d4e2b3821696a32d442c9839d073e148e52985218a46129c2904b518656103419489ff0b252d3e26a83230a3119be214866e8c7718ec3f246758cea14125a6c33f06f51f7e2ab87de8a6716fc2994b4b8c2a1a8c2cf4a1b87ca286a5a4c1690429292e1f28a4a83ef17f432a867f03ee0d342bd46758caa19d25a3c47509de14625a2c4f114752d0e335866896831a443204b3f886e0b7459ec6270cb127be14482bd13dd2cee0c88150967318ac1854b378ae2151a59ac13702cd2cce1f2837a8ca7194c3444b3189ae0bdc17f89f7010a122c244802e954b0cfc560448189022a942304b2d965a037405c821106da083c2be4b2f891e00ba596c09f014215f62c1857d0a8d2cae05d8b298142027c2a34b27894e12d417d4ad5892a2b5424c4301860212b417c4b258ba202b2569c383075600a45698496964712bc26082fc9643144428584c28bb7185c2ed45b189ea16c24ecc40113b12c7e4c2830910dd2c7601183a8866f0bbc19b4b1b810a0cd258cc0ad000e055a58bc4a7096a0bf258ac50313b92c4e016802506692c46232827c961f162424b4b0d93260ffc4c54b0b854a16fa584c57109ee059422d421b85ca0bc42614213843614e41094b078cbe19a2578c07915e12c1621f82849607028c2a3420b8416081c2a34b018002012a2f0c09301da02bc2ea85e095ff00e403c805a95fb150c29a821895f7149457cc59f15ef27b411b4af5831a0532579c56704292bc601c805095df0cfc1bf4aed8692151a575c09301592ba6034806712312b9e03a806b10c10aae155881888e716f4322847295cb01ec02f4ae389d6168a56cc4cd15b12b8604e80b8836313ac0d84adf8586126221cc149087109362b684f904992b762a7867e95b707b40b44ad984f610ea559c54915652b5e2b085ac958f13e45634ad58ac61182569c56f08c10d9e1c5836695a313b43354a45948a046a567c0dd01792b360c4816c9597008c19b4ac981b202da563c24b0b612a8619c8aa0958b008c1d54ac389ae0a12560c2cf07920f02525c2cf14952afe240858c9567158c5594abd8a8e2aee1378280957315a427a85a8956f118c1458458956711dc22c845f094e13dc51c8ab302cd2ad609d814a956704dc2224ab184d60a4a557c4f50ad20ad41618458955b13d42b4846108b2062c24c4aab825a109223fc39d08fe162a554c931125a0c144334aa78316059a552c13f02cd2a8e097842295430e2c1b244438912110a54fc12f08492a7631e869a953709ec4034a99807e016254bc09d152b036c05b4a93807e0182548c4670d0b13343424807900e19e251bc69b146e19e2345c56500520e6c2c9868b0b1d2a3e01f8a48951b00fc02d4a8b89f22a262b085a883c7078c0ef802e950f13e451d4a85849616be27c85ae89270c3c2494a7180fe017a1c6c38d13b1292e1e283ba93cb06340a849e3832a1252403c3510c6618fa34cc013016d1a5604e80b68d270e3c2bc434386fa0dec1a180b68d1b0f9419f83ba8d17152424a468584f610da314c6290d0718d41b2468180fa017a33dc38b0af119e616489e48cef0ca453844438856110a337c55b1495124e27284928cdb10a44f146618a6e201a126c59704990906120823c886f109c21b445188521142229c42908a5194e34a86528b8b1a642e245ed8cde17b22e7c66f0b9d18be337862e8c9f1a14330461d8d0a18722f5c6850bd5175634285d48c6f193c31b46278c9e189a335c6790cd5198e33c86768cab1a3434545fd8d1a17f2319c68d0c65188634686548c2f185c31046458c8a198a2f7c6450bdd002634980088c371a4c30d45df8d26177a293c6830a4d19a634085268b8b19ec29344a58cda12922e1c669094900862e280208b7b170c01045bb8b7a00822d9c5bb004100262d9800895071a8c2d14a3389b610a45194439884e10e221dc427087520062cb88008e8b165c3a24739885a1ce251ec597147928ee2cb8a3a947310ac51c4a2d89d228b250dc599143528062cb8a008b5b165c2d645ab8b2e16aa2d7c5970b5d16a62cb85a88b63165c2d843bf8b320efa1dec59907790f0e2cc83c2877716641dd43c18b320f020a1c431028509d6217827488c310b4230444588561112224c42b0891117e216845e88bb) (ReplayFast.packedGroup 6 0x1bb437486af08d2251a343c6dd0d0e16dc6174687871e191c34383d3044531a634482210af5319e09086f2946b0fa45a24509899228d2202c3150a11088e2a985790af615dc202840300ea0ab41114225884e13341124c65896a0bfa112c4eb0cd5088e11282231489316e0398a44946f28dc2d1433398b60f841994c6388d219ba630c5d11701317e1ed89e898bb0f6c18a840298b713a41f085a296973154073841e89bb13745a54c59895a12d428d4c578ade13dc22d4c55883e2f6c2104c538646148222ec4ef08b9251e2148b07128d310e0f2824e987b013416882fc897f12fc0e74c238ade0dfa06bc0d7017516e66218c36868f13bc2dc40bf817e0e841a34a158326285257dc02303d507de0d08858824308841218c3d15f607da08fc11f003204821b4c4e506d116e626985b894f3055461144a5899e12922f9c5f314f131460e9821d04c9313e277857106c928fe0f28a3e95f309142758af8989b19fc31f83ae97df10a42718b428ca316d432841238bc6048a2dcc4750a3513b627682c70b7108a6114812704c92b461658ad096af0fbc2d64ab78bf202ca341c6830d390b4e1e48b5684ff15140f782d3078509d613f827485ab280c5f783ba81e303c416a83c286cb15441c583390c6a19541b28ab70cf5312e0c381ea989315b4124874483df07b40f74c47979212d461b4c43896a310a622c3bb020a0f0a621c33f07d60f0a620c5b5046d30fe46089d7069e270a22ac15508a91f961f08a728e7315c439c433386661f9261ec60f046d1b7e082810105f916562ca86de98770aec1d54c3986420a1261bc3eb147530d62b685aa98670ae4144449997be0b0c24c445989ea1162618c2bb051130be1e98a7295370cec54d4347868e2b021b3c33906cd30b616782fc985710a427282cb0cd52b762148adc981f0bf460782fe8c430ce43104bf5872a15945774bf380560cc20afc1ed17e6057c09c84b517e930a621a827c8a2b152428a4c278ac61162584c463161130960ab85ed0bad07de2a981f69847136c234854f08a53086533811c964b00d40368b24983f135c4fb450789be141a310c4290c4113fe13d84270592132434886250cd61a1427f82dc983b133c21b4c1b867e151a60cc3e51699305e00a827f0a2907be0f7801688bf15c422f4c1582ca085233dc5510cf5304e03a8604893300a424c46218ab619fa2e1c6210b85304627a856908b5196e15d8280857b196c079426f84de0af21b3c55106cd303e18f8284857b0af41404c0d802603ca605c0a501e530262b78738980f020c0284a3589be28d217ac6e90d7e055435742e785ce0bd42614c058b8a1942601c4a7096a0bda600c2bb05092ffe270850693cf14544f3828084db09b41404bfd878e286a158c54908ee2acc135c44508920ac413584d705012fee2a8838b0af52fe607080a897ef037405c4bf5839629240e849e78a2a00b415e814b0889196e00783488c6f0cec31e4527888a279c22543698abe10a4147865b0a4e080c31b83688a2b112c28a814a97e7066c0af814297e30f1c1deca0316d20ef41df834717df0b5400b4a03868a0b4c1dd4325864a280a5f6c5610b55292e19f8a4a94df0ca45374beb88ca251a32dc4290cb52b4e1618ad2965f12345974b318a922cc2518c4291461120629c8480969715645a546058126181259bc665166d2e56062811c95f7127c57d48078676201a345c02b0d152a9e27a8aa6961f03245ca4197832e2c3a23fc56308fd2ea615d83a6974703945d14b6581ae2ea25a3c41916c9037e06f80a88cdf13943374b3589a62d1a574c06b15d12b9e03b8ae68cdb1554336452b818614aa0dec187037906160c28b3480b301f402c4b6385622d8a5f4c2bb0c8916c62b485b097cf0acc138405d8956017250fc2b1143d2d2e1218b4b149d2a9e2b48aa697cb158451e4be3859e0f241df4be1890615243984bdf85860eaa52ac19314a92f760c6814a97b70afc1d34bd98a9211125ebca6317852ab6556849093fb06544fe4045808e01142614bd585b22ed25e9c08b032a145c0f54a5f80fe0cba06cc0d914bd2f4616382dc8cc314bc29b858e86f70df42b2866106f52f3e1598294979b165c27c85a90a6a130a58ec02716392f2e56182fc85f30be417e84d716c52f2619f83eb07752f1e2988216978b13bc22c4b0389a61112052c0a516052f0e019806500952c96592804a97830ad40174bbf80ea2ef60628a4497770b64025453d806a01c429e8bb08bb703941d5408185860202058c0b10bb60a42040c0e501012cde008816702d207bc59b4bb9857a0a125dbc2c3074d1d5e3ab811a976b09ac158828097670aec1d14bb180e20b6c0254609806a012a302c0c50c0a02ba2ecc6090bb12ebe24184d30a352eb659480b897570ad41494ba9812a02e25d3c191056d2e962b685ac97470afc20c83a8974304ec0f84b65857e2d9232dc63d0cb611525cfc03b007a130a5cec373172d2c1615e8b0496bf06145af4b9b8bce046a5ccc025005a01440078280972f03745704081810200ba5cac35d015d17be06e8373017105662f7815897270314049860501590dde1bb80a10171084604e82108c17009c3054b9180e614ca0ddc4d505fd016602081bb00b12ac61588ab093fb022c4fe4b8f806e01523d4c35d0f3d00fe01f8a2e8f4f))) (q (q (ReplayFast.packedGroup 6 0x1f3239fc171085610c43fd817b029a1f5201fc8050bda0a0c01f8c7300da203c1558532807f31cc40285ed05062e0c4058789007e1fdc402842b08621914016814d18f100fe63988050bda0a0c5c1806d0a6a14b42c8880f0a8210b420087f50aee060c3d3881910122c2c2e48389191a19143c0802d007e1f641c087dd0e7d206663f88048f4f31cc40285ed050601b421687a7143e00d4215842f161617245dd480b98e601b440788050bda0a0c215842f050e2d8c16c80ff0f4e00d402585c910322c2c4058401101120663e8818317191f3e21684310ea605cc3e7816b06ba08243ca47d1830605f43fa87530fa117b6402842b085e2ee44028c8b0bd91da6039806d0ed117b66398119084a31cc5bd84b1095229f436d85190bda20c2407c0d301a21fda3f9cc21171d1eae3d588190f3e1ea460947d98a6a150c216843102d205ac0e382168f5320843d4880e8f2f1f643cb87f297772eec1434c8f87b6165250fca1f101131ce4028c7319162072646c42b085e0a1c40a82d905e62f0c3b74c8b85721912644c42b085a145c4f14c8784122d82639cc730f893216215842f177131ce402830d0212043425c842b095210bc6394c7f885a287a63ac83118ea20721f6c3db07d91f6e15a87da97af2f5c2f2475780da18123a8c0c501261d5a303c5d118fd17b6215842d0ea1055e063820102ae089c2f68606982b10b42178c14872316f41c84665830e06fc3324b3f899a2cfa641c0650e65055e0bb820102ad073e0e88b77039d1dfe03380730efd124629a852d092216323cbc2030f2d2dde2168431030e05aa3dacb770f69320602a85cb18ff178c08d4b7796ee1ec23eec7dd10110abe63f87b885570aac15782ad10250aae1558820850710ac21782828fbb206422787dc98ff1ec422787c296c310b42188b609007200c21a87ce98fb10e4328823698f7062c0b44afd8b6a08dc11f82648333056c0cc47db885a10bc1ba82968f931f2421a87da8f6f14d42a1842d0862085c0de8afc8f5f1edc3d74ba783222e9c56ac2c315a92936218842f149931e60f987d28faf1f5c3f781a10eed1ff63eb87fd03e61e3a63bc42b085a2da60138025092929365b48a4c98eb140c3f74c7385fa0a1a01fc09d007d124629a842b085a14b4248818b0b1e31c6161849498df191c636c2bf066912de25784b70a3531ae1f485ac98d301b4633c0cb0235295e15f8a569853244442581a11239275e49a89d7080227424f9c98b1292068442b41f7929e07dc4c841ef83de27ca60dc4930cba19ba406c9d313960c14442473d89d21cf221dc479184d08862b981ed0a8d07e62a48477044107d634d860d0d3a17f434f85f50d22133c0a48439149e06960d181f5034a07e421d82a90302203260bc19303d530561598296981315542d14bf5867619fa5e8ca5102d1129621384a49667166460d41dd87e20772110c56909ea0c64110845a8cb3055435f446788ce19ba313c62705ed0f1616783c505ed189e08a82fa861f1334342827b0cb2189c1874aa189820bda54dc981086a24fa51cc551154119ae1e3868c8c7f0924528416382c63022319c2450d5d06960d2806f034506c612281b08b7b0e3c36e425784ae14821a9c52f0a522cca16fc4e9058e19ac308823685bb0b2419d84cd04f6109c51c86791536190431f86910c4a19ac319868505be0b74271835302fa0ab403880cf0b791e763ce8a4e97930f1c5b5c12f08411b9e23286e6968b0f241f74b1981160cc22dbc4650b6d2b6629885291829144e28984c2958b0dcc1c14a9f857e2daa548c1d50d5d299e2b0822b0492163c2038ad693d315244f44a5b890614824f4c4f10ac227a22dec5bd08e128e633c8b4115b127a62698a5a92df0114605482384922e923a1c3d90aae29023a0c22b0ace163a39ec54d0b3906de0c3813d036e059a2f5c5d50bd62c62399c03300a91c8e05e80b70aca2ca2349c11d0bf22e22347c58706da151a343c067172a299c5c7434f931a22ac1a789808ceb0aa4614465789ae305a324c3e517e910e62678438832f0b0c0cb418f8276063a31bc4cf0872052432b45a989aa146a2bdc4cd0ce9154e0488035019603b4523809a88b30afc19743198ad21162135c32305fa0c0458b82cd17722d3a111c02b0c6d08860c2826a82ab1a1c19c833b18ce088c2a985750d261b741c1838f13ae1ccc110857b0d1e0f241d28723063205541e789e882ab13c41c7855303f62ae454285a90e821bf4294864902aa1cf44b784d3147205b218cc723071e15d41c1874306320cb44e746938d0e0ce419d8c67044615d4097873307ce0f1c1108b4b134d1a1e11185750d262a441c188230aa61a1a548c69318ce154c34384291052208c2038ab90dd11a4e111838b0d9d1a2619183cb153d1a1e31e8c688447088c63383eb168a088c63383eb0aa630dc55c84b517920f1c36e86ed0d0e0c6426484db0dd11a1e1118c6707d60cfc16986ca8ceb09ec187465380460cba324c4671522194c3494647804e2b12187c30f17a118de011833089b7136c23486748a0b137c18a85048b6f136c282422398ce1b5419d8687146a1b741c78b45079e18dc25183af0c7e16dc32a8647044518de2a9838f0c6e19243448222928f1ba423486ec8d0f251c34346758cea1a4a4a3c553067615ac1f48ac71572) (ReplayFast.packedGroup 6 0x9ce1398473052d1c462ac85550aae1c4203ec07d005d1e5e03d807d04c91e560a0819f0f27002c0f8478d831600ba3a4c47313ce0a043a4471381a21c4a399c57b04f61cca3c4c9d913a51c0618887008f0f009c01681ea8f072404482850312151e064408c8310ad1dfe1ff83fd139d077e5eb8c6883972d7c0a881df03951df62328c7c8e9304ec22542af98fa08dc23186110c1e164c34885fd043a0aba1f8c183177d07761f881dc88e7004c00a81f086930d242be43ed805a00a41d141dd87da07743a444358d3a1ce2099c435055211ca098c13302621df4597839d0832148a3bec13302622d64597832916b51dee195832913fe164c28b826489cf2ce4320445589ce11520c4c1670312062c2c645eb80562b2a250c0710c11105e1ed8416893f128424f8c4c8b9b04dc1de4287885615242a34003819601cc2d9400182ea17ac2e680550002000c143477781c22eca251c0651842320a1eac24515c50ebe2ac85a10c860f5419d83af0942128c54e85a28b430f5435084e90b411dd62b184770ee315242c6473989c6302223ecb9f00a105760ae847d0e711dbe0ea8bfe8edb08043a841278256049c597476b8aca0e5453d4769810a0cc23b3c2b906611d96111841c8ec70cac555475381322fe239fc43f12211cee2b28c188e672cf44f546298ab60a3c27283dd05960cf4314830a85af05d40bf895a808f011c16b4721872a106a38dc24d17a1186615f86188d1f031c05642278aca1a3a0abc17702ad07761fc81dc84430c44113401b8ad6006a0dfc431044100760df801c85070fac141454f8ad631aa26dc54f09b509ae26a826a8e2f15545f7408785860654043471382fe2e420b9c07502e51b6e16d86708c9b14a429783808a1f19e45a08684841f083c2a3437994ca0e421bbc0db06ee082c05b80bd06f22ca223dca210c9906de26a843b0ff210b402e87eb16aa11ec0db8a110a1d1b5e23e87e08b2b323c2ca83d30dad1b361b086048d2f019c3f9469380da01d442b465d804e009424b45518aa2137c147846908a21974185421784262b6c10b467180da18222ecc2a7055a26ea113c2c709be0c2a059c1770402089c2ec80b28ccb00bc52a81950b19188e04589fd14aa1632269c4d309062f620dec217037a086230fc00f05a230f45b982fe88f71354277832108f614622fdc305139917ce436897d035e255a284c887136a06bc4b944ed899206b428484ed0ce117b608289908b6b08dc0a485b50bf5166e2bd8623185d006600c887710f20c0c43a459183e622aa21dc4ef087515de0f28247007114d62ac879c885f09ec0a48944882f317c34b873c855f166c4f542ab87b61cf214dc4270cfd0a0e2b58aee82b30a541c241098be610e2058c27b13d500e61158264803b01f4625401b849231aa00cc019137e0c144dc401986120c1c4db4007800e006408a80390f7d0066084800780721ddc03780070f6604343f44007882e0a0c14d8c150072007c13b842b085a0aac217800703f62ddc13187930f7a1f0c15787b906ba1cec57a87ae800f10bc3bb80650072001c33282630ef5001e217841705560a0c14d8c150072006400e801b003e14d413187bd0f620abc3dc826906ba0a44058861f000e056229ac42f0072098c3c9442f882e0a0c01c842f0f6e2ddc29a82ab0a5a164414d8c1515ea2df4215842d0e2e1c6c38985ed0f5110be3db8b770f6a10bc3d082010fc510be3db8b7704b61e5a14dc5350a820a6c1c04417882e1dda141c77700e220741418063057e10bc0728577066a176c25884a90a372cbc28d457784c210be01c87c485071ddc01c8283082e106420987be882f01c440e42838eee01c429a854105060e042bb881c85071ddc01c8283085e1b3436d86930f26105c3cd46db8f7a105c40f46cd803e09dc25c84a905fe105c3e2469380de019401c801f085610b4349877b0f661ee4155866506ba0abc390827b0e751a4e20b882a885f1ddc0388039003e09dc25c84a905f61eec3cc8813102a102c40b8359003e10ac366827b0d850a6e1598b7e850710b4217829a807300e4036828300ce1d8c3328767170e0aac3ba85770eda113c00f8af50eca10d4215842d0dc100e603380390f0517b600f82771006113c3e44577885a10bc5e740398072292414142ab85823222143cc2501590a0e3b48aff0efd08260c0818302fa08243f34173854217020a6c2a50b8100fe2f2811e803f20145f48805190a20142f6842b085e2e14143803f02e60aac143801f02fa00fc0b881810412006c643814c84131d4c3e5414d885a10c40b481a716c207ec332814d0f0e1d943ca877d0e6627d45c4414d885610c40a641738ea605ca00fc2ab050e00fc40285ed050631cc5c1878d0ea6007c00d8c7302e62d840fd82090d261e7a155c287007e20142f6828318e610ac3a98b6302e603fc5b08209055615dc5c187aa8aef1d4c0b98b610412006c0b8817d0fa21f3c3ca87a508021812155c82102fa1f4a143c825100a17b41418c7302322de440285ed050631cc215842f050e17b44028283055631cc06985bf0bce04946394287970a2e1a01fc8050bda10ac217873f007e0a1c5c28774850f20142f6873f007e14d4296859118e60a0c215842f050e0bcc3b8876f0ed615dc20083cb0db51cfe215843102e21cfc0c1817d029a)) (q (ReplayFast.packedGroup 6 0x13f4001817503e20fe42078407176e03841d382bb021e21d43c1825f14c600fa12fc25f0f6219c212fc85110ba140c42b41f180060e0a0dec24d101900ee01d8003080e0e0a0d5c71b042906862cb8a510ad2282c23081c7166e07c2054c0a9115500ee27e800303420e0c41a8027081e045c6038af103d6003401d8253049a13e40e88a5102d5068627e800302ea0e0c20781a10ad220dc01841a1804e13f408b8031106e294450082490df201420bac2bf081a055e2f583a88153231428188bc8073227c49081f31221000e001811309fa00e4206832c8107031442c80331105015648d88cf10ca245448f81ab02ad00e6001810f007200f63d886ca8073038432d8013015100c64e889910a06276a001c003073e0e74203840d081e0fe42b0803103a6045c041825d180e00bc3c4800f001a002c0b8819517322eac3328bf7182214c42a480cd037a094c08488150bb2233c3a889228063000c203840d081e00c44e8859700722644281882b165a276a01ccbed09621f742c382648063045c57f83f913a22b9c4c88501126a220c4838829118223d401b809117262e5430286870bc6157c19c85dd0cd22b4407640038c160fb42b084fd007a00c408683ef076613f4196860b0ac20454362800300be093427c8acf0b56071c03b82510d71000e01c83ef075a0fb403b860b0b2e05d40d080030b12097a001c561140201dc02a85970f06220401b83c10b0e08ac12889ff0a8e0a4c14e86d900050f0603b825f819a1c9a0d0c84f114e154c47f4189948e03b20bac05510ea2464424857d156a068201ccacf049200e202ac4fd085a10ac6388c74806313f430583ed0ac200c401eca0103d500c61f7825f09fa0cb430583ed0ac2280402f86c5022e0144007800d001600c401e8bab02962fdc1e0852f00aa16241328249031224c43e986b480ab158443a888106321cc42c687d302d609444ff829d0e92000e540805502ea172c5de800311191d264c488db0fd22ef212fc5610f3a0b0c12a825f0b1a16ac29784b507811c9e42b8033110109be4f7874904dd1be6007800d17562a9a2f9c6f90e4e2a6c2f9487784a22cec2c646b992621ad6478890512da1db44d146b18d621ae435a8c1b0d6521d6506891c8343068448647a989ae111460f87a905cd12ee5f484ba90db0c0400782d1179521ae40a86be90c707b409e8af290c3092414944bb895212e417b44af895212e417f41cf8976073a22bc31908ae2ac425740a78a86150405340d7812a035a362c3110d89207e2ec881f0a6520d60168834804f009c01183a6906f0b0c24b883580520e9a419ca030dc11f0e06e87c285272abc18c8c11052600540b3482598da0bea11ac0e704691f7606e87dc9043065403e40b386c202ca393c31506221c9a3eec59701722b3c2b68b2888af2abc22b40cd8fba033214cc2b50531115e2cb8c110632284422b41398272053a40fc2a9054a26da40ec0cb01a222b202ac055035606b44b14707925e218c184892a8dfb1bf438386290dfd1b8e57a818d156a151a079c00d01e501de37180769033271c14f89c0819b033444480c711311b1618a86c48fa305c40b687b68dc701cc3e840778fa201dc03788488dc3003c60641f1827e08340f8446b88d61b8c23486e08fe71fcc0bd81831299042635c86b708ca042240bc7b71489205640a899711ce08044b14815902a23840fe88d4902b07fc101895a902707fc101895c8ea307fc10189128dcf07fc3a8446b88d61b9a407c19f01e7004407944af895e2a82406c56d042d029e0538a2e9017075437c47f780ea03143fb45d980ea04742f385e90b7e05cc2ec480580ea1fda3e9c0730fa51e563ca854680d301a43e946078c0e2e023eec0cb0fb9200e0628ab7023501a603b80688ff7052c00a8292806700cc0ea8c80802f011400b47f7854e14ca3fac79301e51fce4a0817d13491e260c3802e8eff1dfc3c447e982fa05e449d407180e201d442547e794021a023eac0750fa9033606680cb0186232a3f1c07513151b6e48088510db62602156c12b06690a8615089d5054a2722150c2ad054227323e8c7d100da01d442747d1908e01c448c40658fa22184032884680d71f8c3f3807100d620ca3f3c84900ca218a3f1c06d00ea019c41b47e191e2217c18288ee8947031425147dd81a20314445407980f200ba3eccac70f151f5603388808fa72ba4573886a8fa301b40338834825304a4096802e8f9f1c442d14701895612f417e40cf8196033a37cc4fd062a1c0437c406980d2218a3e6c06900de20ca3e5c00b00a1033e06780c311991f2606280d3111d1f0e04e80ba8f7f179463447bd8a9227da3ddc73503ca2d9a2d9c5b30ba20e8c1aa852a8f730ad41ba80dd075114f60728bb2841f0a9c29e40b7841e02da3dbc7b70f7206040ba895e8f731edc4a8817912f11ede0bb818302fe255a3dac96102ea25ea10dc21b00a11ece0c381668c6f04246288636800306ac000420f86da083a137c26f0a8d1ec64e8885905b6270a3d7c80d060e0c0c43e47ab82f605fc49f477b8106305a33bc77b06520cac33b89ff03ce09923d4c13902951e9e0c180cd16151e960478b808f3f2db41cb89fc8f3b03941d1479b80522bea09dc42b08961454008813b15d91e663ca84c28f2700343c946d9827e05aa14bcc7d0db1) (ReplayFast.packedGroup 6 0xf0c2c18ad704b62d1c0e08047882a00c200cc00315ae094c0348117008e104c0018ab9073e0e741fc8a890962129c14c8ad7151615842cb84fd00ee09241288b2b0b1a09bc04b80cd0f1a017c00c87af0e0e19a416b8533053e240c4cf88ed0eda25a2023c00315ae094400183ed15722a2c56b85610b1a118c16183a301ba09240b6804680d3000c56b812f0ac21e741618068812f02345b48061001a145201bc2bf0601000e01b8003012e2fe2023c4fd065a1b1435888f112da08044d14037800604040018047006e009c5464047808e00dc00184fd027a04ec053840d0705029e41b856909ea10b42cb830102ea2ac405341758602135c21e8c2d12dd04ee01b8047027a13f409d840d16e904f61e58382827700dc023813d06022ac418c813a827b011c01b8003173a135c1c1883507f20f9c207840d080e115c5918b170602277c15d83a701ce05d4079813d02d609340b4413d84a604f20bac4fd0b5606f42948527141207443cd813d90ea1edc13940a785862ab2023c003008e0f9c37084fd006e05d432d84070079011e1c180378006040401b4045850e300201bc037073a101c20683e70ac2000c2cb80450b0e011c25d886d1815011e01b800307ce1b84203840d0279011601b8407081a0f9c0018045162e1b8409e4045814e15242968037080e10341f380030b2e13f43708c010602011c50284d9008a203c26140a78ac2163401b840f00062e740668407081a0f9c1fc84fd0dc22eac053842b000e124456a8171126a007c2998805053e2022053c03717da000c2b0858d07ce165c05280a70afa09243fa4037806e13f40d5c60b18d90506033806d107103e610088ee807f03e41324037800604040018037076a0fba01bc0370b2e13f416183a316de000c2b08583014a1e7401f80a70afa09242d38a0507da1fd41dc8141185a0be42408a12828313f40018561006e160c161879d07462dbc01f82490b2e0294053857d08e604f632d803c814f0edc15e403f940a16243cd82648003247443381cf11a2000448b4037806e04040014037940a00dc2b08003173a13f41f6860b153201ac1d4825f027a029c0d5803f0b0e050209ec3ed140a0ea40018b9d04be182c54c803700d604f40d5858704a60506066814083571584128858c827b15840f883ed140a0fbc1d48003173a097c0b6860b1532165c2d584a709621ef409e8587052504f61db858d0a8e063c12e89f3101617ca053cb570b560ed458b406984b2163201bc0f90007000c01b840d080e01a405385a5027a165c25d81730b2e12ec1ce8099021e06aa173c5d90a66207c40c42738542154c3ea8532839f24844688201122d06ae1808197850a004c5fc41738b061d4a04cc5490131029e01b8069080e103400180a70279059e5d48300827b03841d382bb021e0c02053c407081a2fb4040c10f162d01a60b38003006e101c20780a715fe10341fc859709fa02042d285a7049609241298251159e01a4066883502820b0c41b8adf09ae04f45088ab10c4d04f62308185027a06ac49a8173032b268c45e81f3129105ce0b982a713221c4c4d34173937a0c1443d4141875221d414c816d0542205a040c1670006013c01b80a7081a0204528829915fe165c27e8835106e07ac12684f91402073c29487a9027711ac44385fb13a9020601b8a510532059c57f840d081e0fe427e806904ca065c150887501520204065853303ae0b9a040c78310ea02a406586971102020443740a782ce00dc2078003073a0e7c02780a70bde2b3c4ff809f049209943c48af282131b443be86d2814f00dc0b38aff0006013c203840f009a28141cf839d0ac210341f383f90b2e13f408485a70492094c1288069019a00c42c180a70f1a050413986b908c206ac09d8877092a00e42f581710bd220140b989bc8277135c32b813a821328141cf839d09fa2fb452884a70a06074c3c481eb0ef606540c6821308922f6408483c10765140e4ff826485cf21bc4c28305131506ae5f482e682cf00dc203840f022d00de27e860b18da00da09ec13d02cd00de1c185610c16000c01b89ff05762d1460182510b5502062818886806f13f41c18a050c160fb42e3800303d615843c58081021e099412481ab0d6a0fbc1d68ac10a5e16341618463047e13f401b83130d0e11dc18a82968d0f03340348a13092a05b4313843f0bd6179c34385be81030fb41c180810216163429789f107dd1ad616783ee8b8f000c1a283ee8693046c2e38670868b0f244f88301185a0d1415d8ac28283067c00a801102820d22343c7ab0f6919a647f8953123225d43b688da84e72f0413989ff157d199603987cc8bd7033408d80388aa7031406888e48a0323e446f850311e111a62538c6480d31f4c0344449927a22940f989608783080c100899a876723ac46c81fd11c90ea64308a5083131b1401bc931120a23c444087d5018a024c01b818902350a4e362886a84bf08ac12481bc835715842f78acf0022027c1158249035502662c6809901bd07c615d82890746152452e41c18f3a0b0c0a5c3cd006100fe12581ea80770704340400389fa000c0ba803b01c200fc0e98383106a009c1d38407155e0b0c15d8b65021e07ac126825304ba28045fc85290022052c0b58449021207c44798813136107c63d886c908d21b1a01fc03b01c2)))) (q (q (q (ReplayFast.packedGroup 6 0x59e014811309fa0e640ba833702cd06ae2f185e50ba2298c58080ae82eb041c03987e282cf0d540b3884101f221120b3c16706aa03e4062811b0bc61744295889482cf13f4464814b0692055e16c832c820f21d41aa87830a0203e606280930c0d03d607a852a81ef033403b8097023503d64138608812f178c2f285d114c6025c33888c70a56224a04bc843107e024c5c0408381e209fa01ec53f0f3100c61ed86c0805320ac04b80310586176c01e8029021e0404018809706aa2f7c0738166807b00a401882c302ad00a627e80970062020c63782c317be126401480e101ba125c08b856f01ea03e401e40838062025c1b9864717be038408b8a8d010503d63808b1702e900c601881ef012f0e641cd809701ea16241328107025600bc0c881aa81eb03dc018409784aa094407b856506aa00c4416893501ea160c5968753012e178c2e888c10a5623d20fbcaff00b6045c0058bf883e315ac2cb80dd016d07be27e8c6e816f2ca405b404d809a187a0e8c4cb0edd073e06587c883830b3413a41b9872a1cea09ec2bf0c4503de1cc84fd01ee0cb458d813c8357269c46081f3129d029608b8a17014a1fd207bc82d09fa01fc1cc8b1b01ee06e40d58082837313f407b807f07322c6c13281b9165a020a0dcc4fd07322c6c58985650b1a15240a881f68357161c1cd8227040e1c8a0cbc93f0b2225ea0bdc39b0e460db40f7417389fa01fa041c0450105059e49a88c1120e00c407a806901222f7c08d80dd0bc6318447a415789fa2c6a07ac07300ea261a063c0450f461ffc3f880c701e904f65f484ae824b1524245858c821706440a1410998022d8c1a0838481f32aec5da838481ef0afc15640f58ef21f1c0198784810724d4041899081672c7c4c940a788ee195c14a407f80fe31b204cc1ff1005025e633811b01a222ba02ac52b0bae173c0ea8c82808f07fc0fe88d68077262c1818984804f274c58a8992802701d4033887e80071e5410d40018026000407083830006009c0898c54804f004c023401985d61d9a009c0270002043c0008113000203f40008003151212c425a84a70ac2165c00982fd08d20afc0b98099032d004e00c8003151212c400085970ac212d41df8b6515162b5c2ba8ab905320e1c0b9809717f21084124825100220c340b7801303aa1bf200cc00101ea000c54484b509fa0efc02a8b47025e0702009c8dd1236260c4c7897712aa031405940018002045405380010026006400184fd0076042421082e505e203e407b4109814e0e0a07cc5af03722f3207bc79b18a900ee0018013014e006427e813b0075009e0018026814f000c009802784a62b5a009c4fd004e004c09e81250002000c55c829915fe04d2009c0010202000c55c83870032009c00980a7061a2a145f180f70df9029e001803b88420e0a009c0030002009c00c801309fa00ec15f83308077000457f800315720a6400c84210d8a03e2013c0010202000c56b838700022ae4053830d057e021427e8331004e0cd4175839f151212d411f8a8b17c62cc4084803b01ef07544c840a7800600042b087d915720a6409a402785de029a00cc0030032096c56b80468033011c000800309fa2a2400c84a7096a009c085812f0a7a0bda013c00100062a2427e8019025e03dc25a810b077e070200cc2bf08322c6a009cb1d010a1082000c00101ba004c0138bdb074e0aec09e83008003004c013813d0006009c54280130706059c0bd8ab9053231540608b4b07f220d427e88370f36055c124816d0f6e01140008533023e179c00c8995110e00cc42e416781ca2e8c0b3417b94e2108201dc6ab0c521a9a013c00315720a6401384fd027600ec09a4047825e0e0a013c00315720a64542801309fa0e0c013805f008e05ec092813482f731545f98420808f000c009838309fa2ae441b8ba3008d0066585846f1342006435e4157974a08d4132413b857e2c6201dc03b0b5e1a0209ac7af01f1049615f841302ad03e64e489d306122202032c17b02ee24f200cc0f912d5004e0018ad704a6000c27e8a890032015454580131526017c09281168027000c00c84fd151201540328ad704a212d4253856100260ba40d58117073e20cc60781350a9211142458324802713f40018a89003201540228ab90532019456b801304a209245458b17020a0f2c1f6816d0f5e1ae209acc01160a1dc2092c3cb0c15019625a84a708d20bec20981aa808b199403240138ac2165c06e80b90026028404f804480ab12d425380550c1614f44124055882a106458b401980062b5c1298019020a0152053c413065901560018ad700322e5c55c829915162a4c12480a71066196c12880cd1512129c55c8a8b0aea13f40e883f9073a1084198802500c605b409d84950a2a04d402a81250bc6174404181ce827707441fc80cd0275074627e832d0079073e4548983131e23741b0852a8107020c47a414b81960314448413b8f6e000429980fb138a0a7c4e640fb85520a944de40a7814e0b0c097879c814f000c5a38019151212d456b856104b21634297812f01f60eec0a5401980062b5c129801880d3032c06888b0803301a400c85491862000c54484b50a5e0f0c2c1858715720a6456b8a8b012e0fe41248acf019a045c209807710ea1f44173409789fa0cb40a5406980062a2425a80190a5e) (ReplayFast.packedGroup 6 0x190c617402183ea1ce200ec4d50fd61d3c3ad876109ca27fc01782cb185e049432184a50ebd002e3768007800e002c12e8af50ffa044c415401388b60562005c013000e094c130825d004213f4014879715e2016400e8a49151e1a04021800b03862fe402b8599067e0104261837306e20dbc26c82130f260a1c56982a10d8a00ca02bc3cd03ed010619f8c44806725b4020817913a900a6009800704a6098412e802106aa00cc1b98073005100ce36289a3126226b447887d5013100a636289a3126226b44e9881b110203443ea811b0b2a178c2f2833f01e2172c5318c070f02215c2768bc28027001c129801300d609743cb802109fa007402b802d05860aec1cc81eb18ae00a40e18aff00660d142ca805a80d715ac3f340578026001c16c826100420d54547868115fe078c06080e101ba1b7418a8931012e1a4c08d4041926220743498a448053040408283008027001c129801306e200a42d584b5094e165c1b7837306d6098412e802106aa189c02b806b0082044c0404041819a01040ca406b896a129c36f40578dc611044f2404195520c5418b8057024500a6009837306d60b64003826104ba00841aa83f307922b0408080fd00d60334020811b1269004e003825300e600840148061002501ce2b585ac80c30cfc1694013800e0984129825d06aa165449b89b311ee26a40098098805300841ba8134804f15941cd813c804313f454f8006803f189c1e640078052009c086801f020a001c1aa87ad0f8a03e43d0401f804e018463a8029021a13f400f8be906aa1f6c089832d05b21fbc41887c50f1e2044039820901f6032c010406189fa00a40138b6f058631dc3c6842b09622e9c08a87d6804f00a40868026807708bc0d481ad10d1009e0148105004d00ce25584bd05f5009e014811500c2009c0198bdf01ce099427e82c301ba0304323802917160d5401d83cd075a0cfc0c4804300be31140e381c906de2b4a01dc2d90075018601981ee80af052c2e887e1015e14ac0498894808b17e43d240418bc617942e88a6300822f0c0d5885e808320f42958840807701dc01d807f0236178c2f285d114c6010444881ab1079010629588c909422102019c029020a009c2c1804100520dcc1b6803307360f342b285991666020c3914041806613f41968029006604541aa86c5007701dc478893101f22412019c029007613f401382c3066e0b642c18565022604141e4805700760184020802709fa0b0c01483c9020a044c17182ed066e0b641cd8a570b12031c066804509fa0b0c24a858306aa01fc019836f142e0fcc52884f515aa130c09f820d038a2a9a019cab90b2a00ca030c03b09fa2c4a02ac061011900ee16c80270b0615940148113022a04141e48057004e00ec02082c30052045403b810502260b641cd835500fe0154083407f913e212c47e80f511a1015616184fd092a00a41e48105022a044c2c185890aca01541b5836f07e613d40d0405585b20424593807e8077009c014811501520dcc2b2858300760f24082811305b20152054c027005216240c881130072009c0c580290226162408a8077020a1ae406681710082118c1328a45047e0c6c14b40a787a618ea020c02705b2160c2b280290226045408283c90082015e1b9803b00ab165407b89368083009c245839b0082295c014811502260d5402b891d113e212c468805510cd015e013848b0736010452b858900520454063858309ae0ba42258057156a285a02bc029022a009c245839b0082295c2c48113019a0f240198595150e015c54880b280af160c16180a6806701144c9885b00662212020c0290792041408a811309ae009c23b848b0b0616241cd8565058613f4054836d06e60dd401781c1011a00ec0208595105d01061b6839b0aca02dc391817b037e015c02084fb08f500ee1b9803a81ef230c42d818f121102a6245858907360b0c07b80a9020f023401740f7819a24c448e889f1242212c47e817f041e24a40f9873e8153135c16c80a9164e0bec16880610b12159403f83f3049616aa03fc35501ee28ec03f8595132502a62c4843f032e065403fc313019a076a01dc1f10b59009e01d81ef0052043408a8029007601fc08980a906e6009c3dc887500ee032c43a86dd07fe262c0b389d480ff00a408a8029020a043403b810680df251c378405b870e191c36e804300be016c18a8403033a192c2618663098a135c2358504807700a4086806f06e60dd401d807f126e24b4184886680ff05cc43a40218b76008430d8617030100ee27e803b065a13f41cc802900760cdc037837506e605d403f80b282eb044c174837502ea23144e689c501960a7c0edc1db18b5063e3388a630f7d05d617682e90f7a044c16c810502e906061348b11052105d61ba8175019601a444a8791107a22e445d82270ce209a40c785c91146187433a417583020dd407d8c5a807701bc1b9802706ea00a4089803a82cf0a840b3403b822a0a8405480cb00ee05d40b3803a82eb275418189cc82cf0604522415788da09f2037c029020a01ba061c2f3176901be014811307360e641aa816711a213f443a833700de211c47d88970a56174c53181fd02ae1822037c8fd109601bc425889f127214ac06181810ba6175c2d9814d14c60aa4496860917aa24a20b3c4fd02ea059c0fec06318d9)) (q (ReplayFast.packedGroup 6 0x5e00b804f0d95005e0d086d50aea11e4246848f08c61dac51a8395009e017427e8129027203643b18425079e27fc288850b025602dc11f815d002e032414a8015013e15dc02d4139891e123409481a10daa11e4231876b146a0e540278037030215dc1f086330cf2190434881390c861a840bd4017944a005c08b405b8a1e1d7c3ae871f00b505ee39c817a81b30e54246848f08f21c8420f80d914c106862468479037209c4335404f8d1206ac0d0848f009e19f20d5c1a109060f2c13541a98796288a0d0c13118a60c8c1e58425073e0e74529419d8b26098c2124137941204dc5138c26833702c420f419793f205820c8c0b10839029e18a80a6831f155c3ef83df067a1a0a0bfc393072e294a09ac4070035048e2988214816305cc00d803717ca10241e383cb17ca0f3c4f4880102fe118c36a86cb0a1e1b9201bc0370de5016e51b84e305ba1d7201bc0370d7e006c1e383cb026a1b2c2ac80b101660cec2ac86e504f6016a058c24f004e04ac5ae83cf024619e451b864109d61a44058870482d700540b5418984a204aa091c76b07ed036e02e856514b2063c06d859306f62f9c091417f84ae2d4200dc01b026b0f1c36a401b82fe06441e383cb0312006c411863f026906260c481918dda0f2c0c886cf0d96065c0b94135879e04d20cbc4c9140a0f745398641185613fc37481f90dc906461f4856b1572108c111818f86860acc5e7869914b10626502822b030e18fc1248a6704ca15243c389e282ff0f1c36a83cb0de61b2c0c480f50ace08ac0c3858f08c615240bf86e483130cec35f855904860cca0c3c22b0b25060639785670456164c2c784630a921d7c0bfc2c904f6143c59f83cf061a2a8a0bdc50f0ebd05d63ab885082e71964378413d867e0ca42b98b4d06fe0a5405a813c82cf027434a8a950d15048e0918b208213048c08440178246005a0b0c12317590576091847c82b3048c1bb41558246082a0a7c1231665052e0918722827f048c261413d82ba29ba07ac6f10fca190c1f080f4826b1b5437486ed026a1b3c37882cb0aa104d609a86ec82731a143ae413586221b2a05bc531016d04ce1ec838c825704c433b40f78aae03da030c4f700c101f6170807c81a7034c1bc41258272072a091c82b0226048c57a825d0ff9048e08a842b0862053c3eb4003872a000a090c0030745046e4d68401135d04262868512820f0ecc0ff8106817b259c1e088ea8173135461640979872025a003c0070001027e12781690ae60862008c0b9017a004404f8b48820f080c4b040cf86f60adc2c9403b807625fc4ac81af10dd03262b286610701011e409804711c5020e0e780cf0106032444440fb87360e6401740f981ce0e8a07bc55b0abe1c7207ac6a10e7901860cd8060804f1bdc01340ef851e28e2063c5490b15030619c8368816f14e42c740b389e607945d740a989c6114c052c339160d02662af867e804309140108236812f0b3c0dd408d895a12d428c40898a721632041c1cf019e226a040c91f113a07cc487403f807e1ab203bc0810efe01da040c77f126501fe2438485005d01f615c826c80ef24dc1fd893080e7024c587406b848a08f2020c0410ddd018e2b3821680830104375406182c2073201bc0370de1016e2138c0513d501661c7841680af14bc29b858a80ab0c9c190802e809300ac329404382fa04ca020c1210d7500fe0aa86a4807b12b425a851e806f048435f402794d21c2200fc24914a206f4109818704c900764e589dd089e25c200bc0f30dc2027400b400f85860afc290400b857600da001c0031056002c00184b1097215042a1853b095214b41cd85650732044c0828115003a010400783730092297c00f88210a3d007e52f851d0d02078403e401d80160e640018645096212e4254852d07360f3400f8327004e146a007c3c91499000e005800307360e645294003803a000c00584f1175e30dc36e86d50d96166c3724003803a001c00186ed09e216a2001ca050b2e0e6c2b283990b061d4c37684f1147a1d1462484d5001e30dc1b58a1704aa0c9c3c9803d00060b8c052402193da0f5200ec39b07320074005852114b6118c0078127004214842c48265047e0e641cd8583001e11e452d8a770aca00fc26882de807f1cac019c4cf0b6900863ad872f061e1d7a007ca5b0a42135428f8a3f096a189c59782850256013c0078054803b007422c8033003a0cb402e85650732009403180890042054401f80430e521d5427482c709a209ec21385c313d5010e61880430e560f6c02b823f04860994115871880af13a4268823705be18542928a82808705243b9857503ea0f6c021823f04860994115870c8087133c2b285b50e72160c3968c5908760dbc020403f98620f3453a86e506aa109c0a4842f121e252c39283730676234c29a880280670074196805d0aca0e64197875b0e5e009401087330ebd008626985490e2a2ad455e401d873615941cc800b09aa017419387eb003a0cfc03083c9059e2b041e780eb020203bc17f8277006627fc01f8021047e08e430886150d221a8c39c89eb0eb900ce269828717c22e82010c9ff005e08ec09286110ebe1a444f5401d89aa00743f58a75165e1cd401087470eb21c0c165833b0aaa091424d8716804327fc2ba858d0a9218cc019874b00421d32019c5a10053) (ReplayFast.packedGroup 6 0x146032809f12c1011e2988088806b094c13081e90022079c12e803703ca009c02186dd006a018c38a8151128622d40f9899a8087044c00540318b3202b2015c0970171003607d80ce8017016c12e8017002207a4005800d01ba00ac3e580ba801b07a40f28011002e002c00687f904ba098412981e7006e011c36e86b30d4a1b0401880f7004100ae26a81e714a6031415d8c0316e100363d98a07001a06dc028400b80ee016c130801104ba005c0f284fd0aea045c3e1800b005602bc5af8a0709a611340db84790512033402180b500da020205ac84d03e6214a036c7f318d201b44d281f3129901b62f3864f08e20aa44ce81f31289010e44e883b114222dc45f806d008502be02d807704ba098400b8011022e1f0c12980470d7d018e0158281186200545ee84d28017005c02d801100ee098408b87c304a607a40f3825d006e079452980c517820aec005843b00c501de129805b04c207a40f3801104ba00dc00b81e501ae03843bb809b018a2f04046843b021e06ec031ca07008e1ec4385870f0dea1c4401083d90d85016e13081e903ce004412e80370b26145c4eb86dc806f19f401b805b0b25005e12e826100c607a400881e701f607942c985170b26118c2b28a7b002e1b7401a8a6b0c6e1ada031cc430023094c11582610ace2f8402e81e703ca07a40088b2f0a2e11e403189f9016a03740648c7b10c60424162807703522d7451183c7079e1bcc3198a6d10e603442d18a370d3e1bfc112874a80ef0fd403b86dc802308ac2b381e703ca07a43988593015e03740018bc108760042068c0210df5032e14384ab088503164fe86190b2502f608380bc808f011c0624087810e27f420d40c98a52048a062c965008e23a410089988187006c20f409d88ee0272056c33f015a2d32057c529178d02b60ac8380813b1524398847f0eea1cdc1588ab304621fea04dc1e9165d025626385b681230754002407989be101203ac55d08a901ce54886ec80cf00144f28910806b046c493402d87d60002004c09d159100164c88005021a2472002c991001201e4039898d000a214401a80e1144a237c016897b00ce02bc1d1406780e6263414e82bf0586262c1f88994805b01cc4c68035144a237c0498851012a0014061802d053a0afc16182b50136262c4ca80ad17022efc0be817903f60d5449f8959026e0e0a01ac03510a2019c0758073131a025403a88df0122030c15f898b143a1b6a061c073131a001405780f8812325ec4558851012a019c03a88df006a260450e860904f22e6c04885d50b7e087c0564075915600d4039898d000a1fc406e80c300ea25ec090806701d601cc4c682bf05860ad44c58995130a1b6c3d385c8818701cc4c680dd000a1b741d58ac5057e2c3203ac0dd0b02161c0cb814b06da055201ac85100e6263400282bb006a237c06e8121187500d6039898d057609dc0338095000a00d41c183ab06aa039c06186e712f500d60498073131a0aec13b8067012a001405783ed01f225ec37380c3006a02b403a81fb12b2287430482d918620a043ba816a806b024c01a85d30ba2298c2ef85e30c1203b408e83d1100d030e01a85e106760d446208630815f024c04a8355015e026e2e885e3013501ce0398005011f16f4378407380e601e608a899080e721442f6890100e6264408980790802262c1c38005069e0ba4619832d14f627a42b283f480f322ac048803500da01cc1e78387012a00143f6811d164a01e41a685e30bce13444c285dd0c720a8c076839105920d6c24f8b4280e701cc1aa899306b2237c5b28357130a0ff41c3808f10a201e42f68900811f264c039835506ae26141ac88df16ca0e1c1a780c3132101ce4c983fd000a01cc4c282a300ce034a039c99307fa26440048387022601e4428834f00e62ed203cc095164a0b645da834e80eb08040628aea80e70bcc088834e80970b043c6400593220014065404583060532002c005001304144804005800a237c0048a251155002604a83f90012011408a8850808b046459284d1034617fc2f8821d15f90026048809507960fe40a38145022a21440368035164a04742f2853300120a7413c826705022602002c12f132200144c58413131a10244c98359123a0fe402280ff022205d44804005800a26440888851000a04bc48e8075018a26441fc811d0bc617942e88a63011e2ec4025898105b22ed44c2807313261b3403c4073932203fc203890100e62632047c991006a01e607f8900800b04bc48e8075132203141fc87ed1156023c03c8851023a178c2f285e90ba2298c30d862f17022e2419c81fb0abe18f42e286730c6202c41c38351054e0b6c3fb8bb1063a001426581570a0d01e6097891d00ea26441fc87ed01922634203899301b218143668b9306be0d8c4c282b50b8a18c41a887f702e2087c4bd80e700f2034206cc0d913210326097891d13220fe406480d982062402064c38700ea18141aa835d01920d3a068c30710dd011608f80451155032e097891c81932ac44c2406780da019c4288aff10dd025606880c5019625ec46f88ab012a037a04fc17702f226aa02dc5170849005e1ca80170b26016c0c4852080b7016c1ca80170b26064c0c38233016229bc0ce405b872a005c2c98263072a005c2c980e30a4212dc194832b0822283c3fc822d01b5))) (q (q (ReplayFast.packedGroup 6 0x152437280570022001c37480010de6193451882b308ca1bb40058520803b0f6431084348037004424480268023004435f87410a92009a008c0070dd2004400e86cf00021bcc2c98463003e006c39c401f80020f8c379401d8b26118c00086f3000e1ba427185550aca163c2a486e50b3e1a7c3488438802307ec00086f3000e1ba4271855508520044231857f0b0a007400f869f0d3a197c228828b00622fd436a401f8466000437980070dd2138c2aa8a2b0b461bb41e7805d0296298200ec46300021bcc00386e909c61b3c00d83e30f9d006e34f865f0cdd004600086f3000e1ba42aa80270a92162c2b286cf00221bb451586210d3900464ff8233000e1ba400086f3006a148c36e832707b21b2c39c862d0925001e00086f30ac6001c2c581870a921afc3728243055d001e23b86e500021bcc003822b0e820abc11f8ad90c6500262ab8a9d0e85001e23b86e508f21bb4263846300021bcc35f8559048628ac34f869d0d421a4414d83a5086e0ce419d834b0d9e1b540048c5d0db9000601c8663003e1abc00886ed03a2004437680010dba0c54003801b049200e4331862b003e1abc270846300de0c642d8828b079e0c2c24e807300f1001e00d824900021b7401c866300221bb452886e9000e1d0418a8549012a1b9200dc0390cbe17dc00886ed003e1abc27086bf003600a437482f50aba29e45f5845300ea1bc437284630516158456b85490b1a08fc56681b506120072014cab9003700ec00d86bf00021b7401c865f00221bb400f86af09c21ba417a855d14f22fac22986f10dca118c0148387005a029c36a403b8022007c1298068807300e436e80018022007c03980008073004437683150072184403383cf007601241eb86ce80930044376833f05a61b2c264824915ae16c437884db0dd100ee00f86af0d7e090407583d70b721b3a01cc0390daa1904617403987f2192c201808f070e00441c486cf05060fac41185b91572059a00fc24d003d00de58486e880230044024401f8496007a012c47502c5008e05b82c3008d006e27a801a800b109c02f4001800a094c000824d003f13e400dcbed02e500660f182648003000440084f1186a05ca000c6ed025e01b4011854f00022944061801b084a006408b808b0f0e2d9450a801f140e02f435f4023825e008a00cc54f000200dc025854f0002021400c810f187d008e528854f0002006c21280c300c20f9c07984df061a03ac01180250072007c1d04025804a022c0b4803a8073153c00080fd0106030c1f3801b00c2040452884df084a0c34075802301e60fe400f816f00da07ac5e98bdd04ba05c42c9850900721bc423781410a65008e35386ab00a21aa200fc023003e097403640238a9e00042b6801b084a165c011806d04ba1e1c3cd878901920582036c0910d5d01a60398004806f04bc01b40418026091c020403f807e004a033c3d30da90136097804c80cb156457c406380261a34501803f007a31642a5813d06560e5c03f406194e22b94212405581ba015202fc3390131008e011808500bd0156567856702c100f6210841b007a02340728086807f286c1f2803f00a9017e5708b65022d016e36a83e10de5012e205813480830f9419f866b17e203c40af403f8a8a07b405182d480270f941e38a1b00b60f1c1f28bf1001219245e48c4700820ca4195868d096a130425683e514060cfc031839714de00fc00985390dae2f3c1c2403f896a13040098c590096042a009c79f0f1206340098539028500261f283c716d6002427e83e5149600fc096841914320df201fc66b14fe0f9400483c700fa12d426084ad14062fc432484fd14960fe402f839302761da4198800500c2075401f406189fa069c0e680610b9a1974223846b1852217444384a311f1018e1f28a03067e308c1be8bcf0835017e1f2833f18460df45e78190801313f41e383e51496286c00482110eca1a5202dc0090422066a02ac573029d0146165828f07ba139c1d8404f896612fa026c0b1084900d601a8592809331240b940438016099201bc01b084900d60988189084a005c058402b83ae07642e040298ac2031a013c2af0dc9005e00b84f30aee091c5f0800b045608a409381250a42061c3dd819914ad005e5f0801103f615d43798633046e184430786910bea1b942fe84cf0292069463e40118022049c278800b0b5200444008259001614845a38592802b18942bd401198921afc2b08a3d0022005c4f48a0500160054231802716a2164c0078120804f09444004017802231244f48a05002e005435f4017801608cc2b08a3d0022118c2908b510091005637286cb0d5e1a1432887c08023002c27884d50a3e16a42b0848f00aa013c51e8801047e27a400883eb07361b7411b80150052184a00ac2af0e95004600584f10b52123c26a851f13d2158402a804f00ba28f45028c490d6a0fbc09f83c9017e01340cf80150056043c0748801047e27a42b080330dc9002e00582531001002e0f3826103d20794008825d006e005c005803505b20fd4127805f022a044c1e4802703ba249443888b303be215201ac26103d200440f3825d006e00d402480c4806b010c005826103d200440f3825d03ca074c01a8a5301360a742c98bc1057610ec38a816d02a204540ca807100a2016c033892103e6227a02dc0691489) (ReplayFast.packedGroup 5 0x24c37489e10d5e00245fd867b01aa1a3c23185d708be00ac0a981b0801300342b8800700061bc42a6800908c615e2008c6cf00061bc436e800107ea001c1c18132801f1b3c008869b0c1a1a74003806b001e1aba008c007145a1b3a007c65500061bc400683390cf62b7401b400d800605ca002c0050dd9002e62786ec80132f14376400780021bca002c0050de21b54003801307ca002437283c7077a19ac01f803d00c600945f3817f06a50026219854b078e00fa003c0070d9e00043798a2d0d3e18ac34d84e9058e0f8c00486e5084e1334333400980021bcc2748b35068e11d4186830b05162f1422e85290ae22c0c0f28184800f1b3c00086f3145a1a7431a83e3000d001637880010de61b2c36a84d50646292c1e286cf04ee0f8c516869d0c6a00143728b35000f03bc374400580021bcc516869f0cbe1a4423386e909de2d3c2318c1c8007002c004800700061b3c00086f3001a005c35f800f01661b9452780050c1d003e00b8001049d003636e823f00021bcc3768af70e85002e005842708521b9404e86e88017001c1ca86cf067200043798557001208fc4fd400980021bcc00486bf0ab2004400580070b02161c00486bf00021bcc12184dd00661bb405986e48017000437980090d7e001c001800d09ba1bb40058043001e1e72006c0090d7e001c00686af073e0e740978018801b000403286f28013001c00086f30456000c3678557001214c429f8023008e0154231821303160034008caf90d5d00360a980070456000c36780170dda000437981650dd219b4514869d0e861b741cf81290031002600086f3000e08ac0018b5317ee02841f180dd15e6054c36785570ace005c01086af02ca056c00486e501960a1c00c81e3005e01ec02740098dd2000437985570dda109c0528a32800f000437980070dd21554008823f0012159400a8593016e163c2a486e50c66090c35f801715e61bb43458b6902a6056c519800d14520f3c34e8a40802b004400086f304560072004c0150dba1b3c00386e908520004379801b002e1bb419c800880370044000801d0de5005636780150035007612186be8037164c23180b7002208fc00086f3000e1ba42aa842900361afc57981530151006e008800104861bca00ac011000e1ba4115812f0d7e1b3c0cd83cf0181004600d81870d7e164c10e801100021bcc00386e90aaa005401a812f009a1bb40cd831f079e1b2c39c869f0d3a18ac3008221040a0a3c055801f0d9d005600d81870d7e164c10e80010de6001c37485550dba0ebc36a801d0d9e15942c585490dca007c0558a97040a2a9430180150d95007e00d85650b16)) (q (ReplayFast.packedGroup 3 0x1bc42a680090016167c2ce8005000218cc020805a801b001c00186f100160aac36e400b8d36183411d80eb000e000c006800b000a001c00186f100b22ff436e400d81d600143658aa50006001c005c0f50da900262748006800b001c274800f0d9e001c00186f10a9a00340fd83e3145a1a7c34e85f70c6a195400286e90ae20ce41b38a3917f619ec005836501260a2c14680d50d1e118c27b845f0bae1abc0a9802b008a014c0d9400580120eb400880070d9e28b434f865f00061bc4631800480131b3c00186f10716001c1f186cf145a1b5419e869d0caa18d400780030de2153400681fb031e290c145828f051a) (ReplayFast.packedGroup 0 0x680070006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16357 : (runProg 6 (evenMask 217) (s16357,get4 s16357 0) p16357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h62 h64 h78 h79 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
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
  have u2 := (R (R (R (R Z4113 u15 15) u62 62) u79 79) u126 126)
  have u66 := (R (R (R (R Z4114 u15 15) u62 62) u79 79) u126 126)
  have u3 := (R (R (R (R Z4115 u15 15) u62 62) u79 79) u126 126)
  have u67 := (R (R (R (R Z4116 u15 15) u62 62) u79 79) u126 126)
  have u22 := (R (R (R (R (R Z4919 u15 15) u62 62) u79 79) u86 86) u126 126)
  have u26 := (R (R (R (R (R Z4950 u15 15) u62 62) u79 79) u90 90) u126 126)
  have u29 := (R (R (R (R (R Z4977 u15 15) u62 62) u79 79) u93 93) u126 126)
  have u39 := (R (R (R (R (R Z5010 u15 15) u62 62) u79 79) u103 103) u126 126)
  have u42 := (R (R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106) u126 126)
  have u21 := (R u53 (R u29 (R u22 Z1032 22) 29) 53)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s16357 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6600 u64 64) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1349,Z2472,Z3575⟩,⟨⟨(R u68 Z371 68),(R (R Z7026 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R Z1760 u66 66) u106 106),Z2701,Z3839⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z7342 u64 64) u128 128),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,Z1976,Z2875,Z5294⟩,⟨⟨(R u4 Z989 4),(R (R Z7666 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2239,Z3088,Z6078⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6682,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,(R u26 Z1398 26),(R Z2504 u128 128),Z3651⟩,⟨⟨(R u65 Z428 65),(R Z7091 u46 46),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u4 Z1825 4),(R u53 Z2728 53),Z3885⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z7443 u64 64) u128 128),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,Z2068,(R Z2910 u128 128),Z5675⟩,⟨⟨(R u22 Z1088 22),(R (R Z7717 u64 64) u128 128),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R Z2289 u106 106),(R (R Z3235 u61 61) u64 64),(R (R Z6230 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z6763 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u29 Z1564 29),Z2606,Z3738⟩,⟨⟨Z546,(R (R (R Z7169 u46 46) u64 64) u128 128),Z546,Z546⟩,(R u68 Z1863 68),(R u117 Z2751 117),(R (R Z4965 u15 15) u79 79)⟩,⟨⟨(R u65 Z854 65),(R Z7518 u46 46),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2123 121),(R u121 Z2942 121),(R (R Z5809 u62 62) u126 126)⟩,⟨⟨Z1163,Z7806,Z1163,Z1163⟩,Z2346,Z3355,Z6340⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),Z6934,(R (R (R Z333 u67 67) u79 79) u103 103),(R (R (R Z333 u67 67) u79 79) u103 103)⟩,(R u96 (R u94 Z1646 94) 96),Z2665,Z3795⟩,⟨⟨(R u68 Z587 68),Z7242,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1951,(R u53 Z2810 53),(R (R Z5042 u15 15) u79 79)⟩,⟨⟨Z956,(R (R Z7587 u64 64) u128 128),Z956,Z956⟩,Z2207,(R u121 Z3026 121),(R (R Z5868 u62 62) u126 126)⟩,⟨Z1215,(R u39 Z2415 39),Z3445,Z6442⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6630,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1375,Z2482,Z3586⟩,⟨⟨(R u68 Z378 68),Z7038,(R u68 Z378 68),(R u68 Z378 68)⟩,(R (R Z1764 u66 66) u106 106),Z2706,Z3859⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z7396 u64 64) u128 128),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,(R u39 Z1995 39),(R Z2883 u64 64),(R (R Z5312 u62 62) u126 126)⟩,⟨⟨(R u68 Z1004 68),Z7676,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u42 Z2243 42),Z3098,Z6146⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u96 Z1426 96),(R u57 (R u53 Z2518 53) 57),Z3683⟩,⟨⟨(R (R (R Z490 u66 66) u90 90) u106 106),(R Z7114 u46 46),(R (R (R Z490 u66 66) u90 90) u106 106),(R (R (R Z490 u66 66) u90 90) u106 106)⟩,(R u4 Z1834 4),(R u117 Z2738 117),(R (R Z4929 u15 15) u79 79)⟩,⟨⟨(R u78 Z797 78),(R (R Z7467 u64 64) u128 128),(R u78 Z797 78),(R u78 Z797 78)⟩,Z2073,(R u121 Z2930 121),(R (R Z5691 u62 62) u126 126)⟩,⟨⟨Z1134,(R (R Z7731 u64 64) u128 128),Z1134,Z1134⟩,Z2293,(R Z3258 u128 128),Z6274⟩⟩,⟨⟨⟨Z225,Z6787,Z225,Z225⟩,(R u96 Z1586 96),Z2610,Z3759⟩,⟨⟨(R u4 Z555 4),(R (R Z7187 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u53 Z1879 53),(R u53 Z2756 53),(R (R Z4999 u15 15) u79 79)⟩,⟨⟨(R u26 (R u22 Z882 22) 26),(R (R Z7556 u64 64) u128 128),(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,(R Z2131 u106 106),(R u121 Z2974 121),Z5822⟩,⟨⟨Z1175,(R (R Z7822 u64 64) u128 128),Z1175,Z1175⟩,(R u78 Z2383 78),Z3375,Z6350⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z6970 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u1 Z1663 1),Z2671,Z3805⟩,⟨⟨Z595,(R Z7261 u46 46),Z595,Z595⟩,Z1961,(R u53 (R u39 Z2820 39) 53),(R (R (R (R Z5049 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R Z966 u67 67),Z7612,(R Z966 u67 67),(R Z966 u67 67)⟩,Z2215,(R u121 Z3036 121),Z5982⟩,⟨(R u96 Z1228 96),Z2433,Z3472,(R Z6478 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6650 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1384,Z2489,Z3594⟩,⟨⟨(R u1 Z392 1),(R (R Z7052 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1789 u3 3),Z2713,Z3866⟩,⟨⟨(R u78 Z696 78),(R (R Z7410 u64 64) u128 128),(R u78 Z696 78),(R u78 Z696 78)⟩,(R u39 Z2033 39),Z2897,Z5476⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2267,Z3102,(R (R Z6168 u64 64) u128 128)⟩⟩,⟨⟨⟨Z175,(R (R Z6710 u64 64) u128 128),Z175,Z175⟩,(R u96 Z1438 96),(R u121 (R u117 Z2551 117) 121),Z3707⟩,⟨⟨(R Z517 u3 3),(R (R Z7127 u64 64) u128 128),(R Z517 u3 3),(R Z517 u3 3)⟩,(R u68 Z1848 68),(R u117 Z2742 117),(R (R Z4954 u15 15) u79 79)⟩,⟨⟨(R u96 Z803 96),(R (R Z7478 u64 64) u128 128),(R u96 Z803 96),(R u96 Z803 96)⟩,(R Z2079 u103 103),(R u121 Z2934 121),Z5789⟩,⟨⟨(R Z1151 u21 21),(R Z7792 u46 46),(R Z1151 u21 21),(R Z1151 u21 21)⟩,(R Z2321 u61 61),Z3263,Z6298⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R (R Z6828 u64 64) u128 128),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,(R u96 (R u94 Z1633 94) 96),Z2634,Z3775⟩,⟨⟨(R u4 Z563 4),(R (R Z7201 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u117 Z1907 117),(R u53 (R u22 Z2763 22) 53),(R (R Z5030 u15 15) u79 79)⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),Z7567,(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),(R u57 Z3002 57),Z5838⟩,⟨⟨Z1181,(R (R (R Z7839 u46 46) u64 64) u128 128),Z1181,Z1181⟩,Z2402,Z3422,Z6378⟩⟩,⟨⟨⟨(R u4 Z347 4),Z7006,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u65 Z1698 65),Z2691,Z3826⟩,⟨⟨(R u78 Z634 78),(R (R Z7282 u64 64) u128 128),(R u78 Z634 78),(R u78 Z634 78)⟩,Z1966,(R u117 Z2834 117),(R (R (R (R Z5054 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z970,(R (R Z7631 u64 64) u128 128),Z970,Z970⟩,Z2221,(R u121 Z3040 121),Z6010⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z2450 u79 79),Z3527,(R (R Z6492 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z6666,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1391,Z2498,Z3620⟩,⟨⟨(R u65 Z421 65),Z7071,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1816 u67 67) u103 103),Z2718,Z3881⟩,⟨⟨Z758,Z7428,Z758,Z758⟩,Z2044,(R Z2906 u128 128),(R (R Z5497 u62 62) u126 126)⟩,⟨⟨Z1018,(R Z7701 u46 46),Z1018,Z1018⟩,Z2276,(R u121 (R u117 Z3148 117) 121),Z6210⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z6730 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R (R u29 (R Z1471 u21 21) 29) u30 30) u61 61),(R Z2582 u58 58),Z3727⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z7151 u64 64) u128 128),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,(R u68 Z1857 68),(R u117 Z2747 117),(R (R Z4961 u15 15) u79 79)⟩,⟨⟨(R u65 Z843 65),(R (R Z7488 u64 64) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 (R u42 Z2086 42) 57),(R u121 Z2938 121),Z5801⟩,⟨⟨Z1157,Z7800,Z1157,Z1157⟩,Z2336,Z3341,Z6322⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,(R u96 Z1638 96),Z2660,Z3782⟩,⟨⟨(R u68 Z577 68),(R (R Z7226 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1924,(R (R Z2805 u86 86) u126 126),(R (R Z5036 u15 15) u79 79)⟩,⟨⟨(R Z941 u3 3),(R (R Z7577 u64 64) u128 128),(R Z941 u3 3),(R Z941 u3 3)⟩,Z2196,(R u57 Z3012 57),(R (R Z5845 u62 62) u126 126)⟩,⟨⟨Z1192,(R (R Z7847 u64 64) u128 128),Z1192,Z1192⟩,Z2407,Z3428,Z6406⟩⟩,⟨⟨⟨(R u68 Z361 68),Z7013,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u42 Z1723 42),Z2697,Z3830⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z7292 u64 64) u128 128),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,Z1972,(R u117 Z2847 117),Z5251⟩,⟨⟨(R u4 Z980 4),Z7641,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2234,(R (R Z3073 u58 58) u64 64),(R (R Z6028 u64 64) u128 128)⟩,⟨(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2454,Z3547,Z6524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6602,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1358,(R (R Z2475 u46 46) u64 64),Z3577⟩,⟨⟨(R u68 Z372 68),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1761 u66 66),Z2703,Z3840⟩,⟨⟨(R u78 Z687 78),Z7377,(R u78 Z687 78),(R u78 Z687 78)⟩,(R u39 Z1982 39),Z2878,(R (R Z5296 u62 62) u126 126)⟩,⟨⟨(R u4 Z990 4),(R Z7669 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2240,Z3092,(R (R Z6098 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z6685 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1403,(R Z2505 u128 128),Z3671⟩,⟨⟨(R u65 Z430 65),(R (R Z7094 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u4 Z1827 4),(R u53 Z2731 53),Z3886⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z7457 u46 46),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,Z2070,(R Z2911 u128 128),(R (R Z5678 u62 62) u126 126)⟩,⟨⟨(R (R u22 (R Z1098 u21 21) 22) u30 30),(R (R Z7722 u64 64) u128 128),(R (R u22 (R Z1098 u21 21) 22) u30 30),(R (R u22 (R Z1098 u21 21) 22) u30 30)⟩,(R Z2290 u106 106),(R Z3237 u61 61),(R (R Z6232 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6773,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u29 Z1566 29),Z2607,Z3739⟩,⟨⟨(R u4 Z548 4),(R (R Z7171 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1864 68),(R u117 Z2752 117),(R (R Z4993 u15 15) u79 79)⟩,⟨⟨Z859,(R (R Z7538 u64 64) u128 128),Z859,Z859⟩,(R u121 Z2125 121),(R u121 Z2943 121),(R (R Z5812 u62 62) u126 126)⟩,⟨⟨Z1165,(R (R (R Z7814 u46 46) u64 64) u128 128),Z1165,Z1165⟩,Z2347,Z3357,Z6342⟩⟩,⟨⟨⟨Z334,Z6940,Z334,Z334⟩,(R u96 Z1649 96),Z2666,Z3799⟩,⟨⟨(R u68 Z589 68),(R Z7244 u46 46),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1952,(R u53 Z2817 53),(R (R Z5044 u15 15) u79 79)⟩,⟨⟨Z958,Z7599,Z958,Z958⟩,Z2208,(R u121 Z3027 121),Z5954⟩,⟨(R u96 Z1216 96),(R u39 Z2418 39),Z3469,(R (R Z6446 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6634,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1377,Z2484,Z3589⟩,⟨⟨(R u68 Z379 68),Z7042,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1765,Z2707,Z3860⟩,⟨⟨(R u78 Z693 78),(R (R Z7397 u64 64) u128 128),(R u78 Z693 78),(R u78 Z693 78)⟩,(R u39 Z1998 39),Z2891,Z5447⟩,⟨⟨(R u68 Z1006 68),(R (R Z7677 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u42 Z2245 42),(R Z3099 u128 128),Z6150⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u96 Z1427 96),(R u121 (R u117 Z2538 117) 121),Z3684⟩,⟨⟨Z493,(R (R Z7117 u64 64) u128 128),Z493,Z493⟩,(R u4 Z1836 4),(R u117 Z2739 117),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z7468,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,Z2076,(R u121 Z2931 121),(R (R Z5696 u62 62) u126 126)⟩,⟨⟨Z1135,(R (R Z7732 u64 64) u128 128),Z1135,Z1135⟩,(R Z2294 u106 106),(R Z3259 u128 128),Z6286⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z6792 u64 64) u128 128),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,(R u96 Z1588 96),Z2611,Z3761⟩,⟨⟨(R u4 Z557 4),Z7191,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u53 (R u39 Z1885 39) 53),(R u53 (R u22 Z2757 22) 53),(R (R (R (R Z5000 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R Z7561 u46 46),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,(R u42 Z2138 42),(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R Z5826 u62 62) u126 126)⟩,⟨⟨Z1177,(R (R Z7831 u64 64) u128 128),Z1177,Z1177⟩,(R u78 Z2389 78),Z3382,Z6354⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6976,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u65 Z1689 65),Z2677,Z3806⟩,⟨⟨Z599,(R (R Z7264 u64 64) u128 128),Z599,Z599⟩,Z1963,(R u53 Z2821 53),(R (R Z5051 u15 15) u79 79)⟩,⟨⟨(R Z967 u67 67),(R (R Z7617 u64 64) u128 128),(R Z967 u67 67),(R Z967 u67 67)⟩,Z2216,(R u121 Z3037 121),Z5986⟩,⟨(R Z1231 u86 86),Z2439,Z3501,Z6484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6654,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1388,Z2491,Z3595⟩,⟨⟨(R u1 Z398 1),Z7062,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1813 u67 67) u103 103),Z2714,Z3868⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z7412,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,(R u39 Z2036 39),Z2898,Z5478⟩,⟨⟨(R u68 Z1013 68),(R (R Z7686 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2273,(R Z3103 u128 128),Z6174⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6716,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u96 Z1439 96),Z2560,Z3710⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z7142,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,(R u68 Z1851 68),(R u117 Z2743 117),(R (R Z4957 u15 15) u79 79)⟩,⟨⟨(R u96 Z804 96),(R (R Z7482 u64 64) u128 128),(R u96 Z804 96),(R u96 Z804 96)⟩,(R Z2080 u103 103),(R u121 Z2935 121),(R (R Z5794 u62 62) u126 126)⟩,⟨⟨(R Z1152 u21 21),(R (R Z7795 u64 64) u128 128),(R Z1152 u21 21),(R Z1152 u21 21)⟩,Z2322,Z3319,Z6302⟩⟩,⟨⟨⟨(R u39 Z291 39),(R Z6835 u46 46),(R u39 Z291 39),(R u39 Z291 39)⟩,(R u96 (R u94 Z1634 94) 96),Z2635,Z3776⟩,⟨⟨(R u4 Z564 4),(R Z7211 u46 46),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u117 Z1914 117),(R u117 Z2780 117),(R (R Z5031 u15 15) u79 79)⟩,⟨⟨Z917,Z7572,Z917,Z917⟩,(R (R (R u42 Z2161 42) u46 46) u58 58),(R u57 Z3003 57),Z5839⟩,⟨⟨Z1182,(R (R Z7841 u64 64) u128 128),Z1182,Z1182⟩,(R u39 Z2403 39),Z3424,Z6382⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z7008 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u65 Z1700 65),Z2692,Z3827⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z7288 u46 46),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,Z1968,(R u117 Z2836 117),(R (R (R (R Z5056 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R u4 Z973 4),(R (R Z7632 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2222,(R u121 Z3041 121),Z6020⟩,⟨(R u26 Z1302 26),(R (R Z2451 u79 79) u103 103),Z3530,Z6498⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z6669 u64 64) u128 128),(R u4 Z153 4),(R u4 Z153 4)⟩,Z1392,(R Z2501 u128 128),Z3633⟩,⟨⟨(R u65 Z422 65),Z7077,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1817 u67 67) u103 103),(R u53 Z2722 53),Z3882⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z7430 u46 46),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,Z2047,(R Z2907 u128 128),Z5500⟩,⟨⟨(R u117 Z1062 117),(R (R Z7704 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2278,Z3211,(R Z6218 u46 46)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6744 u46 46),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R (R u29 (R (R Z1472 u21 21) u25 25) 29) u30 30) u61 61),(R Z2585 u58 58),Z3733⟩,⟨⟨(R Z543 u67 67),(R (R Z7157 u64 64) u128 128),(R Z543 u67 67),(R Z543 u67 67)⟩,(R u68 Z1859 68),(R u117 Z2748 117),(R (R Z4962 u15 15) u79 79)⟩,⟨⟨(R u65 Z845 65),Z7495,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 (R u42 Z2089 42) 57),(R u121 Z2939 121),Z5802⟩,⟨⟨Z1158,Z7801,Z1158,Z1158⟩,Z2342,Z3351,Z6326⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),(R (R Z6882 u64 64) u128 128),(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,(R u96 Z1640 96),Z2661,Z3786⟩,⟨⟨(R u68 Z580 68),Z7232,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1937,(R u53 Z2807 53),(R (R Z5039 u15 15) u79 79)⟩,⟨⟨Z948,Z7582,Z948,Z948⟩,Z2197,(R u57 Z3013 57),(R (R Z5852 u62 62) u126 126)⟩,⟨⟨(R u22 Z1195 22),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u22 Z1195 22),(R u22 Z1195 22)⟩,(R u39 Z2409 39),Z3430,Z6418⟩⟩,⟨⟨⟨(R u68 Z365 68),(R (R Z7015 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u42 Z1729 42),Z2698,Z3833⟩,⟨⟨(R u78 Z682 78),Z7295,(R u78 Z682 78),(R u78 Z682 78)⟩,Z1973,(R Z2857 u103 103),(R (R Z5256 u62 62) u126 126)⟩,⟨⟨(R u4 Z984 4),(R (R Z7642 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2236,(R (R Z3075 u58 58) u64 64),Z6042⟩,⟨Z1341,Z2459,Z3563,Z6526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6626 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1364 u25 25),(R (R Z2477 u46 46) u64 64),Z3583⟩,⟨⟨(R u68 Z373 68),(R (R Z7035 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1762 u66 66) u106 106),Z2704,Z3854⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R (R Z7387 u64 64) u128 128),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,(R u39 Z1984 39),(R Z2880 u64 64),(R (R Z5301 u62 62) u126 126)⟩,⟨⟨(R u68 Z999 68),(R (R Z7672 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2241,Z3093,(R (R Z6100 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z6686 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1404,(R Z2506 u128 128),Z3675⟩,⟨⟨(R u65 Z431 65),(R (R Z7106 u64 64) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u4 Z1828 4),(R (R u53 (R Z2736 u21 21) 53) u61 61),(R (R Z4922 u15 15) u79 79)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z7458,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,Z2071,(R u57 Z2920 57),(R (R Z5685 u62 62) u126 126)⟩,⟨⟨(R (R u22 (R Z1101 u21 21) 22) u30 30),(R Z7728 u46 46),(R (R u22 (R Z1101 u21 21) 22) u30 30),(R (R u22 (R Z1101 u21 21) 22) u30 30)⟩,(R Z2291 u106 106),Z3256,Z6238⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z6778 u64 64) u128 128),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u29 Z1568 29),Z2608,Z3756⟩,⟨⟨(R u4 Z551 4),(R (R Z7172 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1871,Z2753,(R (R Z4995 u15 15) u79 79)⟩,⟨⟨(R u26 (R u22 Z869 22) 26),(R Z7542 u46 46),(R u26 (R u22 Z869 22) 26),(R u26 (R u22 Z869 22) 26)⟩,(R u121 Z2126 121),(R u121 Z2944 121),(R (R Z5816 u62 62) u126 126)⟩,⟨⟨Z1166,(R (R Z7817 u64 64) u128 128),Z1166,Z1166⟩,Z2376,Z3359,(R (R Z6346 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z6942 u46 46),(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R u96 Z1657 96) u128 128),Z2667,Z3801⟩,⟨⟨(R u68 Z590 68),(R (R Z7247 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1954,(R u53 (R u39 Z2818 39) 53),(R (R (R (R Z5045 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z961,(R Z7601 u46 46),Z961,Z961⟩,Z2210,(R u121 Z3028 121),Z5974⟩,⟨(R u96 Z1217 96),Z2428,Z3470,(R (R Z6448 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6644,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1378,Z2485,Z3591⟩,⟨⟨Z384,Z7047,Z384,Z384⟩,(R u39 Z1770 39),Z2709,Z3861⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z7405,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,Z2030,Z2892,(R (R Z5452 u62 62) u126 126)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7681 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2248,(R Z3100 u128 128),Z6162⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1429,(R u121 (R u117 Z2544 117) 121),Z3686⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z7122,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,(R u4 Z1837 4),(R u117 Z2740 117),(R (R Z4934 u15 15) u79 79)⟩,⟨⟨(R u78 Z799 78),(R (R Z7473 u64 64) u128 128),(R u78 Z799 78),(R u78 Z799 78)⟩,(R Z2077 u103 103),(R u121 Z2932 121),(R (R Z5700 u62 62) u126 126)⟩,⟨⟨Z1137,(R (R Z7786 u64 64) u128 128),Z1137,Z1137⟩,Z2295,(R Z3260 u128 128),(R (R Z6290 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z6802 u46 46),(R u78 Z263 78),(R u78 Z263 78)⟩,Z1597,Z2613,Z3762⟩,⟨⟨(R u4 Z560 4),Z7197,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u117 Z1903 117),(R u53 Z2759 53),(R (R Z5023 u15 15) u79 79)⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z7562 u46 46),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,(R u42 Z2140 42),(R u57 Z3000 57),(R (R Z5830 u62 62) u126 126)⟩,⟨⟨Z1178,(R (R Z7832 u64 64) u128 128),Z1178,Z1178⟩,(R (R Z2395 u106 106) u126 126),Z3385,Z6358⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6980,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u65 Z1692 65),Z2679,Z3808⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z7272,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,Z1964,(R u53 (R u39 Z2822 39) 53),(R (R (R (R Z5052 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R Z968 u67 67),(R (R Z7622 u64 64) u128 128),(R Z968 u67 67),(R Z968 u67 67)⟩,Z2219,(R u121 Z3038 121),Z6002⟩,⟨(R u121 Z1276 121),(R Z2448 u103 103),Z3503,(R (R Z6489 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6658 u46 46),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1389,Z2493,Z3596⟩,⟨⟨(R u65 Z415 65),(R (R Z7067 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1814 u67 67) u103 103),Z2715,Z3875⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z7419 u46 46),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,(R u39 Z2038 39),Z2901,(R (R Z5492 u62 62) u126 126)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7687 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2274,(R Z3104 u128 128),Z6178⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6719,(R u1 Z180 1),(R u1 Z180 1)⟩,(R Z1444 u90 90),Z2576,Z3719⟩,⟨⟨Z529,(R (R Z7144 u64 64) u128 128),Z529,Z529⟩,(R u68 Z1853 68),(R u117 Z2744 117),(R (R Z4959 u15 15) u79 79)⟩,⟨⟨Z811,(R (R (R Z7485 u46 46) u64 64) u128 128),Z811,Z811⟩,(R Z2081 u103 103),(R u121 Z2936 121),Z5795⟩,⟨⟨(R Z1155 u21 21),(R (R Z7796 u64 64) u128 128),(R Z1155 u21 21),(R Z1155 u21 21)⟩,Z2325,Z3331,Z6306⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z6853,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,(R u96 (R u94 Z1635 94) 96),Z2639,Z3778⟩,⟨⟨(R u4 Z566 4),Z7221,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u117 Z1917 117),(R u117 Z2782 117),(R (R (R (R Z5034 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z935,(R Z7574 u46 46),Z935,Z935⟩,Z2189,(R u57 Z3010 57),(R (R Z5841 u62 62) u126 126)⟩,⟨⟨(R u22 Z1186 22),(R (R Z7842 u64 64) u128 128),(R u22 Z1186 22),(R u22 Z1186 22)⟩,Z2404,Z3425,Z6394⟩⟩,⟨⟨⟨(R u4 Z352 4),Z7009,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1706,Z2693,Z3828⟩,⟨⟨(R u78 Z679 78),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u78 Z679 78),(R u78 Z679 78)⟩,Z1969,(R u117 Z2843 117),Z5210⟩,⟨⟨(R u4 Z976 4),Z7637,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2224,Z3052,Z6022⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u30 30) u58 58),(R (R Z2452 u79 79) u103 103),Z3531,Z6510⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z6670 u64 64) u128 128),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1394,Z2502,Z3635⟩,⟨⟨(R u65 Z424 65),(R Z7078 u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1818,(R u53 Z2724 53),Z3883⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z7433 u64 64) u128 128),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,Z2056,Z2908,Z5502⟩,⟨⟨(R u117 Z1065 117),(R Z7708 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2285,(R (R Z3232 u61 61) u64 64),Z6224⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z6747 u64 64) u128 128),(R u65 Z208 65),(R u65 Z208 65)⟩,(R (R u29 (R (R Z1473 u21 21) u25 25) 29) u61 61),Z2600,Z3735⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z7162 u64 64) u128 128),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,(R u68 Z1860 68),(R u117 Z2749 117),(R (R Z4963 u15 15) u79 79)⟩,⟨⟨(R u65 Z849 65),(R (R Z7500 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2095 57),(R u121 Z2940 121),(R (R Z5805 u62 62) u126 126)⟩,⟨⟨Z1160,(R (R Z7802 u64 64) u128 128),Z1160,Z1160⟩,Z2344,Z3352,Z6330⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u103 103),(R (R Z6883 u64 64) u128 128),(R (R Z330 u67 67) u103 103),(R (R Z330 u67 67) u103 103)⟩,(R u96 (R u94 Z1643 94) 96),Z2662,Z3787⟩,⟨⟨(R u68 Z581 68),(R Z7234 u46 46),(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z1945 u46 46),(R u53 Z2808 53),(R (R (R (R Z5040 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z952,(R Z7584 u46 46),Z952,Z952⟩,Z2198,(R u57 Z3014 57),(R (R Z5855 u62 62) u126 126)⟩,⟨⟨(R Z1207 u32 32),(R (R Z7852 u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u39 Z2412 39),Z3441,Z6426⟩⟩,⟨⟨⟨(R u68 Z366 68),(R (R Z7021 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,(R Z1735 u2 2),Z2699,Z3835⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z7306 u64 64) u128 128),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,Z1974,Z2859,(R (R Z5283 u62 62) u126 126)⟩,⟨⟨(R u4 Z986 4),Z7658,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2237,Z3086,Z6046⟩,⟨Z1346,Z2461,Z3566,(R (R Z6530 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6628 u64 64) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1370,Z2481,Z3585⟩,⟨⟨(R u68 Z377 68),(R (R Z7036 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R Z1763 u66 66) u106 106),Z2705,Z3858⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,(R u39 Z1986 39),(R Z2881 u64 64),(R (R Z5305 u62 62) u126 126)⟩,⟨⟨(R u68 Z1002 68),(R Z7674 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2242,Z3094,Z6114⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z6688 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1419 u32 32),(R u57 (R u53 Z2512 53) 57),Z3677⟩,⟨⟨Z436,Z7112,Z436,Z436⟩,(R u4 Z1831 4),(R u117 Z2737 117),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z7460 u64 64) u128 128),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,Z2072,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u61 61),Z5687⟩,⟨⟨Z1129,(R (R (R Z7729 u46 46) u64 64) u128 128),Z1129,Z1129⟩,(R Z2292 u106 106),Z3257,Z6270⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6781,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u96 Z1584 96),Z2609,Z3758⟩,⟨⟨(R u4 Z554 4),Z7182,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u53 (R u39 Z1874 39) 53),(R u53 Z2754 53),(R (R Z4997 u15 15) u79 79)⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R (R Z7545 u64 64) u128 128),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,(R u121 Z2128 121),(R u121 Z2945 121),(R (R Z5821 u62 62) u126 126)⟩,⟨⟨Z1172,Z7821,Z1172,Z1172⟩,(R u78 Z2378 78),Z3373,(R (R Z6348 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z6945 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1659,Z2668,Z3803⟩,⟨⟨(R u68 Z592 68),Z7259,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1957,(R u53 Z2819 53),(R (R Z5048 u15 15) u79 79)⟩,⟨⟨(R Z964 u67 67),(R (R Z7604 u64 64) u128 128),(R Z964 u67 67),(R Z964 u67 67)⟩,Z2212,(R u121 Z3029 121),Z5978⟩,⟨(R u96 Z1226 96),Z2430,Z3471,Z6450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6646,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1379,Z2487,Z3593⟩,⟨⟨(R u1 Z389 1),Z7048,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u39 Z1782 39),Z2710,Z3863⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z7407 u46 46),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,(R u39 Z2032 39),Z2895,Z5453⟩,⟨⟨(R u68 Z1010 68),(R Z7682 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u42 Z2254 42),(R Z3101 u128 128),(R (R Z6166 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z6708 u64 64) u128 128),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,Z1430,(R u121 (R u117 Z2550 117) 121),Z3692⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z7124 u46 46),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R u4 Z1838 4),(R u117 Z2741 117),(R (R (R (R Z4935 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z7476,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,(R Z2078 u103 103),(R u121 Z2933 121),(R (R Z5707 u62 62) u126 126)⟩,⟨⟨Z1146,(R (R Z7790 u64 64) u128 128),Z1146,Z1146⟩,(R (R Z2316 u46 46) u61 61),(R Z3261 u128 128),Z6294⟩⟩,⟨⟨⟨(R u78 Z269 78),Z6823,(R u78 Z269 78),(R u78 Z269 78)⟩,(R (R Z1605 u79 79) u93 93),Z2623,Z3763⟩,⟨⟨(R u4 Z561 4),(R Z7198 u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u117 Z1905 117),(R u53 (R u22 Z2760 22) 53),(R (R (R (R Z5027 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,(R u42 Z2151 42),(R u57 Z3001 57),(R (R Z5837 u62 62) u126 126)⟩,⟨⟨Z1179,(R (R Z7836 u64 64) u128 128),Z1179,Z1179⟩,Z2401,Z3386,Z6374⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z6981 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u65 Z1694 65),Z2683,Z3823⟩,⟨⟨(R u78 Z632 78),(R (R Z7277 u64 64) u128 128),(R u78 Z632 78),(R u78 Z632 78)⟩,Z1965,(R u117 Z2833 117),(R (R Z5053 u15 15) u79 79)⟩,⟨⟨(R Z969 u67 67),(R (R Z7626 u64 64) u128 128),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2220,(R u121 Z3039 121),Z6006⟩,⟨(R u121 Z1277 121),(R (R Z2449 u79 79) u103 103),Z3505,(R (R Z6490 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6662,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1390,Z2495,Z3613⟩,⟨⟨(R u65 Z418 65),Z7070,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1815 u67 67),Z2717,Z3880⟩,⟨⟨(R u78 Z700 78),(R (R Z7422 u64 64) u128 128),(R u78 Z700 78),(R u78 Z700 78)⟩,(R u39 Z2040 39),Z2904,Z5496⟩,⟨⟨(R u68 Z1016 68),Z7699,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2275,(R u121 (R u117 Z3142 117) 121),Z6190⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6725,(R u1 Z186 1),(R u1 Z186 1)⟩,(R (R (R u29 (R (R Z1469 u21 21) u25 25) 29) u30 30) u61 61),(R Z2581 u58 58),Z3722⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z7148 u46 46),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,(R u68 Z1854 68),(R u117 Z2745 117),(R (R Z4960 u15 15) u79 79)⟩,⟨⟨(R u65 Z840 65),(R (R Z7487 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2082,(R u121 Z2937 121),(R (R Z5800 u62 62) u126 126)⟩,⟨⟨Z1156,Z7797,Z1156,Z1156⟩,Z2334,Z3337,Z6318⟩⟩,⟨⟨⟨Z310,(R (R Z6873 u64 64) u128 128),Z310,Z310⟩,(R u96 Z1637 96),Z2658,Z3780⟩,⟨⟨(R u68 Z574 68),(R Z7223 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,(R Z1919 u103 103),(R u117 Z2785 117),(R (R Z5035 u15 15) u79 79)⟩,⟨⟨(R Z938 u3 3),Z7576,(R Z938 u3 3),(R Z938 u3 3)⟩,Z2194,(R u57 Z3011 57),Z5843⟩,⟨⟨Z1189,(R (R (R Z7845 u46 46) u64 64) u128 128),Z1189,Z1189⟩,(R u39 Z2406 39),Z3427,(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z353 4),Z7010,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1712,Z2694,Z3829⟩,⟨⟨(R u78 Z680 78),(R (R Z7291 u64 64) u128 128),(R u78 Z680 78),(R u78 Z680 78)⟩,Z1971,(R u117 Z2845 117),(R (R Z5220 u62 62) u126 126)⟩,⟨⟨(R u4 Z978 4),(R Z7639 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2228,Z3072,(R (R Z6026 u64 64) u128 128)⟩,⟨(R (R (R u26 (R Z1311 u25 25) 26) u30 30) u58 58),(R (R Z2453 u79 79) u103 103),Z3540,Z6514⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),(R Z6674 u46 46),(R u4 Z155 4),(R u4 Z155 4)⟩,(R u26 Z1396 26),(R Z2503 u128 128),Z3649⟩,⟨⟨(R u65 Z427 65),(R (R Z7081 u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u4 Z1822 4),(R u53 Z2726 53),Z3884⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z7440 u46 46),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,Z2067,(R Z2909 u128 128),(R (R Z5508 u62 62) u126 126)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z7712,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,Z2287,(R (R Z3233 u61 61) u64 64),Z6226⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6758,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1553,Z2602,Z3737⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z7168 u46 46),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R u68 Z1862 68),(R u117 Z2750 117),(R (R (R (R Z4964 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R u65 Z851 65),(R (R Z7511 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2121 121),(R u121 Z2941 121),Z5808⟩,⟨⟨Z1161,Z7805,Z1161,Z1161⟩,Z2345,Z3353,(R Z6334 u46 46)⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),(R (R Z6916 u64 64) u128 128),(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,(R u96 (R u94 Z1644 94) 96),Z2663,Z3789⟩,⟨⟨(R u68 Z586 68),(R (R Z7237 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R Z1949 u46 46),(R u53 (R u39 Z2809 39) 53),(R (R Z5041 u15 15) u79 79)⟩,⟨⟨Z954,Z7586,Z954,Z954⟩,Z2202,(R u57 Z3015 57),(R (R Z5862 u62 62) u126 126)⟩,⟨(R u96 Z1213 96),Z2413,Z3443,Z6440⟩⟩,⟨⟨⟨(R u68 Z367 68),Z7024,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1744,Z2700,Z3837⟩,⟨⟨(R u78 Z685 78),Z7337,(R u78 Z685 78),(R u78 Z685 78)⟩,Z1975,Z2865,(R (R Z5290 u62 62) u126 126)⟩,⟨⟨(R u4 Z987 4),(R (R Z7659 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2238,Z3087,Z6054⟩,⟨Z1347,Z2463,Z3568,(R (R Z6532 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16357 ok16357)
