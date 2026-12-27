import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s12245 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 434221) (lf 2007251) (lf 16845832352)) (node (lf 43433863667727) (lf 1062970472097464516) (lf 3326217) (lf 101166076919844)) (node (lf 15944730714125) (lf 121510733373595) (lf 86870478979102) (lf 15944730714125)) (node (lf 1417261) (lf 65428391796839) (lf 10603888670) (lf 1417261))) (node (node (lf 106501) (lf 97322144410151951708749891) (lf 16980582645) (lf 828747003226963980)) (node (lf 11879587985) (lf 130855776862350) (lf 3244369) (lf 11879587985)) (node (lf 105014166282391) (lf 68725987057749) (lf 1135020364855738446) (lf 105014166282391)) (node (lf 105015240155279) (lf 9150634525732254580904) (lf 13690830900) (lf 105015240155279))) (node (node (lf 1646727) (lf 127008023109831) (lf 136905775456473) (lf 882783598598979598)) (node (lf 118209782145171) (lf 1761367) (lf 3514795) (lf 118209782145171)) (node (lf 11476983971) (lf 52232909938767) (lf 16644087928) (lf 11476983971)) (node (lf 12550824099) (lf 9224444023323630321834) (lf 136351925076026) (lf 12550824099))) (node (node (lf 10403029131) (lf 6107537483) (lf 2056379) (lf 891794096388620308)) (node (lf 1269787) (lf 103972048137830297584074776) (lf 3449251) (lf 1269787)) (node (lf 12416524453) (lf 843875) (lf 688156) (lf 12416524453)) (node (lf 136351858475176) (lf 7449731119) (lf 119861129461846) (lf 136351858475176)))) (node (node (node (lf 1597573) (lf 1024045) (lf 2023603) (lf 16845635678)) (node (lf 113811198828687) (lf 8707854107422429315212) (lf 3162383) (lf 108862389223494)) (node (lf 1946329101) (lf 9224362949183415074970) (lf 1134993976576671774) (lf 1946329101)) (node (lf 97318390243469) (lf 9076870068535266394310) (lf 138549069316126) (lf 97318390243469))) (node (node (lf 1351813) (lf 14161600707) (lf 8121147479) (lf 990879888347725836)) (node (lf 12013723795) (lf 5839167571) (lf 3473749) (lf 12013723795)) (node (lf 855771900802187414) (lf 68725718556701) (lf 1089620) (lf 855771900802187414)) (node (lf 11879702697) (lf 1958125) (lf 15301640244) (lf 11879702697))) (node (node (lf 1646725) (lf 5436416071) (lf 136905641107641) (lf 828747003763834900)) (node (lf 7896026205551489900678) (lf 118211661586583) (lf 3408231) (lf 7896026205551489900678)) (node (lf 774711505958748292) (lf 12913153249393488019486) (lf 94561490010140) (lf 774711505958748292)) (node (lf 101717107957911) (lf 1941733) (lf 119860458373196) (lf 101717107957911))) (node (node (lf 11476787339) (lf 14698520779) (lf 139105000128748) (lf 990874387702579222)) (node (lf 50031738740763) (lf 136903762043081) (lf 3416479) (lf 50031738740763)) (node (lf 15637881001) (lf 1859779) (lf 14630469660) (lf 15637881001)) (node (lf 105015911211163) (lf 16040911055) (lf 125358956118106) (lf 105015911211163)))) (node (node (node (lf 1597575) (lf 105015911309487) (lf 9224480056518695862450) (lf 16845832272)) (node (lf 1187857) (lf 44535523106831) (lf 3350935) (lf 120957017243740)) (node (lf 17044242358287) (lf 68725987057755) (lf 102263641554996) (lf 17044242358287)) (node (lf 8707655931444491223180) (lf 13282196222757367775272) (lf 102266124582956) (lf 8707655931444491223180))) (node (node (lf 1171591) (lf 8412634141899923931268) (lf 16712130775) (lf 720658413281001486)) (node (lf 46732801122323) (lf 14430134467) (lf 3211609) (lf 46732801122323)) (node (lf 123705863954585) (lf 139103322218701) (lf 1135026961925505114) (lf 123705863954585)) (node (lf 797232803100295312) (lf 1941675) (lf 138550679928886) (lf 797232803100295312))) (node (node (lf 1384601) (lf 7047159881) (lf 1121531563521802424) (lf 882793497827508244)) (node (lf 14563877015) (lf 9076770979996205891734) (lf 3359083) (lf 14563877015)) (node (lf 8486285992611741450374) (lf 6510338129) (lf 426012) (lf 8486285992611741450374)) (node (lf 9076653869361651925158) (lf 16980484325) (lf 119860592590926) (lf 9076653869361651925158))) (node (node (lf 42334217805837) (lf 14698504387) (lf 1024097) (lf 87971265757210)) (node (lf 102815008776331) (lf 1117015867454570696) (lf 9060384796) (lf 102815008776331)) (node (lf 3959808043) (lf 57731139018789) (lf 15435874332) (lf 3959808043)) (node (lf 1126002723126591642) (lf 130857723297968) (lf 136354475212896) (lf 1126002723126591642)))) (node (node (node (lf 1335443) (lf 105015844192430) (lf 8389566549) (lf 639588119208902668)) (node (lf 10805715087) (lf 100949364644899552838074382) (lf 3490125) (lf 891820484667686980)) (node (lf 88521357615255) (lf 51133398294557) (lf 425991) (lf 88521357615255)) (node (lf 1433647) (lf 16712016101) (lf 11677630510) (lf 1433647))) (node (node (lf 79791760605869320014184452) (lf 56630687948871) (lf 8121147481) (lf 87970460336142)) (node (lf 10201768068) (lf 48933972254741) (lf 3440987) (lf 10201768068)) (node (lf 123156108132496) (lf 53332690034775) (lf 15301910628) (lf 123156108132496)) (node (lf 3959873587) (lf 1859787) (lf 117660227125306) (lf 3959873587))) (node (node (lf 1006739467) (lf 14564270277) (lf 1007707) (lf 972878684514615316)) (node (lf 12416458905) (lf 53332287348821) (lf 3359091) (lf 12416458905)) (node (lf 11879653543) (lf 15101296800) (lf 13825064988) (lf 11879653543)) (node (lf 9076653868811560468630) (lf 16980484269) (lf 1135026961187029076) (lf 9076653868811560468630))) (node (node (lf 774698310208405636) (lf 100344827939109294114947140) (lf 3514795) (lf 882809990904578074)) (node (lf 981871590588432522) (lf 1794139) (lf 138547525812252) (lf 981871590588432522)) (node (lf 11745452171) (lf 9003074085041039229124) (lf 10603626526) (lf 11745452171)) (node (lf 483357) (lf 111830139851395718072385586) (lf 138555109113976) (lf 483357))))) (node (node (node (node (lf 1138821) (lf 434205) (lf 2007219) (lf 16845881504)) (node (lf 81605370651179753903570950) (lf 990904631520952460) (lf 3195149) (lf 12349472928)) (node (lf 1946378261) (lf 1126020867820241098) (lf 963857190736281630) (lf 1946378261)) (node (lf 24741897609229) (lf 108203214782563847118798918) (lf 117658348077086) (lf 24741897609229))) (node (node (lf 303109) (lf 13356277955) (lf 16712114405) (lf 855768600991186956)) (node (lf 10134659219) (lf 53331750412365) (lf 3260753) (lf 10134659219)) (node (lf 105014032031895) (lf 53332555767837) (lf 13825515598) (lf 105014032031895)) (node (lf 131403519221903) (lf 892971) (lf 688180) (lf 131403519221903))) (node (node (lf 1187973) (lf 8486430125394151096454) (lf 136905775456441) (lf 972855591146553358)) (node (lf 118209782210711) (lf 65427317923927) (lf 3375461) (lf 118209782210711)) (node (lf 1351717) (lf 52232909938719) (lf 16912523388) (lf 1351717)) (node (lf 12550824083) (lf 8389501029) (lf 138550948364346) (lf 12550824083))) (node (node (lf 11476770955) (lf 6107553867) (lf 2072701) (lf 81370169344020)) (node (lf 32437673631771) (lf 123709622509769) (lf 3506553) (lf 32437673631771)) (node (lf 15637749925) (lf 811075) (lf 14362001436) (lf 15637749925)) (node (lf 136351858475160) (lf 1958119) (lf 138552827412566) (lf 136351858475160)))) (node (node (node (lf 1138823) (lf 1024029) (lf 2056403) (lf 138001461329958)) (node (lf 6420178585566483398790) (lf 1062970472097415308) (lf 3277083) (lf 118757993939024)) (node (lf 6241361941) (lf 1126020317460381850) (lf 10604306462) (lf 6241361941)) (node (lf 130304007577741) (lf 9076870068535266394278) (lf 837764092583641132) (lf 130304007577741))) (node (node (lf 1613957) (lf 1613893) (lf 8121147447) (lf 87970326233100)) (node (lf 14161207443) (lf 6107603027) (lf 3490133) (lf 14161207443)) (node (lf 855771900802187406) (lf 123709890977997) (lf 1135024762902249558) (lf 855771900802187406)) (node (lf 11879702673) (lf 1941731) (lf 16643981364) (lf 11879702673))) (node (node (lf 1253521) (lf 5436416069) (lf 136904835801273) (lf 855768601528057876)) (node (lf 5972893717) (lf 1108004270019068102) (lf 3457383) (lf 5972893717)) (node (lf 1026913085091496068) (lf 1843297) (lf 11543085084) (lf 1026913085091496068)) (node (lf 105015777091735) (lf 2072813) (lf 138552156323916) (lf 105015777091735))) (node (node (lf 13624270987) (lf 13758980235) (lf 139105000128732) (lf 101165808435226)) (node (lf 85231410240267290920763402) (lf 136903762043033) (lf 3383707) (lf 85231410240267290920763402)) (node (lf 1400875) (lf 1859747) (lf 1135030259721961500) (lf 1400875)) (node (lf 1126004372998078634) (lf 16040714415) (lf 136354072559706) (lf 1126004372998078634)))) (node (node (node (lf 1204363) (lf 105015911309471) (lf 8121131093) (lf 16845832286)) (node (lf 5435957263) (lf 61029271347279) (lf 3490115) (lf 12349472862)) (node (lf 52228882915351) (lf 53332555816989) (lf 113258757996596) (lf 52228882915351)) (node (lf 1062946280693907596) (lf 15638257893) (lf 11543412780) (lf 1062946280693907596))) (node (node (lf 1237127) (lf 1026930679425286276) (lf 16712130743) (lf 720660612304289806)) (node (lf 46732801187861) (lf 14430134419) (lf 3277145) (lf 46732801187861)) (node (lf 123705863954577) (lf 138553499295962) (lf 14630821978) (lf 123705863954577)) (node (lf 1466419) (lf 2056431) (lf 112162668904506) (lf 1466419))) (node (node (lf 1646745) (lf 13490512069) (lf 1121531562716496056) (lf 990879888884596756)) (node (lf 10805780629) (lf 1108004270018969750) (lf 3457387) (lf 10805780629)) (node (lf 8486322024707362447494) (lf 6510288977) (lf 12214255644) (lf 8486322024707362447494)) (node (lf 9076653869361651925142) (lf 15906676941) (lf 123159127523406) (lf 9076653869361651925142))) (node (node (lf 80999653353768227677749252) (lf 14698504331) (lf 991329) (lf 104465953931290)) (node (lf 120407194820747) (lf 1117015867454570648) (lf 117656804573212) (lf 120407194820747)) (node (lf 11745468587) (lf 107598678076773038304280644) (lf 16643981340) (lf 11745468587)) (node (lf 9224227823600260169882) (lf 15973843120) (lf 138553498501216) (lf 9224227823600260169882)))) (node (node (node (lf 1597587) (lf 105015844192414) (lf 7852564565) (lf 720657313635139596)) (node (lf 11879456911) (lf 130855776895174) (lf 3490127) (lf 107758448410692)) (node (lf 88521357615247) (lf 51133398229021) (lf 12214902838) (lf 88521357615247)) (node (lf 97318524510351) (lf 15638241481) (lf 138550143057966) (lf 97318524510351))) (node (node (lf 1187975) (lf 118210990497987) (lf 66528440295513) (lf 87970460450830)) (node (lf 47832447049751) (lf 102762974726248130400632900) (lf 3473755) (lf 47832447049751)) (node (lf 123156108083344) (lf 53332690034767) (lf 15301927012) (lf 123156108083344)) (node (lf 12550856883) (lf 1859755) (lf 9298140900131284402234) (lf 12550856883))) (node (node (lf 1812045835) (lf 15638012101) (lf 1007675) (lf 990893083024130068)) (node (lf 14563942553) (lf 66526426882133) (lf 3473779) (lf 14563942553)) (node (lf 12416524455) (lf 15101264032) (lf 119852807913500) (lf 12416524455)) (node (lf 136901614297257) (lf 15906480301) (lf 14630469716) (lf 136901614297257))) (node (node (lf 918813498284261508) (lf 100344827939107644646129676) (lf 3383707) (lf 104463940059162)) (node (lf 981886983952621714) (lf 104576584825608357357961290) (lf 1089564) (lf 981886983952621714)) (node (lf 12550758563) (lf 9003074085041039229092) (lf 102265185058846) (lf 12550758563)) (node (lf 1024059) (lf 2023669) (lf 137999447851020) (lf 1024059))))) (node (node (node (node (lf 1204357) (lf 1024053) (lf 2056439) (lf 138001998151750)) (node (lf 81605370723245044590043142) (lf 1062962225558880396) (lf 3244301) (lf 120958628397148)) (node (lf 1946378253) (lf 1126020867820241050) (lf 981871589245796382) (lf 1946378253)) (node (lf 3020201997) (lf 131407277777063) (lf 119857371365406) (lf 3020201997))) (node (node (lf 1155205) (lf 14161584323) (lf 16980549861) (lf 101165808320524)) (node (lf 10403094675) (lf 12396644407632502292496) (lf 3375445) (lf 10403094675)) (node (lf 105014032031887) (lf 68725987057693) (lf 13825531982) (lf 105014032031887)) (node (lf 105015105904807) (lf 614443) (lf 14630469684) (lf 105015105904807))) (node (node (lf 1253509) (lf 8486466154191170060422) (lf 136905641238745) (lf 990869989656068110)) (node (lf 6715326495144419672198) (lf 103367511432038389123694614) (lf 3457381) (lf 6715326495144419672198)) (node (lf 55528894341157) (lf 52232909873183) (lf 16912539772) (lf 55528894341157)) (node (lf 3557072917) (lf 7315693645) (lf 113263388508236) (lf 3557072917))) (node (node (lf 13624254603) (lf 13893214411) (lf 8389566557) (lf 720660612841160726)) (node (lf 50029859676187) (lf 136904298930391) (lf 3187075) (lf 50029859676187)) (node (lf 12416589993) (lf 1876195) (lf 1008926169741606940) (lf 12416589993)) (node (lf 136351858360472) (lf 1958095) (lf 9298167939321234718810) (lf 136351858360472)))) (node (node (node (lf 1204359) (lf 3557138461) (lf 2056371) (lf 16845832368)) (node (lf 7600770206283894702214) (lf 1695823) (lf 3195173) (lf 10738188368)) (node (lf 6241361933) (lf 53332555817045) (lf 11543814188) (lf 6241361933)) (node (lf 792728653582860428) (lf 1908841) (lf 1135001672419278892) (lf 792728653582860428))) (node (node (lf 122887) (lf 55531042086981) (lf 7986798679) (lf 104463000649740)) (node (lf 12013756563) (lf 6107619411) (lf 3473751) (lf 12013756563)) (node (lf 855771900802154638) (lf 139103322218715) (lf 14362386518) (lf 855771900802154638)) (node (lf 11879686313) (lf 2056429) (lf 16912449588) (lf 11879686313))) (node (node (lf 1384593) (lf 5973352521) (lf 1121531563521933528) (lf 101165808386068)) (node (lf 10805780631) (lf 972895731106496662) (lf 3506535) (lf 10805780631)) (node (lf 56628540203047) (lf 53332690018385) (lf 11677319196) (lf 56628540203047)) (node (lf 135802505339063) (lf 1941709) (lf 13825114190) (lf 135802505339063))) (node (node (lf 11476885643) (lf 13893198019) (lf 139105000063196) (lf 104464343318554)) (node (lf 102815008776339) (lf 136904298930377) (lf 3277185) (lf 102815008776339)) (node (lf 3154485291) (lf 1876069) (lf 15033171996) (lf 3154485291)) (node (lf 1126004372998078618) (lf 16040927409) (lf 138553095848026) (lf 1126004372998078618)))) (node (node (node (lf 1335435) (lf 105015911243935) (lf 8121131061) (lf 1130522266879852612)) (node (lf 5435957261) (lf 52232238784527) (lf 3375437) (lf 12752191582)) (node (lf 52228882915343) (lf 51133398294605) (lf 425989) (lf 52228882915343)) (node (lf 1062944631225090188) (lf 16712016103) (lf 119858310889516) (lf 1062944631225090188))) (node (node (lf 1368199) (lf 1026932878448541828) (lf 16577781975) (lf 693632414249074702)) (node (lf 83572884127876) (lf 14698569923) (lf 3359067) (lf 83572884127876)) (node (lf 88521290481808) (lf 138553297944780) (lf 15033475168) (lf 88521290481808)) (node (lf 3691421747) (lf 1958091) (lf 113262180548666) (lf 3691421747))) (node (node (lf 1646761) (lf 14564270279) (lf 1121530463204868280) (lf 87970863104020)) (node (lf 12416393365) (lf 1108003719927611542) (lf 3285391) (lf 12416393365)) (node (lf 7046766629) (lf 123709890961569) (lf 12482723868) (lf 7046766629)) (node (lf 9076626847213796245654) (lf 15906676909) (lf 138552290541646) (lf 9076626847213796245654))) (node (node (lf 112711552835723) (lf 1679437) (lf 211114555015264) (lf 990893083426783258)) (node (lf 120409073901723) (lf 1117012018962432152) (lf 125353386082332) (lf 120409073901723)) (node (lf 12550774955) (lf 107598678076771388835266596) (lf 16912449564) (lf 12550774955)) (node (lf 483381) (lf 15973810352) (lf 138553766936676) (lf 483381)))) (node (node (node (lf 1597603) (lf 105015844126878) (lf 7852564533) (lf 828743704692031500)) (node (lf 10805715085) (lf 1071970524325265550) (lf 3178833) (lf 972886377472131142)) (node (lf 105014166282395) (lf 68725718605853) (lf 12483338298) (lf 105014166282395)) (node (lf 105015240155303) (lf 16712016073) (lf 1135009369000722484) (lf 105015240155303))) (node (node (lf 1253511) (lf 118211393167559) (lf 8121032793) (lf 7305793436785970806798)) (node (lf 118207768879251) (lf 102762974726248130400632852) (lf 3490139) (lf 118207768879251)) (node (lf 2885984291) (lf 53332690034719) (lf 1135033558995271782) (lf 2885984291)) (node (lf 12282388643) (lf 2056395) (lf 119859250413626) (lf 12282388643))) (node (node (lf 2885787659) (lf 15638143177) (lf 2072827) (lf 104463537520660)) (node (lf 14564139161) (lf 66526963769429) (lf 3506547) (lf 14564139161)) (node (lf 15637749927) (lf 123709823844512) (lf 123151745450012) (lf 15637749927)) (node (lf 136901614297241) (lf 1957999) (lf 1135030259721961556) (lf 136901614297241))) (node (node (lf 918828891447050372) (lf 121509793849485) (lf 3211529) (lf 104463940173850)) (node (lf 981886983952621706) (lf 104576584816600607743361050) (lf 229383) (lf 981886983952621706)) (node (lf 12550758539) (lf 9003056068993060733092) (lf 112160789856286) (lf 12550758539)) (node (lf 3959857181) (lf 2056437) (lf 137999447867406) (lf 3959857181))))) (node (node (node (node (lf 1335429) (lf 368669) (lf 2023635) (lf 16845635664)) (node (lf 113810124972175) (lf 1062970472097464460) (lf 3260685) (lf 12349341790)) (node (lf 6241361947) (lf 1126020867820175514) (lf 1035914784774340638) (lf 6241361947)) (node (lf 97318390292621) (lf 128108608413863) (lf 123155906297886) (lf 97318390292621))) (node (node (lf 1220741) (lf 13624729795) (lf 2023543) (lf 104464343203852)) (node (lf 10403111059) (lf 12396644407632502259728) (lf 3424597) (lf 10403111059)) (node (lf 720663361889681550) (lf 51132995575837) (lf 119855827861588) (lf 720663361889681550)) (node (lf 11879702701) (lf 109412288176133264657432618) (lf 15033172020) (lf 11879702701))) (node (node (lf 1384581) (lf 8486466157489772093574) (lf 136905641238713) (lf 720660612706942996)) (node (lf 7895918115861830975622) (lf 119311441748119) (lf 3506533) (lf 7895918115861830975622)) (node (lf 88253503491431971867082756) (lf 52232641437727) (lf 10603446300) (lf 88253503491431971867082756)) (node (lf 105015777091763) (lf 7315693613) (lf 13690896460) (lf 105015777091763))) (node (node (lf 10403045515) (lf 13758980291) (lf 1139548161054703836) (lf 87970997321750)) (node (lf 50031738724379) (lf 123709622509721) (lf 3219847) (lf 50031738724379)) (node (lf 15637815465) (lf 1892579) (lf 1135026961187029020) (lf 15637815465)) (node (lf 1531963) (lf 1958063) (lf 123159932829786) (lf 1531963)))) (node (node (node (lf 1335431) (lf 8389042205) (lf 1728691) (lf 138001998348358)) (node (lf 7600842263877932630150) (lf 52232238784583) (lf 3227941) (lf 118757993988184)) (node (lf 1302559) (lf 53332555817037) (lf 11678031918) (lf 1302559)) (node (lf 1062946280693907620) (lf 66527500755045) (lf 11543150636) (lf 1062946280693907620))) (node (node (lf 188423) (lf 918844288368394372) (lf 7986667575) (lf 666610816484802574)) (node (lf 7748434236364146507923) (lf 14698602707) (lf 3490135) (lf 7748434236364146507923)) (node (lf 855771350710796430) (lf 139103053766861) (lf 14362402902) (lf 855771350710796430)) (node (lf 11879686289) (lf 1941707) (lf 119858981978166) (lf 11879686289))) (node (node (lf 1646737) (lf 7047094345) (lf 1121531563521933496) (lf 104464343269396)) (node (lf 12416393367) (lf 1108004270019068054) (lf 3342697) (lf 12416393367)) (node (lf 127005875298467) (lf 6510338137) (lf 138546787024924) (lf 127005875298467)) (node (lf 7010591510958326464662) (lf 1941677) (lf 117661569302606) (lf 7010591510958326464662))) (node (node (lf 1155085) (lf 14698537163) (lf 1024121) (lf 990879889287249946)) (node (lf 120407194820755) (lf 136904298930329) (lf 113258757996572) (lf 120407194820755)) (node (lf 3020251171) (lf 59930430971941) (lf 15301640220) (lf 3020251171)) (node (lf 1126004372998013082) (lf 15973843176) (lf 125359358771296) (lf 1126004372998013082)))) (node (node (node (lf 1597579) (lf 105015642808479) (lf 8389566565) (lf 1130522267014070342)) (node (lf 9731956877) (lf 52232104501263) (lf 3457357) (lf 891820483728162884)) (node (lf 52228882882575) (lf 68725718605909) (lf 1089588) (lf 52228882882575)) (node (lf 1062946280693858444) (lf 15638257833) (lf 138550008840236) (lf 1062946280693858444))) (node (node (lf 1630343) (lf 1026932878649892996) (lf 16577650871) (lf 891800696679612430)) (node (lf 10000416900) (lf 981902380672499858) (lf 3391835) (lf 10000416900)) (node (lf 123156108132504) (lf 138553499295948) (lf 15033171975) (lf 123156108132504)) (node (lf 3959857203) (lf 1958059) (lf 12482936890) (lf 3959857203))) (node (node (lf 7379454317793767374980) (lf 15638012103) (lf 1024123) (lf 104465953882132)) (node (lf 14563877013) (lf 1777753) (lf 3482023) (lf 14563877013)) (node (lf 11342766245) (lf 15101296856) (lf 13690830876) (lf 11342766245)) (node (lf 9076653869361651826838) (lf 16980484301) (lf 1008926169741606996) (lf 9076653869361651826838))) (node (node (lf 112711552868493) (lf 44535388872717) (lf 3260675) (lf 101165405290522)) (node (lf 837756402512576650) (lf 1117015867454455960) (lf 126452897726492) (lf 837756402512576650)) (node (lf 12550791339) (lf 128108474179749) (lf 94568603549726) (lf 12550791339)) (node (lf 483373) (lf 15839592624) (lf 138553901154406) (lf 483373)))) (node (node (node (lf 7158066364012550996100) (lf 105015575691422) (lf 7852433461) (lf 720660612170072076)) (node (lf 11879456909) (lf 130855776895118) (lf 3211601) (lf 118753564754000)) (node (lf 88521357582479) (lf 53332555767885) (lf 13691297868) (lf 88521357582479)) (node (lf 97318524477583) (lf 16712016041) (lf 12482723892) (lf 97318524477583))) (node (node (lf 1384583) (lf 127008023044291) (lf 13872496543863466164312) (lf 882783597659455502)) (node (lf 118208171548823) (lf 102762974726246480931749908) (lf 3162463) (lf 118208171548823)) (node (lf 11208532131) (lf 53332689936415) (lf 15436144742) (lf 11208532131)) (node (lf 12282388627) (lf 1663147) (lf 125356808634426) (lf 12282388627))) (node (node (lf 9597722763) (lf 5302231115) (lf 2056411) (lf 8117450179329202356244)) (node (lf 7969822190145161576596) (lf 103971162662587912732344344) (lf 3252619) (lf 7969822190145161576596)) (node (lf 11879653541) (lf 827491) (lf 138546787287068) (lf 11879653541)) (node (lf 101717040758936) (lf 7449927759) (lf 16643981396) (lf 101717040758936))) (node (node (lf 918828891648401540) (lf 130306960629901) (lf 3227913) (lf 990876586725834778)) (node (lf 981886983751221386) (lf 104576584825607806998102042) (lf 1105948) (lf 981886983751221386)) (node (lf 6862972516324592599178) (lf 9003074083391570215076) (lf 113260301500446) (lf 6862972516324592599178)) (node (lf 8389091381) (lf 2007267) (lf 137999447932950) (lf 8389091381))))))
set_option maxRecDepth 524288 in
private def p12245 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x124c1104039890200e223bc47d0071000623b8000898b08b41e2841b04f601bc0ca814306e90bfe22c82fe85f7116417d42fd88b20bf21bac35f06e90b1e1e782c6867300cc19c408586ce0212250c3cd033100b622e802c88db117436b446b806e1b0a0f1c45d0d5105fe22f81e282f3117c0bc406d80da05fa0a8c03502a1091601b8244848700dc1214247806e091a183c45f060d0c1622f830483e711840f9430b88be0c2a181c45f06050c2622f830886f71174235407d804a01f203dc02500f502de01380b6811f00c404740a3804e028a063c033018d032601980c8811700c4045408d8062023203fc02500fd02d601380b4818b00cc062436586ca0dea1bec36506f90e261b38388829300a40a4414b8052052a117c02b045d08d60158234846700ac1194237805608da0f5c46103d507b623081ec83df11840f741f188c207c21bfc36506fd11a622e846c88cf1174234445588ba119a206c45708a9034622b840c80b30f2402c406b879e0342034c08b00d201ac1e043bb877605f40bd841109130ac4159801e88ab116422d85ba88a7108c1cc844c85a706ec10982d2881b11642f6440b88620f941b383950db108a61148405806e0b32163c1af033107760ee82c687fb10c4167840108a108a621882cd059e08a412143f188a60fec22a40db81b604ea1d9c2ed0b350e2e177835a86f30f94132829e858f076c02b42a58cc618bc148866083b300cc01a81d8854318d431781010c31092e005800d01f109261f284de8463100416384508273098c09c414d829a145a10dc3e5054106861ca809083330f941f9414d840a150a068c0250052069c0b9819081270edc1f9409187c60fba042c3e30715020e21882e5089901661b2842307320de2016c02d0a8600b423081fb0a3900be26b84c4805b17d428883b307e60fc40a684a108160db406883fd080a0e7c2ea860708e2043c1fe8405073e175423086030436112c0168057019e07742ff81a1043200bc2fe8199012602143518230805b024404f809b046217ec2fe849d00b200b427284890105086e1fe84050baa1802068c3fd080a17d4288839f07660fcc0a684a10baa103423086030b62086c10e84510356067402b80d103a9068623081a1043108c615382a5049a092412582750c2e1854111823088ff0a9c23f80388bc7033c02b440b87fa10142fa8511073e0ecc1f9814d0942175420586068b1b06740a8440b8bea14441cf814d07660fcc250858d051a0e5420582468b63087410d81ab03ba015a205c40b0b61175630584e708a1102e205840507fa0a542f18451059e139c06785d48bc7182c17585d58d7e17f22d8c40507fa16c4228860b0c1116c627386088b1b14440a684a107660fcc1cf85f5080a0ff42c685d508a2139c2d884e70c0d17561cf844b0c22182c2d8c28f0c11166e17780568b1b14442c6844b0c1d1636288814d09420ecc1f9839f0bea10141fe84510c0a139e06c85ee89431184250414d876605341f9433981a203120a9c203040e16320a6c511072a0e7c2fa840507fa0ce422884610b8615142ea814d00ae06bc273414d8b3617dc230804b03ba054c2d882190299175623085c3034e139e0fb8596867314441cf85f50a8a182c27385f308be17b41de83b30c120cec19c85d50bc60a6c14f82eb01361ae2273c5f50a220e7c2a2845f0bda112c1de83b305de0b9402b85e301360a7c30983410ba9120e27384828d7f026c02b460d81860752305c0db0bdf028402b451187660fba0a6c14d0c150fc61d983f107320fba250c20503f614421f8c5f5076617bc2508165073e0fc22fac3b309bf0e741f744a187660fcc2f784df0bea0ecc250853b07de0284225835a8bdf137c1fe8405089e0e7c1ce860d0c02028429d44df8bde0e6426f45ef880a0ff422680dd089d137e23085f50b7e07fc2d444a188e217ba0a9c03502a605440ee80070d7d11fe23f84df0941123e26f848e8a7714e429d805681fb037402b40fb81fa004c07d449b8982126a265c4d709951b661208388870708e41c146d7879611a236ac16503c91b4e1c383a089a70f341f743a789a60e9a368c32d08d6100418146cf83761b22362c17707811b06044829e896b13ac25a44e9879613461f283ee85e711840dd86c485e30bc402982f285a710dc06181d8859b0b4c20382cc897b0994360447b88f613441d34157879e055c0c781a702a111e623c84bc896f13a425b46cd84d6099c00f436b803603e21b4c36906d6007a24bc4d7092d1aa619886a88d830f6c36046cb85560c5417d43d586ca0f5436046c9886e030c0e946c7881e0b52256c4cb09ae12b2362c21303d5125625a84eb09291b0e1118242834b028409d4179855e0c1203cc3e700fe01e41e6806502f20f0205cc0270171055e0ac8157031d05fe0d281e9028205fa360c46102ea0f0235fc03502b6015a35ec26907811aee06c81348d7300dc12b80568d6f1ac403d86b587b6063a359c09d02691ac60128078891b139c2464153806a05640a946af88ba0f4421284688147028c05b46a1855e117c350830b04e2090a352c35f083a0f1c35246ad81860b3a355c1290342049a354c3d708d91a9e22f86a08d4b05141ba46a38912139424e46a184de078e157830a83c3078c02881e082731164155831705f504de09b804b0271) (ReplayFast.packedGroup 6 0x87a17ec05f0539039e07382fc81c703a407185688a230b942188660862f0c5c35b449d8166145a249c1110c890d261a4849309390dd628883748c5f18bc38b4719857612ac1fc4717862a183a06fc2e701bd1c5625a82988e2706fc00f470184660a0a37cc0e705310f4e0738584857b0b6c15e4299862a0f4a11cc23905320e0a379c265050d1af61e686bc8dc70c541be4085886a0212028c051009606c22fac1650361157e081866a86fb106c116837d07a70aac1e944c5805e125c26243d384c20bf20cac6f900c206521bec6bf06e90dae1d483b50501096612c823286cb081c101858e842308442af4253802e0daa117c5f503d9088e1b2837d04a6088c1e9822e847f00dc11f801e8d83028409a46b785560bf21f5c033006204b21bcc1bb042607ca14dc3cd07ca09941bc829b00be1a7414242b587d61b0210ac177042a07ca03ec06100f9021e043821a84e30ad41388302853f0f9414f418f879e05d40c7469f81f21ada0b9c173079e0f0226bc1bb03e103e600a801901f1126e23483af09ad0b1623082c4877711841dd4299868a0a62009c04500250e1620d849a86c705741c2430984e20c220cfc09b033d08861b1822084b7058c12d408d812e02321c1c3df070502461e4809089830564260405f80be1c0234ec2530dc50eb604b86f2805b0eb4016446b84a611aa07ec16501f90dde11787130465096e12d83768c87015402783e7036117b621183648bcb0ebc14f4567813e0c4a2b2c0110465156e1d483b7031d0c8618885650ab60c842b345e188620b522eec3e504ca0f341e0419b879a09941bc80698336026c034425f84be09e22ebc4210991173e200840708a108c6166843104620b2a2c1c5cf0b0615fc1a085848b9f175c2e783450bc1175e1a383430ba10f6e1ed82808abf06ec2f64309802e006c15a80f706110c7604e831380c21ac2188c31d061a0c4c188855e865315942eb83290bc915ae321869f05221a721edc3db0d620a0a2aec40108990c7618e856b062e157218ec31d063217720e5c0cf03960312389c3d306c9095612a8056832f0374382418d831a0ec40cb4385870a0f9c0a8437786ee0e82388c25b04651c3e12b82448e1b0374225825d05e91c2e04e807a8e13027435841cd80be025c03d41c7839a071c208408d811a0854379470782c61ae2382c16903c90016002800d00ad1c0e001800b00ad018e031806507811bb61e786ec8e03025c35841a3804a027402b419b8336068c1e046ff809e0134119801d0295067e0cf8151002a023a37ec42502951bee1ec83ff87fe119a37cc18f032a027c03d46f780b601ca37ac00b007601ea379c05f011d014e029805503c91bc606980b8814b029405b46ef810e0a7a2c6c3c5045a1632376c1af07e5177e05985de8dd7035405c436981e603bc1b446e982c2052a373c1a707e51b960b481de8da7095c0ae86d28dc7088c119426f84de0a7a370c09f0d611b7e0e0817b03d51b761e6809d050d036e05080da8db708b40a346d9884218121fbc43303a50fd61fb83a907e90e0e1b083828daf108423640c7819a031a368c2af0595180e21984610c050e4e0af81b081230e4c04846cb82620b9c1ad46c382660d6a35fc02f0975051e0a382790c5f126426345fd836a11f205ec40903e102ae22284410821004e00c8013017a18ba054c0ab01521042045c05f012e1ac403d808d011609941f585fc85170ea41da828485070a2c1d7828284ff09fc13e83c08d6f07040bd81f08d5b034c05a46a981b204ea351c3a9076a0a1a2fec3db0bf9075e04e80da839f075c20481ce8997132c24046a180c201ea046c05f012e0232331c43303a1198615782ce8c6b18d42d5841f0bbd18d620984150b4518be24482ce8c33103c16744db84a6136a2c5c20903f608142c5461782ea185c30240d781ae02e20f7c17503dd185e20181f08c2306ec3084615838607c2309c09d00fd0f861e283e08c2308440bb81f28c1f098413d460981660afa303c42108990eee1dd81ea8c0b0f642334603837610421f4c35304f10e261f4843504820e22300c431089917fe21084508bfb05cc1e043e1845a0dd2162c3bb03e102ee05d8239058905b61f0816c8bf70efc0c945f782ea07aa2fac1f102ee087a2f7c0630d6116c606c805689cb00bc0a344cd845a0aec13c84970951132619885b0896f0f442128454895f11e41fc449b845a139217fc01b04850bde06e82f6855b05940ef429984c60ab426484cd096e126c25782ff0532044416245ed82ee07aa26ec3c509b9139618a84e506e516ee19883588b630f5c22a459b875e1152187c35507e10bee18782fa8b1b051c2a1c2bb0a2312ac26344eb87ae0cbc22a42fb84c20bea273c2ab04c60bea272c2bb09c3129c25c44df855e0c0a26ec22d028d05b60b683a689b7088c122437384c20dca034c03100d1055e01a815680f3009403c44d9804a1ada1c1c42d0705135e22f86d089ab00dc35044cf886e1ab2118c4070461130601a858c897f0594273437388b21b2a0a3c35f06e5008e011814680e70084039447d89d611f2000c4d50001121e26a848689471354251422189820882257c4c1095d12ae26084aa8933130424c43a789ae0e9a253c4e1094d124624884ce8927139425f43f989ba0fe2240c4db07f111f626c83f88443)) (q (ReplayFast.packedGroup 6 0x960e984c103a9002600180330bc5001e1df8284800705340018535000e11cc2a040078a520a8c29c80070a6606741448003008a010c013802b027608443284007804a00ac003851f0012166c291400988b2000c29a82a30a7201ac287838504c612ec0b686d90a19001e15580030a6a0c341518539083610841e2822d04c2002417d8007071a16341a68146800f000c29a82a30a72001c2748522801308b4155830d083612ec25c802f094e137416c82bb071a14b416b8600800f097c24a83848007001c2eb804707960a2400484d10342000a004c047000e175c28f83cb06fa0cb4299852908360e3426e84c709560844209400380d6010c001800900560124047852304860a46148863f0c820a3c31e40478546011c0228043009214ea144c51f045a14a20e8c22d03a106761eb8025005609a41978288822b06740ea4111822a044433341138c76044c318449d838a1a02035c06b09f6083428b4007800e14740fa8516800f12742a08529008a009c023804903ca084428d80070a5a0bd4275451b808a010c01381350c991276294851b028a1502244c41b0b19116e11686a48547109415143d3806e116a194c1870bdd0c461e286da85230c4434d82910d310c4614b82950d2d085610a831106510b7e24186f685bb0b7c16e82e0879f05941e740e381c60f4c2a343ff87fe083c0fe85c287ff15d40ff855487570eac1ff446f8402152a1ffc32503690f3e06c81de87570eac1ff438f8e061ac21bfc4730ae50c96102820b0aa101ae035850c864715d423785728643082c10185ac85a705740a841f78b16165c0fb85c2847f06dc23e421387ce0f3a108c49d09f507662b985df0b5505f62b9856f071e15c20adc2e50c0d0356109821105a61b3c0ad81e501aa1c4a0a7c37f0be611c42fc40d5800e10dc0dd821303b21b3c16980c301ba035407880ed029d05ee05085f481ab084c36780d501ba001c169815b086e06ec0ec80c303e605ec057817d029d0856192831106420c8c2ec414f886e053c11f848882f708540bd8150881700740a7824287770ea42f2421184261b3c0618437081606ec1098007086e07641dd40078422084c36782d302b6001c02281e48817100422482ce800f084c061800705a61b3c0ad8151008610dc20583950e461aa4172855d099d17c61ce839f00ad11561fd840108a9163e1f280370062099414e43cf879e1b9a014c0290e0d1156019803705a901fe03d807f079e018a12ac03704a90c7e1ec845484bf0c7c12f41d18166197a091c1d1024607520bdc1c102f607ca270c0b7014a1852033c12900ce04b20fdc1fb0aaa082c2e14325864a0c820b6c35f02d912061e6843d84d20cac140433f867e174216ec2dd0ba50f1e1b982f7097610f401784dc82db0f1c0b6447987ce069c38c419381f61a840ba819287870cd41ab4183874a060a18dc22d07860c6c08281090532138420942d9863e0b62215c3a107e90b6615482d884df0f941374413855608b418a82be87f310041fd82d485b30b6415d427b845a18bc1f04239885a08e20c1c18304f50fa61b984bb092e098411683c507d20bda1e8c3730d7e0f8208fc2cd023e086a00cc015003203fa064c0c9018a10c4054437f8be617c21bec42108a909d626e822d0c5d06e637880d706b505160a2846f036b16b41018574828b051430785510372167c103858f07a205d41ec827506fe1abc30b84690b5203840ca832d078a050c1be85a4828b0f443078203036a06e4215849b0ad21abc20985550ade0d7c155845909020fe401784790532038430b83e1028a152a307c60f08e6174c0f185568c1f080c39a85a086370c6c30741b9837207e42b04719879a0fca1d3c261074d17ce23985f28d8b118436246bd88be1af2009c03d00250f8620d83e08b370f3438d44dd88361372272c6b900ae116e018821a837311bc0dc425f878a097a0dcc1f9037215d41e584730ba60cb423441b988de06e42b481fd0b4906e6155859b085606e422d8719062a13940fc85750d5e15ba38cc55703fa1682272c41306be1c6411683c509c9166e237859a8e6b078c1e846a3850e0a0c35182670e22134a2cdc3d10b3607f40f185748b3707e42a843d188e6174a1bfc551064e1682151c3d106fd097e11682a304bd07ee0fc81fb0ae904ae10c812a89370cb424d419987960662272c481087a1392183c3e509a50c1618283070802166a399c2e306b51cc616b835a8e330d7c11687188e5f05d40d8472d81ca0a6217ec26505f9066e1f2819a8e57003439542bd88260af2395c03d016905e6157830b02f209a419b472980c21c2a244c48905a10bf61f282fd0d3a0a02393c3b703251c961e781928e27084436f815089bf09a426f419f82b2067a0dec1bd0e251bce201837a8bcf0e34268430384d20c0a17ec2fd0de5174e2b682030b4d161e2c385e7068a174a391c12d0252019c04746c587ce1b122f9c46f0be505ce1f381728e43095c166471f859e0b3415882428e3b0eb4093465982b206c20cdc19b094113ae16d865886070cbc275840106051bce1e686f28e37099414240e981d20a6235bc1090c3d17f621585fc870b0c341c2437f805600a41bf43858676139a17bc2ab0709014e02982f6857b0aa415e4661827e0642060c36107be098c1d340af81820acc057464587ce) (ReplayFast.packedGroup 6 0x9c02f81770112009c0eb8683026604c41fa809303e21024207815305aa00a40c74177863a1ca438c83e30ab6096c1b5405f80be0d5416683f5012605dc014831b04ae13641cb81de80bf017c0e6847909420eb20ebc683004e053c04481d708620ff422881190242100c0f641d78d06075c15442c5839a128427283f2857b02240f78152846b08d40c5c23106360fc20bcc17903150ad636580b885470b941fe40938762024a0bbc3e507760fca084c177017b02f415140ef8d5604a4093821902d2017c07781cc820b0ad408281090c910ad630e81030c4105a60b483ac828305043304077870e0b4a038c07100ed0aa6044815302ea1c92151c2cf04e6103c16242878862004a0f0c1e1016d0a0e15782cd059e10d426a427f8abe1932139c3fb08020b3a124c65b020619d20efc017048501d6141837d00e9043606180bf03bd01de0868076848b09cc122422b886e08aa11ac2eb05d2015a095c3ad025508ae06186190d91054e09d8152827f030c10b871c816f12543264015827e0052044c2030111004e05c80b701ae004a10dc24d05c107e604f832904fd074635480d905e9009e0138320811307e4105859c804f07442e9802701120d920ecc47303b1074610186d701fb11cc2d540ef87ca0eac25e408982ea0f64179849b0d5e1b6430b81e301c206540a1808881230c7c20185f68113022410185a10b4606fc2d440898bd616bc0a285da80e3029414b405985da03f2025c3cd050d009e0fc805903f6174c0f180ef0b7a16dc0e885910b6601c41e5819909a2009c1c681670096098c0d885bf01120ad4048839b043507462dc83d903a2126c2de85c10b3e18d42db842901660c6416d82bd0956138c2f3843e83a30f64013c19909a2059c1e984d1049206841518003010e009c1de404b80961b0a02cc1f903f6174c2da85b90b6e0aa407785bd06820c6427384b9094e01642e083c9057901662eb85b3046a16fc02c822b03a108d611681d1883e167a077c5b7065a09c41818305096e08d42d980ef0b7e0c9c05b81d10b3d142612b83ae82930e64015814907e1132e15484ca82ef05dc39744e587ce0eb219fc1ad00090c4e0d681d3067e0c4a25fc567013e1a842c781d287ef19b427286268203193431281010cd5071e12c8280825b071c09643eb897e18aa1dac09f03120e3a089c05f0225019e1f58066875f0ebc1da83ee86a70d4c34783510d1504561fb8433022913ee1ca82d2892710cc228840303a90d4e1a9834f0d19096e12d83f4852b0e7414a442b8cfa1974080862c80d30f9403484a084bb0f8c12e842a8773037436a43698cd2124c33f425d84ba0fd2145c3cd05150a761dc836902fd01a6034829c835306a40d5805683a706b40d7805680cf019c0e9441588960fd21e4c0b30b3d0a2e14583f2862700cc093429587321594001426784ce0a1a04dc0310135099e133870084e70a541478636824710dc16a840f0246049a047c17f0d4e09cc047417982f20cca097c05f062604ba19ec56d067a15a2060c45901810ef61f286ee832f112c0cb4367877a10520dec3670379058617283c8829305840a4415b8862056a0a3c1470b0d0cee2b68559067615a2275c6910216195226bc5630ad20d042ac44c189ae087a0c5c18b0ca6041c323418b8216062a1edc567052d005600a814109b107060e0801e85eb01340ef4043813e010a04dc09b0085001e1d88006821b041c086861e8317040c337404f8dbe007a025c04f00960bd2089c1130d6e191a03bc629020a19ba03ac07500ee0f6a0c3c18703160f0224ec3af0bf50ea61d48726852f0a5c30d810d0ca50a5e08581090c5109b624e864c848b1a3431c82970d11086e10d826d0489056601a815900ad0cfe01884c0812f00c404b805685f70bec2844147867a0cfa08bc1470afd044e08181050c35044608b81110225045e3198665022e19c2217c2e506b5107e20f860881770aa421780ba89d3038c2bd42778cf219ec13b8622810f021c1df44e58202193a260c09b00ad073e0198035039d12fe0848654895f106c20f85a88387189c084864e81ff10c4390844c800b1c0c00280fe83370eac0cd40ed838603b40f644958212189222bc2ab04c208b41f083d108a6131c1a6849904f1114e116854307c110561d783b504fa018c385441387960fba0dec45d07c60f2c1e0406780ce06f21d3c459074d0fa621882e508a50f7e098813300ad04e622b82ab095e04e21e4c4310da1000e00185f084ab000c12a43bf800613920dec003037903f600180fc86d3000c1b442c580060b120eec00303b90ece00183b28717000c2ea4385800612fa1bec0030d990c6e00186b8803f000c00f40578006015a17ec40908a10bee298852b0a4208e429e42d985ca0d5a151c13107150a3637e84668513106c18d41838746060a13dc30d07d109d620d841284730f7c11c4263878a09d212fc3c504f506fe1e286e2815f06fc0574227879a1a8a112c3cd05f9084620a85fc8413000c12e81670c15076e11287108277082c09d419d806e00cc15785e082db0dcc35f84dc82d3069c02f414d879a06820a3c28d0b0e0cec2c2413b840a08242a4406b83b6198a024c003080e11342e781690b61011e00b801b01fd011606781de8087000c02b80fd02ce113a015c3c9073217b2013c2270e1d))) (q (q (ReplayFast.packedGroup 6 0xfc407680d906b503b62eb81b507ea03bc07681af07e20f341f783b70bae0d6c35d832107e203cc17982ac81e715540ff855081df0d542eb80ef017e03c619084fe81df175c0da40ed87ea0f341f783e706b605ec18740a381460ce2071c1e30099037e019840481bb0d8421684cb0705036e071855481ab158c21485728193038c2aa807f0b79030e1fa870d0d2502fe1ad82ef05da02fc0e9813a817f0d6c1fa844b0d0502f62a585510ad2038407c8299029212ec2b7802f08b5013634f83d902ea185c0ca828d009a057c0c940658ac615842a985590a8e01942b8404f8756013a00cc3ab003102ee1d5818681730eac1b340b787560322057c3ab0d8902ae1d586bc81530eac2ee40638756018a051c3ab0151022e1d5808a81370eac0554079875601e2047c3ab078102361d5841080cb01942568382811303942bc408786920a9a03fc0e509d101f62b183430ad101de20182fc80eb08b4148406d8756180c223849280cf0c340334069883204e2033c41b08ad0126200804880cb0d1c05d405f8836114a02ac1890725013e04f81f900fd009e1d4818d093a0f540a540198b36099426d8068802b10dc0ea4005800a1b5c00c4005804e0064002801501b2013c1728133008e030c09081190dca020c20181ed0111013e0138005002a074406a8088808f10c41668273059e00dc07f80488033001400a80d90e0a1b541fa4015804e001400a804705ca0062023c0470dae00140298014808f001400a80dd004e011c21882e5050e112422582e902f2013c14b806107ea0ab402186e101aa067406d404f804e005402382e9000a1124172843101ba0ccc22f82af033a0a74027816501360ab4086812c809f011c00a84150009011e00280150033065c1dc83f4802b0d6c0514013802a0542002c027000a017c032801300fa009c03280d5000a017c02a80130936006402384370186021403382170796119c20183f90c1a01dc036804f075e06f40124013804e019402a84370186004c03a8113024d01d6013800500be019406180b680ab017c013800500ca015406183d90332134416381ad0d960efc18d82e305990156002806500be009c03a84370026126c02a807d823a021a02ac0d5008e10dc06180df00aa0494033405587b20d6c17180d5008e006406d80c300aa0fcc1fa8363024501d6013805f000a019421b801300fa01d4043c22b0d920d543794075804e001402f80650df610dc061801300ea01f4043813107b2085c04682e306aa0dec201845507f218340e9814100ee0fd2046c065004e001406182730c09021e09980c308ba023c03d807f05c60d5400b83e3011a0dea03ec0c3025204fc0804075886e030c26483310806109422a827307f21b2430682e30d3a102c03a811d06b101d6057807480cb009c002805f010a01940cc83cb09a21b2c1e9816700fa04cc104831b023d01f60cc83cb09a2059c365835b05c6021c12086af0741019603e80650232017c0028027016f0f2c234835504e6119a032c00500ca185c02f807d026202e409983cb020a184c35884c90662005c1358425038e0d5a032c05f00fa04c405c8105000a017c03e806506aa02dc30983d908d102de00281e300bd0196002845d00fa017c1ab83310c261bec3858065026202e40b982190ce6040c32b408d84860fe203ec05f004e02dc002808d014a02140f085bb05ce0b8c03e86a10dea074c02686ed0c0a109412e40b786b6017e00286d700be174a051c3530ba5023604680a304fd02360028027011a02dc0098100816f00141fd846c811b049c094808d0256073435583d70589023e061827309921814309407d8b7601f2042c43105ca17fa02fc473040616aa02ac3f507e6095c1f18242809f10dc06186af07960fd41f984670802100c306815d0da60974168402987be10ba002c005017a009c0278005014602fc019802900aa02dc2b3873303a501560138005009e02fc014835b05c60c4c0a9404f8052009c00280bf034a00140518027017e00cc014814f02f202dc04f8567035a08d2002c00501de04c401480a1004e0154027811d0112054c0d685f704aa1024363404f809e03cc12481070216192202ac04f06ae0012027c02901de02840028131004e0d541668037009e08f41ef81a902ce0c1c26883bb0236023c19a404f804e00140778355059a00dc02a811d00be08ec04480ed01e2013a02fc027000a03bc1aa82cd006e00a409881d302a50156013800501de0d541668055066a05fc284828280ab009c00280ef06aa0b3401b80290142017c02a81090111017e1e68355059a00dc13980a102620f7c0e981590352059c0af84d304460ebc04283b70d3a1c7c02f8285086e086409740f38de203be044802701aa001415a82a303c20014077802700520ad41ad82e30d96027c2b384bf035a06240e9816904aa1a1c13682450a2503be013808901aa001401482b501de040206dc1af067d00160138029029e0a1c1fe80db05d60ba40bc800501ea0ccc10a8684800b05e4079829707b6027c35081ad09be0012079c43106660cdc15780f3033a0c041e682d503a606843708177077a000c1834177879a11ac1424029804e075c3418131026600a4172818b073e0fc2014c683005202f608c8121057900a601482a880bf0b3401b80bc8053075c34181330262) (ReplayFast.packedGroup 6 0x4a00dc4ff000a00f401d803f0082006c00e824b004a1bd41c7832f0121009627f801b007a003405a803b026a070a00ec01b007a003427f80b5007604d400581ef0d620fda00dc6d70035004e01d803d026a00c40198012803700f41e58035006600fc0f2801b037607541fd8466803700fc01e81e5001a13fc05a803b026a191413f83cb08ba13fc01d800b049607a4055808f00f60c040384017878a005a00cc0ad038203da00bc2ab04c21332008c5770af208342a3400f8a8e15a41a285588013051c08b400385ca0d6c001808305ca0fc406c84010012028415684cf0d7500261fa800385ca001c1ca839f073a004400c800902c2144400184d504860b640538017003a0cb41ad870b01ee033436080270276172a004c019000e17240038029000e00642e380110afa0fa41ce8237001e0e7c1ca82e5005a1084042835b0dd60e1435d81990132002411485c505920d1403c40198022001c1f4839d046e003c1cf839505ca00b4012801900561084042835b01b20e140d1809303320024114840f0566072c021804d006e006a021c0fb04ee01fc06d4037809a07cc1b280bc805700940038029866a0b62012c007073a0e5417281610a2213540088003048609c4196835b019a1ca436080930e4a00940a9854a804b081c100813b0a9d006e2c98561041a168a001c511001e10bc13780cd0132000a00cc2e5000e006421083c28033001c1f4839d046e003c1cf839508620b94016845106ae0024158842f0716012419a80990332090c2f485d100ea176a008c00f073a0e7c014400988620b9404682cf019e072400486c3016d003e17280de800f003c003802b073a0e7c2eb832100220bbc2208445089613fc1ef80430d05004627f83df06b5003e015801108820d6c0168007005600442038431004a110c204800f0732175c00c801a804b0f3413283e50942018c05d86e08037006c18e80248037160c00d4019879a09a421e832b06161c4418e83090426087c2fb401180220d6c00c8011001e00ac1ce839f029a00b40cd803680330044003800f00560f340168019065609f4045829f06b6160c04e804501f6092c0578003043e036434a4045801e004400c832b005a0d6c003808b04fa0a7c2c185d70d66036403b801b004b08bc0fb401b8426087c34a401986ae0046003802b079a0bbc225801104d210f419582950dba027c3414011800e00ac1ce82ef001e111401680a305ca004402184a10b06030a008c5d701a2001c015839f073a0bbc04b82e5071a05340168011001a163c17d82b70b06026c0d9801906aa1494125801b06d21194297853f04720374293401b8a0e1404282850306c210b40344019812e092c009c1110a15001e007802b073a0e7c1cc838d029a00b4113832b002600641ad802507be066c01b801b000e019200dc0d30d5a1b0400d8711051500de1148045019a031417f8230800f087c016819b073a0e642c180070e22094c2154007805a066c2c1821f000e0a2c1c28077085607ac07d402580560e6411385d70656004c008858f0e220c8406f872b006e00c426b84f100f213ba00cc3e70e3206ac009802b06b6006402380df019a000a00cc02b073211e414d801306b6003c1ce839f071a05342eb815309fe0f7c032401380560e640778226801f00ac1ce839f0bae015400783df0025003e02a800f00560e640a683cd0bae00b4012835b05ca035c00c8227065602fc2c183eb0ae9009602a800f086600ac1ce839f07320e340a6802d00b20cac1aa819b0de201b402b81dd009203342498077059e091c2c180c7004a067c08a801d01f21c4402582a1017216042e680810b31031e38c828b07ce1c4400e82d280db10cc016805906aa066c007802b073205341e685d701421c64049828b07ce11ac38881db0dfe0b2c00d801d0322031c27d806d03ed0166007802b073a0e641e6826680ab175c078400f801e0d6c02a858f006a0044019843300560e641c6814d0bae0b94386825903aa12040d981bb081a0c8427c84f309ee13d427884ef082e037202ac5d7001e004e05f81b4801f00ac1ce839f029a027402c8055001e0ecc02b81dd019a004c24940b980f215fc33b80e50ba101e614882a5057215aa025c5690ac615642b882390a8d003e02c80550e3200ac1cc8011001e0d54388836a801f002c007805900aa024c04e802b0732012c37484d880b30274016847900f10156219802b073a0e7c0a68055071600cc007805905ca1c340e7802503760874035c00509fd0166219802b00aa0fb4016845102f602ec05c835680ab00ac1f6802d088a013c1ab404b806600d4249402b879a0fd41d780ed00960a040158041002208cc079842306ed00ae1d780ed00960fd401580550866027c1e683ef07ce0edc02c840301ea06c42fa831d0cb201ac0f881d50242087207ac3f5075e03b4025809f035a03fa02ac02b07ea0ebc076804b013e0f3414083ef07ce03d402a85ed020206b41d983cf07e104063218233002e1c2202ac09f00a901662268059089d03fe1d9835681eb0fd41d780ed00960f341408041002203cc2f6823281e700f401f8041076900ae1fa83af01da012c1e6828106ba0bbc17680f3007e004412c83b5005503ce1fa80ed06ba0bbc17681d3075e012c1e68281013e0ecc0af85ed0466005c37040ed81de)) (q (ReplayFast.packedGroup 5 0x3c03e8389000605f200cc01d0045005e000802300320dc400b84a50036171c2ab82ab0632107a00dc017094a0064011802b038a09d200bc0310046079c1ff8023036e10741af8459055611f400080210032009c25a86f906e60c54130836f071a0be41ec801b08f60e042b880250ac60e2419d855902b60a4c2b9843b002d00961c085710582068406a401b8046006401384b5036e10741af8459055611f437c816b02e2153401083d9062a0aac000837100460dbc0a1841d00360aec25484970e2e01bc0d381908037109c1c682d70876181c2b94019804a0e9401684b50032171c2ab82ab0632039a00cc02d004a0e941d18023036e00840c08001083a00ac25a835f08b20aac116831500ce06fc1f0825f07a21be423e801b098e0b0c21d8499095609e401480950032086a012c025055600c60158022804b008c0db841d06be1164016802508f900b601184c3004e0f84015c1fd0ac1009e0fe8556804b008c0fe8557004607f425a800106be116413083c508f61584116831500ce0f8412f83d101d2017c26382510586126413c80950526021a010c02306ca11ba000c01f0046000400ec2030aad00061558023083a0d7c22c8261045a0c541e2826302da137424483110986131c126834d096a12ac14c82750052107c02d80b1003a14dc00084b309160b741a182c3047e03aa00ec02309ba131c25582750162098c26184b50532016c11683150556107c0b6848904c21074188834d049a0b5c1e2835f08b20be427e800109da122c1e1873108c6038422c82f908ea10e4108847d0aa606dc0758555021e0134308800f003a0662000c0950042128c24382a700e60a4c147847b044205bc00040238b42168c01184dd098612d401340238b4200942d180230976009e14c8551000a0222011c38d06da168c25783c5062a08b413085150a3200bc24b83e104f21c5c0aa8095049e009c02e8183004612342478477090a00a403984a5000a12d43968578804f168c11683c5092e1c5c130831504f2025401783e1004e0d2c1b684af0a2a14641af83a707ba0a4c153847f0826127c2d68483051200a425284b5062e061437b402985560c54116827501960aea013c34b078a168c18a822d04c2145428c837302da0bdc1e884bb097205541288497094e09e438b8275012a032c23b8039091a1244011847f01820f1c1c84023827a060c01140258b4600942d085a706da12bc18a82f706a2005a012c5a7069e169c2d1827b0b41007e2b082030b45007602886c08037106c1ba82ba80330b7c258401382ea13040f7400b80160062006c01f001713fc1058545001a006c005806b01ee) (q (ReplayFast.packedGroup 4 0x80c1bf40038ba6000600282f90d5e000400182030b51001624d80050ad216941068594800b084c0dc849b0bb600140718569000e02cc2d2400781f603240034005893600142b44007843a192a001c56f0ad2000600181fb0002078c17c80010006001c002807f026e117417c80fb0ce2066c0044007800615440fa85548007001c001800b0645001e001800b0aea000400384710ad9002e36b80030ae61cd400040038002000c0f183208007000c000836d05f2002c1998225001d002e001800106da0a6c00280110dae039417c8005001204dc2e98671014a076432a4003800a1184000836d05f205d40548003034e06b400b8009026e003c36c80130d3e13841f584eb0ba6094c030814b009e003400583e3014e17dc0ab8353043e014c00a82f0801f001409b82f90012007c18c800e802f001417c80e30641000e002836d05f2005c1fa81630005005e00081750d69003e199869080071a7c0a54001803e006418a822d0556005c01182f900021554002841f01921c54252400180320c5411682ab0046107400084bb097200bc25383e1038a0afa000c02102ea006418a826105560004011837305320384001800f000a0de42a98205028a15d436c8572801f05d41168547083e083c254858907b21312001c38d06da0be408780e5067a) (ReplayFast.packedGroup 1 0x20c94001400180020c82001c57500031b5c000800301fa174a001c6d70006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12245 : (runProg 5 (evenMask 217) (s12245,get4 s12245 0) p12245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h30 h32 h63 h64 h78 h90 h96 h104 h106 h111 h120 h127
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u31 := (R u64 (R u32 (R u30 Z1610 30) 32) 64)
  have u28 := (R u64 (R u32 (R u30 Z1619 30) 32) 64)
  have u24 := (R u64 (R u32 (R u30 Z1621 30) 32) 64)
  have u16 := (R u64 (R u32 (R u30 Z1622 30) 32) 64)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s12245 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u32 (R u30 Z1511 30) 32),(R u121 Z2933 121),(R (R Z6308 u16 16) u28 28)⟩,⟨Z301,(R Z1971 u104 104),Z3359,(R (R Z7400 u16 16) u28 28)⟩,⟨Z657,Z2330,(R Z4084 u106 106),Z657⟩,⟨Z1076,Z2618,(R (R (R Z5020 u63 63) u106 106) u127 127),Z1076⟩⟩,⟨⟨(R u4 (R u1 Z36 1) 4),Z1680,(R u121 Z2973 121),(R Z6768 u28 28)⟩,⟨(R u68 Z377 68),(R (R Z2028 u104 104) u111 111),Z3691,(R u68 Z377 68)⟩,⟨Z737,Z2360,Z4548,Z737⟩,⟨Z1163,Z2716,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1163⟩⟩,⟨⟨(R u68 Z163 68),Z1808,Z3086,(R Z7013 u111 111)⟩,⟨Z535,Z2189,Z3763,Z535⟩,⟨(R u65 Z849 65),Z2412,(R (R Z4726 u63 63) u127 127),(R u65 Z849 65)⟩,⟨(R u121 Z1279 121),(R u117 Z2752 117),(R (R Z5585 u63 63) u127 127),(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z206 65),(R u53 Z1879 53),(R u121 (R u117 Z3149 117) 121),(R Z7155 u111 111)⟩,⟨Z599,Z2267,Z3861,Z599⟩,⟨(R u68 Z1010 68),(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z4867 u63 63) u78 78) u106 106) u127 127),(R u68 Z1010 68)⟩,⟨(R (R Z1442 u90 90) u96 96),(R u53 Z2822 53),(R (R Z5795 u63 63) u127 127),(R (R Z1442 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 (R u30 Z1515 30) 32),(R u121 Z2938 121),(R (R Z6340 u16 16) u111 111)⟩,⟨Z327,Z1975,Z3382,(R (R Z7468 u16 16) u104 104)⟩,⟨(R u30 Z669 30),Z2346,Z4116,(R u30 Z669 30)⟩,⟨Z1114,Z2660,(R (R Z5056 u63 63) u127 127),Z1114⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u65 Z1700 65),(R u57 Z3002 57),(R Z6789 u16 16)⟩,⟨(R u65 Z427 65),(R u57 Z2086 57),Z3712,(R u65 Z427 65)⟩,⟨(R Z754 u111 111),Z2367,(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z754 u111 111)⟩,⟨(R u120 Z1215 120),(R u117 Z2737 117),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u120 Z1215 120)⟩⟩,⟨⟨(R u68 Z167 68),(R u4 Z1825 4),Z3094,(R Z7057 u28 28)⟩,⟨Z544,Z2230,Z3786,Z544⟩,⟨(R Z911 u90 90),(R Z2426 u63 63),(R (R Z4752 u78 78) u90 90),(R Z911 u90 90)⟩,⟨Z1370,(R u120 (R u117 Z2780 117) 120),(R (R Z5686 u63 63) u127 127),Z1370⟩⟩,⟨⟨(R u65 Z213 65),(R u117 Z1905 117),(R (R Z3206 u94 94) u128 128),(R Z7287 u111 111)⟩,⟨Z615,Z2276,Z3875,Z615⟩,⟨(R u68 Z1016 68),(R u121 (R u117 Z2550 117) 121),(R (R (R Z4882 u63 63) u78 78) u127 127),(R u68 Z1016 68)⟩,⟨Z1487,(R u117 Z2844 117),(R (R Z5827 u63 63) u127 127),Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1590,(R u121 Z2945 121),(R (R Z6512 u28 28) u104 104)⟩,⟨Z334,Z1984,Z3613,(R (R Z7483 u16 16) u111 111)⟩,⟨Z716,Z2351,(R Z4260 u90 90),Z716⟩,⟨Z1125,(R Z2691 u56 56),(R (R Z5114 u63 63) u127 127),Z1125⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1761,(R u121 Z3028 121),(R Z6902 u16 16)⟩,⟨Z450,(R u121 Z2123 121),Z3726,Z450⟩,⟨Z791,Z2388,Z4644,Z791⟩,⟨(R Z1229 u96 96),(R u117 Z2741 117),(R (R Z5508 u63 63) u127 127),(R Z1229 u96 96)⟩⟩,⟨⟨(R u68 Z171 68),(R u4 Z1838 4),(R Z3101 u128 128),(R Z7074 u16 16)⟩,⟨(R u68 Z581 68),Z2239,Z3801,(R u68 Z581 68)⟩,⟨Z966,(R u64 Z2462 64),(R (R (R (R Z4798 u63 63) u78 78) u90 90) u127 127),Z966⟩,⟨Z1389,(R u117 Z2784 117),(R (R Z5731 u63 63) u127 127),Z1389⟩⟩,⟨⟨Z248,(R u117 Z1914 117),(R u64 (R u32 Z3280 32) 64),(R (R Z7304 u16 16) u111 111)⟩,⟨Z639,(R Z2289 u106 106),(R (R Z4012 u78 78) u106 106),Z639⟩,⟨(R u53 Z1038 53),Z2576,(R (R (R Z4897 u63 63) u78 78) u127 127),(R u53 Z1038 53)⟩,⟨(R Z1498 u94 94),(R (R u120 Z2907 120) u128 128),(R (R Z5851 u63 63) u127 127),(R Z1498 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1601 u96 96) u127 127),(R u57 Z2952 57),(R Z6728 u111 111)⟩,⟨(R u68 Z365 68),Z2003,Z3677,(R Z7800 u111 111)⟩,⟨Z732,Z2355,(R (R (R Z4311 u63 63) u90 90) u127 127),Z732⟩,⟨Z1129,(R u120 Z2703 120),(R (R (R Z5276 u63 63) u106 106) u127 127),Z1129⟩⟩,⟨⟨(R u4 Z158 4),Z1782,(R u64 Z3058 64),(R (R Z6940 u16 16) u104 104)⟩,⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z2151,Z3737,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R Z808 u78 78) u96 96),Z2402,(R (R Z4690 u63 63) u127 127),(R (R Z808 u78 78) u96 96)⟩,⟨(R u57 Z1248 57),(R u117 Z2747 117),(R (R Z5558 u63 63) u127 127),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z176 1),(R u68 Z1859 68),(R u57 (R u53 Z3122 53) 57),(R Z7123 u28 28)⟩,⟨(R u68 Z589 68),Z2243,Z3833,(R u68 Z589 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z4858 u63 63) u78 78) u127 127),(R u68 Z1002 68)⟩,⟨Z1393,(R u117 Z2788 117),(R Z5766 u106 106),Z1393⟩⟩,⟨⟨(R Z275 u78 78),Z1945,Z3337,(R Z7362 u31 31)⟩,⟨(R Z647 u78 78),Z2295,(R Z4044 u78 78),(R Z647 u78 78)⟩,⟨(R u117 Z1065 117),Z2607,(R (R (R Z4951 u63 63) u90 90) u127 127),(R u117 Z1065 117)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R u57 Z2929 57),(R (R Z5872 u63 63) u127 127),(R u32 (R u30 Z1503 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u32 (R u30 Z1512 30) 32),(R u121 Z2934 121),(R (R Z6316 u16 16) u31 31)⟩,⟨Z303,(R Z1972 u104 104),Z3373,(R (R (R Z7423 u16 16) u24 24) u28 28)⟩,⟨(R u30 Z658 30),(R Z2342 u111 111),Z4088,(R u30 Z658 30)⟩,⟨Z1082,Z2634,(R (R Z5028 u63 63) u127 127),Z1082⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),(R u65 Z1689 65),(R u121 Z2974 121),(R Z6770 u31 31)⟩,⟨(R u65 Z415 65),Z2032,Z3692,(R u65 Z415 65)⟩,⟨Z743,Z2361,(R (R Z4550 u63 63) u127 127),Z743⟩,⟨Z1165,(R u53 Z2725 53),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1165⟩⟩,⟨⟨(R u68 Z164 68),Z1814,Z3087,(R Z7028 u111 111)⟩,⟨Z538,Z2195,Z3775,Z538⟩,⟨Z864,Z2414,(R (R Z4730 u63 63) u127 127),Z864⟩,⟨(R u121 Z1280 121),(R u53 Z2758 53),(R (R Z5586 u63 63) u127 127),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z207 65),(R u53 Z1885 53),Z3158,(R (R Z7160 u104 104) u111 111)⟩,⟨Z602,Z2273,Z3863,Z602⟩,⟨(R u68 Z1012 68),(R u57 (R u53 Z2524 53) 57),(R (R (R Z4875 u63 63) u78 78) u127 127),(R u68 Z1012 68)⟩,⟨(R (R Z1443 u90 90) u96 96),(R u120 (R u117 Z2833 117) 120),(R (R Z5816 u63 63) u127 127),(R (R Z1443 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u32 (R u30 Z1516 30) 32),(R u121 Z2940 121),(R Z6416 u31 31)⟩,⟨Z328,(R Z1976 u104 104),Z3446,(R (R Z7474 u16 16) u104 104)⟩,⟨(R u30 Z671 30),(R Z2347 u111 111),(R (R Z4120 u63 63) u127 127),(R u30 Z671 30)⟩,⟨Z1118,Z2661,(R Z5074 u90 90),Z1118⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1712,(R u57 Z3003 57),(R (R Z6790 u16 16) u111 111)⟩,⟨(R u65 Z428 65),(R u57 Z2089 57),Z3713,(R u65 Z428 65)⟩,⟨(R Z755 u111 111),Z2376,Z4616,(R Z755 u111 111)⟩,⟨(R u120 Z1218 120),(R u117 Z2738 117),(R (R (R Z5416 u63 63) u90 90) u127 127),(R u120 Z1218 120)⟩⟩,⟨⟨(R u68 Z168 68),(R u4 Z1831 4),Z3098,(R Z7059 u31 31)⟩,⟨(R u4 Z561 4),(R Z2236 u111 111),Z3789,(R u4 Z561 4)⟩,⟨(R Z914 u90 90),Z2454,(R (R (R Z4767 u63 63) u78 78) u127 127),(R Z914 u90 90)⟩,⟨Z1373,(R u120 (R u117 Z2781 117) 120),(R (R Z5707 u63 63) u127 127),Z1373⟩⟩,⟨⟨(R u65 Z214 65),(R u117 Z1907 117),(R (R Z3207 u94 94) u128 128),(R (R Z7296 u16 16) u28 28)⟩,⟨Z620,Z2278,Z3881,Z620⟩,⟨Z1023,(R u121 (R u117 Z2551 117) 121),(R Z4887 u78 78),Z1023⟩,⟨(R Z1495 u94 94),(R u117 Z2848 117),(R (R Z5836 u63 63) u127 127),(R Z1495 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1591,(R u57 Z2949 57),(R (R Z6524 u28 28) u111 111)⟩,⟨(R u4 Z341 4),Z1985,Z3629,(R (R (R Z7640 u24 24) u28 28) u111 111)⟩,⟨Z718,Z2352,(R Z4272 u90 90),Z718⟩,⟨(R Z1126 u94 94),(R u120 Z2693 120),(R (R (R Z5156 u63 63) u106 106) u127 127),(R Z1126 u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R Z1762 u106 106),(R u121 Z3029 121),(R Z6917 u16 16)⟩,⟨Z459,(R u121 Z2125 121),Z3729,Z459⟩,⟨Z793,(R (R Z2397 u78 78) u106 106),(R (R Z4646 u63 63) u127 127),Z793⟩,⟨Z1235,(R u117 Z2743 117),(R (R Z5531 u63 63) u127 127),Z1235⟩⟩,⟨⟨(R u68 Z172 68),(R u68 Z1848 68),(R Z3103 u128 128),(R Z7078 u16 16)⟩,⟨(R u68 Z583 68),(R Z2240 u111 111),Z3806,(R u68 Z583 68)⟩,⟨Z968,(R u64 Z2471 64),(R (R (R Z4812 u63 63) u78 78) u127 127),Z968⟩,⟨Z1390,(R u117 Z2785 117),(R (R Z5737 u63 63) u127 127),Z1390⟩⟩,⟨⟨Z249,(R u117 Z1917 117),(R u64 (R u32 Z3283 32) 64),(R (R Z7344 u28 28) u31 31)⟩,⟨Z640,(R Z2291 u106 106),(R Z4016 u78 78),Z640⟩,⟨(R u117 Z1053 117),Z2581,(R (R (R Z4902 u63 63) u78 78) u127 127),(R u117 Z1053 117)⟩,⟨Z1499,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R Z5852 u63 63) u127 127),Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1602 u96 96) u127 127),(R u57 Z2954 57),(R Z6733 u16 16)⟩,⟨(R u68 Z366 68),(R (R Z2024 u104 104) u111 111),Z3686,(R (R Z7805 u104 104) u111 111)⟩,⟨Z733,Z2357,(R (R Z4366 u63 63) u127 127),Z733⟩,⟨Z1158,(R u120 Z2704 120),(R (R Z5312 u63 63) u127 127),Z1158⟩⟩,⟨⟨(R u68 Z160 68),Z1793,Z3060,(R (R Z6943 u16 16) u111 111)⟩,⟨Z512,Z2157,Z3738,Z512⟩,⟨(R (R Z810 u78 78) u96 96),Z2403,(R (R Z4692 u63 63) u127 127),(R (R Z810 u78 78) u96 96)⟩,⟨(R u121 Z1274 121),(R u117 Z2748 117),Z5564,(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z180 1),(R u68 Z1860 68),(R u57 (R u53 Z3123 53) 57),(R Z7124 u28 28)⟩,⟨(R u68 Z590 68),Z2245,Z3839,(R u68 Z590 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R Z4860 u78 78) u106 106),(R u68 Z1004 68)⟩,⟨Z1429,(R u117 Z2789 117),(R (R (R Z5767 u63 63) u106 106) u127 127),Z1429⟩⟩,⟨⟨(R Z276 u78 78),Z1949,Z3341,(R (R Z7364 u31 31) u104 104)⟩,⟨(R Z648 u78 78),Z2316,(R (R (R Z4046 u63 63) u78 78) u127 127),(R Z648 u78 78)⟩,⟨(R u117 Z1067 117),Z2608,(R (R Z4978 u63 63) u127 127),(R u117 Z1067 117)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R u121 Z2930 121),(R Z5972 u16 16),(R u32 (R u30 Z1504 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 (R u30 Z1513 30) 32),(R u121 Z2935 121),(R Z6324 u16 16)⟩,⟨Z306,(R Z1973 u104 104),Z3375,(R (R Z7440 u16 16) u28 28)⟩,⟨(R u30 Z660 30),(R Z2344 u111 111),Z4092,(R u30 Z660 30)⟩,⟨(R u30 Z1093 30),Z2646,(R (R Z5035 u63 63) u127 127),(R u30 Z1093 30)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R u65 Z1694 65),(R u121 Z2977 121),(R (R Z6782 u16 16) u28 28)⟩,⟨(R u65 Z418 65),(R Z2054 u56 56),Z3707,(R u65 Z418 65)⟩,⟨Z745,Z2364,(R (R Z4552 u63 63) u127 127),Z745⟩,⟨Z1166,(R u53 Z2735 53),(R (R (R Z5396 u63 63) u90 90) u127 127),Z1166⟩⟩,⟨⟨(R u68 Z165 68),Z1815,Z3092,(R Z7031 u111 111)⟩,⟨Z540,Z2215,Z3780,Z540⟩,⟨Z882,Z2416,(R (R Z4732 u63 63) u127 127),Z882⟩,⟨(R u30 Z1305 30),(R u53 Z2759 53),(R (R Z5662 u63 63) u127 127),(R u30 Z1305 30)⟩⟩,⟨⟨(R u65 Z208 65),(R u117 Z1900 117),(R u64 Z3170 64),(R Z7173 u16 16)⟩,⟨Z603,Z2274,Z3866,Z603⟩,⟨(R u68 Z1013 68),(R u121 (R u117 Z2538 117) 121),(R Z4876 u78 78),(R u68 Z1013 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R u120 (R u117 Z2835 117) 120),Z5821,(R (R Z1446 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u30 Z1517 30),(R u121 Z2941 121),(R (R Z6452 u24 24) u28 28)⟩,⟨Z329,Z1977,Z3489,(R (R (R Z7476 u16 16) u104 104) u111 111)⟩,⟨(R u30 Z672 30),Z2349,(R (R Z4186 u63 63) u127 127),(R u30 Z672 30)⟩,⟨(R Z1123 u94 94),Z2666,(R Z5086 u90 90),(R Z1123 u94 94)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z1729,(R u57 Z3013 57),(R (R Z6853 u31 31) u111 111)⟩,⟨(R u65 Z430 65),(R u57 Z2095 57),Z3721,(R u65 Z430 65)⟩,⟨(R Z756 u111 111),Z2377,(R (R Z4618 u63 63) u127 127),(R Z756 u111 111)⟩,⟨(R u120 Z1221 120),(R u117 Z2739 117),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u120 Z1221 120)⟩⟩,⟨⟨(R u68 Z169 68),(R u4 Z1836 4),(R Z3099 u128 128),(R (R Z7071 u16 16) u28 28)⟩,⟨(R u68 Z577 68),(R Z2237 u111 111),Z3791,(R u68 Z577 68)⟩,⟨Z935,Z2459,(R (R (R Z4783 u63 63) u78 78) u127 127),Z935⟩,⟨Z1374,(R u120 (R u117 Z2782 117) 120),(R (R (R Z5716 u63 63) u106 106) u127 127),Z1374⟩⟩,⟨⟨(R u65 Z218 65),(R u117 Z1909 117),(R (R Z3208 u94 94) u128 128),(R (R Z7298 u16 16) u31 31)⟩,⟨Z637,Z2285,Z3890,Z637⟩,⟨(R u53 Z1027 53),Z2560,(R (R (R Z4888 u63 63) u78 78) u127 127),(R u53 Z1027 53)⟩,⟨(R Z1496 u94 94),(R u120 Z2892 120),(R (R Z5837 u63 63) u127 127),(R Z1496 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1593,(R u57 Z2950 57),Z6612⟩,⟨(R u4 Z347 4),Z1986,Z3671,(R (R (R Z7702 u28 28) u31 31) u111 111)⟩,⟨Z720,Z2353,(R (R (R Z4309 u63 63) u90 90) u127 127),Z720⟩,⟨(R Z1127 u94 94),(R u120 Z2697 120),(R (R Z5171 u63 63) u127 127),(R Z1127 u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R Z1763 u106 106),(R u121 Z3039 121),(R Z6929 u111 111)⟩,⟨(R (R Z490 u90 90) u106 106),(R u121 Z2126 121),Z3733,(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z2399 u78 78) u106 106),(R (R Z4670 u63 63) u127 127),(R (R Z805 u78 78) u96 96)⟩,⟨(R u57 Z1239 57),(R u117 Z2744 117),(R (R Z5541 u63 63) u127 127),(R u57 Z1239 57)⟩⟩,⟨⟨(R u68 Z173 68),(R u68 Z1853 68),(R Z3104 u128 128),(R (R Z7079 u16 16) u111 111)⟩,⟨(R u68 Z586 68),(R Z2241 u111 111),Z3823,(R u68 Z586 68)⟩,⟨(R u4 Z986 4),Z2493,(R (R (R Z4825 u63 63) u78 78) u127 127),(R u4 Z986 4)⟩,⟨Z1391,(R u117 Z2786 117),(R (R Z5752 u63 63) u127 127),Z1391⟩⟩,⟨⟨Z264,Z1924,(R u64 (R (R Z3285 u56 56) u63 63) 64),(R Z7349 u28 28)⟩,⟨Z641,(R Z2292 u106 106),(R Z4028 u78 78),Z641⟩,⟨(R u117 Z1058 117),Z2585,(R (R (R Z4903 u63 63) u78 78) u127 127),(R u117 Z1058 117)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R Z5862 u63 63) u127 127),(R u32 (R u30 Z1501 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1603 u96 96) u127 127),(R u57 Z2955 57),(R Z6737 u28 28)⟩,⟨(R u68 Z371 68),(R Z2026 u104 104),Z3689,(R Z7824 u111 111)⟩,⟨Z734,Z2358,(R (R Z4418 u63 63) u127 127),Z734⟩,⟨Z1160,(R u120 Z2709 120),(R Z5338 u90 90),Z1160⟩⟩,⟨⟨(R u68 Z161 68),Z1796,(R u64 Z3069 64),Z7009⟩,⟨Z523,Z2159,Z3739,Z523⟩,⟨(R u1 Z817 1),Z2405,Z4704,(R u1 Z817 1)⟩,⟨(R u121 Z1276 121),(R u117 Z2749 117),(R (R Z5565 u63 63) u127 127),(R u121 Z1276 121)⟩⟩,⟨⟨(R u1 Z181 1),(R u68 Z1864 68),(R u121 (R u117 Z3136 117) 121),(R (R Z7142 u31 31) u111 111)⟩,⟨(R u68 Z592 68),Z2254,Z3840,(R u68 Z592 68)⟩,⟨(R u68 Z1006 68),(R (R Z2506 u104 104) u128 128),(R (R Z4861 u78 78) u106 106),(R u68 Z1006 68)⟩,⟨Z1430,Z2806,(R Z5772 u106 106),Z1430⟩⟩,⟨⟨(R Z279 u78 78),Z1959,Z3352,(R (R Z7367 u31 31) u111 111)⟩,⟨(R Z649 u78 78),Z2320,(R (R (R Z4047 u63 63) u78 78) u127 127),(R Z649 u78 78)⟩,⟨(R u117 Z1069 117),Z2610,(R (R Z5001 u63 63) u127 127),(R u117 Z1069 117)⟩,⟨(R u30 Z1506 30),(R u121 Z2931 121),(R Z6044 u16 16),(R u30 Z1506 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 (R u30 Z1514 30) 32),(R u121 Z2937 121),(R (R Z6328 u16 16) u104 104)⟩,⟨Z316,(R Z1974 u104 104),Z3376,(R (R (R Z7441 u16 16) u28 28) u111 111)⟩,⟨(R u30 Z662 30),(R Z2345 u111 111),Z4104,(R u30 Z662 30)⟩,⟨Z1105,Z2649,(R (R Z5041 u63 63) u127 127),Z1105⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u65 Z1698 65),Z2999,(R (R Z6784 u16 16) u31 31)⟩,⟨(R u65 Z424 65),(R Z2055 u56 56),Z3710,(R u65 Z424 65)⟩,⟨(R Z753 u111 111),Z2366,(R Z4560 u106 106),(R Z753 u111 111)⟩,⟨(R u120 Z1212 120),(R u53 Z2736 53),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u120 Z1212 120)⟩⟩,⟨⟨(R u68 Z166 68),Z1816,Z3093,(R Z7053 u16 16)⟩,⟨Z541,Z2219,Z3782,Z541⟩,⟨Z885,Z2419,(R (R (R Z4750 u63 63) u78 78) u127 127),Z885⟩,⟨Z1368,(R u53 Z2760 53),(R (R (R Z5671 u63 63) u106 106) u127 127),Z1368⟩⟩,⟨⟨(R u65 Z212 65),(R u117 Z1903 117),(R Z3205 u128 128),(R (R Z7199 u16 16) u111 111)⟩,⟨Z609,Z2275,Z3868,Z609⟩,⟨(R u68 Z1015 68),(R u121 (R u117 Z2544 117) 121),(R Z4881 u78 78),(R u68 Z1015 68)⟩,⟨Z1447,(R u120 (R u117 Z2836 117) 120),(R (R Z5822 u63 63) u127 127),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u30 Z1519 30),(R u121 Z2944 121),(R Z6508 u28 28)⟩,⟨Z330,Z1982,Z3491,(R (R Z7480 u16 16) u111 111)⟩,⟨Z705,Z2350,(R (R Z4250 u63 63) u127 127),Z705⟩,⟨(R Z1124 u94 94),Z2668,(R (R (R Z5087 u63 63) u90 90) u127 127),(R Z1124 u94 94)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R Z1760 u106 106),(R u57 Z3015 57),(R Z6898 u111 111)⟩,⟨Z436,(R u121 Z2121 121),Z3722,Z436⟩,⟨(R Z757 u111 111),Z2382,(R (R Z4620 u63 63) u127 127),(R Z757 u111 111)⟩,⟨(R u120 Z1224 120),(R u117 Z2740 117),(R (R Z5487 u63 63) u127 127),(R u120 Z1224 120)⟩⟩,⟨⟨(R u68 Z170 68),(R u4 Z1837 4),(R Z3100 u128 128),(R (R Z7073 u16 16) u31 31)⟩,⟨(R u68 Z580 68),(R Z2238 u111 111),Z3800,(R u68 Z580 68)⟩,⟨Z958,(R u64 Z2460 64),(R (R Z4797 u78 78) u90 90),Z958⟩,⟨Z1388,(R u120 (R u117 Z2783 117) 120),(R (R Z5724 u63 63) u127 127),Z1388⟩⟩,⟨⟨Z228,(R u117 Z1911 117),(R u64 (R u32 Z3277 32) 64),(R Z7303 u16 16)⟩,⟨Z638,Z2287,(R Z4008 u78 78),Z638⟩,⟨(R u53 Z1030 53),Z2573,(R (R (R Z4893 u63 63) u78 78) u127 127),(R u53 Z1030 53)⟩,⟨(R Z1497 u94 94),(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R Z5842 u63 63) u127 127),(R Z1497 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1596,(R u57 Z2951 57),Z6636⟩,⟨(R u68 Z361 68),Z1995,Z3675,(R Z7797 u104 104)⟩,⟨Z723,Z2354,(R (R (R Z4310 u63 63) u90 90) u127 127),Z723⟩,⟨(R Z1128 u94 94),(R u120 Z2699 120),(R (R Z5192 u63 63) u127 127),(R Z1128 u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R Z1764 u106 106),(R u121 Z3041 121),(R Z6939 u16 16)⟩,⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z2131 u106 106),Z3735,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z2400 u78 78) u106 106),(R (R Z4671 u63 63) u127 127),(R (R Z807 u78 78) u96 96)⟩,⟨(R u57 Z1242 57),(R u117 Z2745 117),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u57 Z1242 57)⟩⟩,⟨⟨(R u68 Z174 68),(R u68 Z1854 68),(R u57 (R u53 Z3110 53) 57),(R (R Z7119 u28 28) u31 31)⟩,⟨(R u68 Z587 68),Z2242,Z3830,(R u68 Z587 68)⟩,⟨(R u68 Z999 68),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z4848 u63 63) u78 78) u127 127),(R u68 Z999 68)⟩,⟨Z1392,(R u117 Z2787 117),(R Z5761 u106 106),Z1392⟩⟩,⟨⟨Z270,Z1937,Z3323,(R (R Z7350 u28 28) u111 111)⟩,⟨(R Z646 u78 78),(R Z2294 u106 106),(R Z4032 u78 78),(R Z646 u78 78)⟩,⟨(R u117 Z1064 117),Z2602,(R (R Z4920 u63 63) u127 127),(R u117 Z1064 117)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R Z5868 u63 63) u127 127),(R u32 (R u30 Z1502 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1604 u96 96) u127 127),(R u57 Z2956 57),(R Z6764 u16 16)⟩,⟨(R u68 Z372 68),(R (R Z2027 u104 104) u111 111),Z3690,(R (R Z7834 u104 104) u111 111)⟩,⟨Z736,Z2359,(R (R Z4510 u63 63) u127 127),Z736⟩,⟨Z1161,(R u120 Z2710 120),(R (R (R Z5339 u63 63) u90 90) u127 127),Z1161⟩⟩,⟨⟨(R u68 Z162 68),Z1805,(R Z3076 u28 28),(R Z7010 u104 104)⟩,⟨Z526,Z2161,Z3750,Z526⟩,⟨(R u65 Z840 65),Z2410,(R (R Z4708 u63 63) u127 127),(R u65 Z840 65)⟩,⟨(R u121 Z1277 121),(R u117 Z2751 117),(R (R Z5576 u63 63) u127 127),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z202 65),(R u53 Z1874 53),(R u121 (R u117 Z3148 117) 121),Z7148⟩,⟨Z595,Z2264,Z3854,Z595⟩,⟨(R u68 Z1008 68),(R u57 (R u53 Z2512 53) 57),(R (R Z4866 u78 78) u106 106),(R u68 Z1008 68)⟩,⟨(R (R Z1441 u90 90) u96 96),(R u53 Z2818 53),(R (R (R Z5787 u63 63) u106 106) u127 127),(R (R Z1441 u90 90) u96 96)⟩⟩,⟨⟨(R Z280 u78 78),Z1970,Z3353,(R Z7392 u111 111)⟩,⟨(R Z650 u78 78),Z2321,(R (R (R Z4048 u63 63) u78 78) u127 127),(R Z650 u78 78)⟩,⟨Z1070,Z2611,(R (R Z5011 u63 63) u127 127),Z1070⟩,⟨(R u30 Z1507 30),(R u121 Z2932 121),(R Z6176 u16 16),(R u30 Z1507 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12245 ok12245)
