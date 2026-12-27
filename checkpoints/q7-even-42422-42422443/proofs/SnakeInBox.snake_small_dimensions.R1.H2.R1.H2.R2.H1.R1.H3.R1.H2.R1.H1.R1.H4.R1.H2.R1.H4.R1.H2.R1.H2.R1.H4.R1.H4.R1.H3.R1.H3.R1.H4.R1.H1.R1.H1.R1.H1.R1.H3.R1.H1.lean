import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s38152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 211114689265784) (lf 1044917583901818902) (lf 90117)) (node (lf 122606218043535) (lf 12482723845) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200551866551) (lf 116561923440716) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610379350219) (lf 103360737280056) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1006739467) (lf 3375405) (lf 8191345248612301635616) (lf 1006739467)) (node (lf 3825541159) (lf 10604118062) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 9372081016405773746266) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280612) (lf 5682263784414951669772) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1543675923) (lf 3473749) (lf 936853181466918968) (lf 1543675923)) (node (lf 26941189365777) (lf 9371864818334892130348) (lf 26941189365777) (lf 26941189365777)) (node (lf 122609573945543) (lf 1022408384407977998) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958091) (lf 8191020979543525720078) (lf 1958091) (lf 1958091))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 117659824472116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 117112149942421) (lf 1130524463084568602) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 8191075026037589147668) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335431) (lf 3326217) (lf 792718200571035674) (lf 1335431)) (node (lf 1319071) (lf 1117010363385823237) (lf 1319071) (lf 1319071)) (node (lf 97322144410151951708749891) (lf 9150621000632472748108) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 121510733455565) (lf 936852083230507068) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 9887652990688889487364) (lf 3522869) (lf 8117414159328276348964) (lf 9887652990688889487364)) (node (lf 3154485291) (lf 954876381304094798) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 9150621013826612281444) (lf 13758980235) (lf 13758980235)) (node (lf 131407277777095) (lf 7305586270103599759372) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801122323) (lf 3195229) (lf 7674737350748855124028) (lf 46732801122323)) (node (lf 12282405043) (lf 9372080991117006307372) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092566125297806) (lf 1022405086275698708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389500973) (lf 8117288046444081840142) (lf 8389500973) (lf 8389500973))) (node (node (lf 102815008776339) (lf 94568604295212) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559987) (lf 1144013269855240244) (lf 105016045559987) (lf 105016045559987)) (node (lf 47834326425623) (lf 990879885596262432) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800679) (lf 8191147083631627206676) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1613957) (lf 3277077) (lf 7231871362397781671968) (lf 1613957)) (node (lf 55528894341157) (lf 16643981319) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 1144027563506401358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1576312102422495310) (lf 1022425980218163268) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 9961593105863934074886) (lf 3309885) (lf 8560136018197622521894) (lf 9961593105863934074886)) (node (lf 33538393350157) (lf 16644292728) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301387) (lf 127558583541864) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454227497) (lf 6936714439023520940044) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10256777027746147745798) (lf 3457383) (lf 8191345269503022563398) (lf 10256777027746147745798)) (node (lf 64325255864341) (lf 14362001454) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027440272) (lf 1022405086409916438) (lf 14027440272) (lf 14027440272)) (node (lf 7449927727) (lf 990869989521555470) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805747853) (lf 11543814188) (lf 10805747853) (lf 10805747853)) (node (lf 12685107373) (lf 139650191573046) (lf 12685107373) (lf 12685107373)) (node (lf 972895731106496662) (lf 1022438072698765348) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2040024) (lf 8191345242015231868948) (lf 2040024) (lf 2040024)))) (node (node (node (lf 598033) (lf 3277089) (lf 999887084515164192) (lf 598033)) (node (lf 1368103) (lf 1144050653720461432) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 119861129461846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144036915530023070) (lf 1044959922079203408) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 5435957261) (lf 3293511) (lf 8117414165925346115632) (lf 5435957261)) (node (lf 6936768500368374268044) (lf 98967589650476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1022425976460066828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893027) (lf 7674692288364302270476) (lf 893027) (lf 893027))) (node (node (lf 2214797335) (lf 3408241) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930791) (lf 1144052852273938478) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 1130524462816133142) (lf 1744981) (lf 1744981)) (node (lf 111225344864161882050265136) (lf 6493929535256949604372) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 88521357615255) (lf 12080021509) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091061) (lf 119859250413626) (lf 16980091061) (lf 16980091061)) (node (lf 136354006204568) (lf 124806381371440) (lf 136354006204568) (lf 136354006204568)) (node (lf 139105000063164) (lf 6493992586751244533782) (lf 139105000063164) (lf 139105000063164))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 8191210135125922136086) (lf 548871)) (node (lf 8191075032088930599054) (lf 927853682484691020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819341489) (lf 9371927886321861476428) (lf 12819341489) (lf 12819341489)) (node (lf 9224371956933029675210) (lf 124808529051704) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 9597722763) (lf 3522861) (lf 7010555471708161441828) (lf 9597722763)) (node (lf 7046766629) (lf 98966650617908) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 138553766936676) (lf 5973352521) (lf 5973352521)) (node (lf 128108474179749) (lf 6493920523659648335884) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812127763) (lf 3178841) (lf 990899676335603768) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 7896161321232462676012) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609573945487) (lf 846754801915494414) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056395) (lf 6493929531958414721038) (lf 2056395) (lf 2056395))) (node (node (lf 1270064574753816586) (lf 3441021) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11511025036863824265240) (lf 12080513076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510330671253) (lf 1022408385615937568) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131093) (lf 7231862348601457147924) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597579) (lf 3260685) (lf 8191147086930162090010) (lf 1597579)) (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 9372062994310682837068) (lf 13624729795) (lf 13624729795)) (node (lf 14832853197) (lf 990895278759051324) (lf 14832853197) (lf 14832853197))) (node (node (lf 9887797121270329483268) (lf 3522871) (lf 8117504231320823922724) (lf 9887797121270329483268)) (node (lf 11611234467) (lf 1135020366399242318) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 9298276031209849946212) (lf 14698504387) (lf 14698504387)) (node (lf 1071984270166999238) (lf 7674539165976971395084) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 83418980840614172431630340) (lf 3277151) (lf 8117504245614475083838) (lf 83418980840614172431630340)) (node (lf 12550856883) (lf 1144014369366392878) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434573) (lf 124804502323220) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676909) (lf 7674584203072756809742) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073868939) (lf 1294469) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029098) (lf 112162400469046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103367511432038389123694614) (lf 1044959918857977888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798647) (lf 972858889278521364) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 319495) (lf 3211543) (lf 8560036935707285307424) (lf 319495)) (node (lf 95119098552483) (lf 17046741118) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907840311491) (lf 8412697198885266473044) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612375) (lf 1130524465903140932) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 711647915559436422) (lf 3359043) (lf 8191210143922015158310) (lf 711647915559436422)) (node (lf 90673421238057828838834188) (lf 126454441312358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 1130485979237498892) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 6494001588452941152268) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118209782161559) (lf 3211625) (lf 118209782161559) (lf 118209782161559)) (node (lf 93091568025198314593337364) (lf 1135026961187029038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 1022413882503069718) (lf 6107603027) (lf 6107603027)) (node (lf 17114718439) (lf 7305766415188206534670) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832377997) (lf 1144008872278605868) (lf 14832377997) (lf 14832377997)) (node (lf 12685107381) (lf 9371981917422762115126) (lf 12685107381) (lf 12685107381)) (node (lf 66526426882133) (lf 124805710282790) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040507) (lf 693636809745448982) (lf 1040507) (lf 1040507)))) (node (node (node (lf 79791760605869320014184452) (lf 3178789) (lf 8560145022098342395936) (lf 79791760605869320014184452)) (node (lf 88859811084653856798556166) (lf 810742501530304556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 136353804124246) (lf 118211393151171) (lf 118211393151171)) (node (lf 843875) (lf 1022439175968505948) (lf 843875) (lf 843875))) (node (node (lf 9731956877) (lf 3457357) (lf 8117450194722365145136) (lf 9731956877)) (node (lf 8707709974640019669132) (lf 9297969755648862617644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 1022435872064864268) (lf 52232238784583) (lf 52232238784583)) (node (lf 909355) (lf 8560145011103226118156) (lf 909355) (lf 909355))) (node (node (lf 3825410069) (lf 3539313) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 102266661453876) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 1022407285701640218) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 8559964871516177481748) (lf 974947) (lf 974947))) (node (node (lf 105014166282391) (lf 1026919680013271092) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705591) (lf 12483166266) (lf 69823216705591) (lf 69823216705591)) (node (lf 52233044189211) (lf 1022424879364341808) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089087) (lf 7231871356900223533078) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 8560226081394077073430) (lf 286739)) (node (lf 1318945) (lf 1144026463994478599) (lf 1318945) (lf 1318945)) (node (lf 104466222547104) (lf 136353133035596) (lf 104466222547104) (lf 104466222547104)) (node (lf 9224371956382669815962) (lf 138003473989688) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 10403045515) (lf 3457327) (lf 8117360116132747804708) (lf 10403045515)) (node (lf 11342766245) (lf 1026920781202620470) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 138553901154406) (lf 5302231115) (lf 5302231115)) (node (lf 1062975421309026468) (lf 8191020978444014092300) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14161191059) (lf 3293529) (lf 990910671452045368) (lf 14161191059)) (node (lf 11879686313) (lf 125355869110316) (lf 11879686313) (lf 11879686313)) (node (lf 122609439694991) (lf 1022431474152505358) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194661) (lf 6493947546356924235790) (lf 7584194661) (lf 7584194661))) (node (node (lf 10671579275) (lf 3359103) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 8486529193584326639668) (lf 1531963) (lf 1531963)) (node (lf 990909030104334484) (lf 124805307629600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389566517) (lf 7010510426915794632724) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 6125057710773940551712) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 15436128358) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 119860592590926) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 1044959920737026108) (lf 16980353237) (lf 16980353237))) (node (node (lf 11611021453) (lf 3277113) (lf 7674638259462424887334) (lf 11611021453)) (node (lf 12550758539) (lf 14362591318) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 9298276032309361573990) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 720652909951582220) (lf 1908841) (lf 1908841))) (node (node (lf 14295408787) (lf 3375461) (lf 8191345265104976052286) (lf 14295408787)) (node (lf 12550824083) (lf 1144026463994478638) (lf 12550824083) (lf 12550824083)) (node (lf 12396576851988690042896) (lf 1022425976996937748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1135037413527748780) (lf 7305658328797149446158) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12684894363) (lf 126454441500774) (lf 12684894363) (lf 12684894363)) (node (lf 9224227823600260169882) (lf 117659958689846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610110881991) (lf 846766896543399972) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528440295481) (lf 7674701299961603538964) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1368199) (lf 3326231) (lf 7674638256163890004000) (lf 1368199)) (node (lf 125905692598437) (lf 1135032459349426276) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 14227996756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140202699612319) (lf 1022438074980466758) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 927828394254614662) (lf 3227973) (lf 8560226090190170095654) (lf 927828394254614662)) (node (lf 103915460059277) (lf 94565516558380) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 1022408384273760268) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108608659625) (lf 7305703363693911605260) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 118209782210711) (lf 3342697) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 16912449582) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916739) (lf 1022420479572934678) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913489) (lf 7305793436785970806798) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832607381) (lf 1089582) (lf 14832607381) (lf 14832607381)) (node (lf 12685058221) (lf 9372080996614564446262) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043093) (lf 1022424878693253158) (lf 136903762043093) (lf 136903762043093)) (node (lf 2089211) (lf 6493974572352735019030) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187973) (lf 3309861) (lf 8191237162221244547104) (lf 1187973)) (node (lf 819747502366670982) (lf 94568604106796) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 963883583311200390) (lf 1144031961552912470) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892579) (lf 5460875833932270125068) (lf 1892579) (lf 1892579))) (node (node (lf 10805715085) (lf 3457359) (lf 8191246178216592326704) (lf 10805715085)) (node (lf 34637904994319) (lf 837764096207568940) (lf 34637904994319) (lf 34637904994319)) (node (lf 43435743043599) (lf 1044959917515800588) (lf 43435743043599) (lf 43435743043599)) (node (lf 109412288176133264657432618) (lf 8560226075896518934540) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5973155865) (lf 3473779) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 9371864822732938641460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 124804904976410) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 811059) (lf 7674539170375017906196) (lf 811059) (lf 811059))) (node (node (lf 122608365609119) (lf 1144013270325116980) (lf 122608365609119) (lf 122608365609119)) (node (lf 1432213954964668462) (lf 8486529196882861523002) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 52232909905947) (lf 1022431476434206768) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204511707358) (lf 792716001547780118) (lf 140204511707358) (lf 140204511707358))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 6493974574551758274586) (lf 1335429)) (node (lf 19327623184) (lf 14228185172) (lf 19327623184) (lf 19327623184)) (node (lf 12752126112) (lf 1026932872743518284) (lf 12752126112) (lf 12752126112)) (node (lf 68725718605901) (lf 882808887701962812) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 13624369291) (lf 3309873) (lf 936838887815708708) (lf 13624369291)) (node (lf 15637749925) (lf 1144016570537721914) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 17046683760) (lf 6107521035) (lf 6107521035)) (node (lf 57731273252903) (lf 6051207673089068548108) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013756563) (lf 3440987) (lf 7969849227131725791292) (lf 12013756563)) (node (lf 3691421747) (lf 138550008840236) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491791) (lf 1022439170734014478) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389501029) (lf 6493974567954688507918) (lf 8389501029) (lf 8389501029))) (node (node (lf 14698111123) (lf 3473791) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 1035926877858742324) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 65427317923927) (lf 1022424878290599968) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523817079) (lf 7231916391796985692180) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 565253) (lf 3326223) (lf 7674584212968361459744) (lf 565253)) (node (lf 1351717) (lf 917511) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 138552290541646) (lf 55531042054213) (lf 55531042054213)) (node (lf 52232909938767) (lf 1022431477373730878) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1171471) (lf 3440955) (lf 1044926379994841126) (lf 1171471)) (node (lf 24741897609229) (lf 1144034162723766362) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 138001326563388) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243913) (lf 8117288045344570212364) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14295670933) (lf 3506533) (lf 8191246189211708604484) (lf 14295670933)) (node (lf 33538661834773) (lf 1144027563506122798) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858316945) (lf 1022438071625023508) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584211023) (lf 7674638246268285353998) (lf 7584211023) (lf 7584211023))) (node (node (lf 14832328853) (lf 138549069406332) (lf 14832328853) (lf 14832328853)) (node (lf 68723570860077) (lf 126456051843126) (lf 68723570860077) (lf 68723570860077)) (node (lf 118211661586583) (lf 1022425978070679588) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 8191237155624174780436) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335877) (lf 3277083) (lf 882793492458700832) (lf 335877)) (node (lf 8412490009117514285188) (lf 1144040758115811430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 9298185950421209350228) (lf 1630279) (lf 1630279)) (node (lf 140202699514015) (lf 990906273875329104) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 3288473615) (lf 3162439) (lf 990888681219227696) (lf 3288473615)) (node (lf 103915728511117) (lf 7600869300864496861228) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 846753702403866636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542568) (lf 8560081960708442816524) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7896026205551489900678) (lf 3457387) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 99517749035156) (lf 1135033558256893998) (lf 99517749035156) (lf 99517749035156)) (node (lf 14430134419) (lf 1022431474689376278) (lf 14430134419) (lf 14430134419)) (node (lf 7584161873) (lf 8117504219226196017166) (lf 7584161873) (lf 7584161873))) (node (node (lf 990895282853200020) (lf 139647037456430) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16980091053) (lf 113262180548666) (lf 16980091053) (lf 16980091053)) (node (lf 136354006221012) (lf 1022438072832983078) (lf 136354006221012) (lf 136354006221012)) (node (lf 8389566557) (lf 7674566193072293806102) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1384593) (lf 3227943) (lf 8191246169420499304480) (lf 1384593)) (node (lf 1035927981061849222) (lf 113260301500462) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930430971973) (lf 639588116658765836) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 14027071633) (lf 3342673) (lf 8560226095687728234544) (lf 14027071633)) (node (lf 91277957943850287122137102) (lf 7896125292435443646508) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 1022401787338113038) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941707) (lf 6493920524759159963662) (lf 1941707) (lf 1941707))) (node (node (lf 10805780629) (lf 3408249) (lf 10805780629) (lf 10805780629)) (node (lf 104465887019174) (lf 8043735278220454035508) (lf 104465887019174) (lf 104465887019174)) (node (lf 121510599237843) (lf 1022424877887946778) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056403) (lf 7231844334202947633172) (lf 2056403) (lf 2056403))) (node (node (lf 105014032031887) (lf 1035927978779656246) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292319) (lf 9372062984415078187066) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357895706) (lf 1130524464560963632) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523849849) (lf 8117360108436166410262) (lf 8523849849) (lf 8523849849)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8117414151631694954518) (lf 155653)) (node (lf 122608365592727) (lf 12483338298) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200551866527) (lf 9371900864724097204300) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610379350171) (lf 124807186710584) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1812045835) (lf 3391789) (lf 8560280130087163756576) (lf 1812045835)) (node (lf 7046766631) (lf 139648580960302) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 126459138850916) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076771388835266596) (lf 5903624713299868942348) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812111379) (lf 3490133) (lf 990896377800671288) (lf 1812111379)) (node (lf 62125695688749) (lf 113261241024556) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967751) (lf 792711606386950158) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958059) (lf 5682272792713718054926) (lf 1958059) (lf 1958059))) (node (node (lf 50031738707987) (lf 3375485) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813353) (lf 119858847760436) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510599237829) (lf 1022439171539320858) (lf 121510599237829) (lf 121510599237829)) (node (lf 137454121795762) (lf 8560009907512451268628) (lf 137454121795762) (lf 137454121795762)))) (node (node (node (lf 1597575) (lf 3178765) (lf 7305703371390492999706) (lf 1597575)) (node (lf 1319065) (lf 14630821978) (lf 1319065) (lf 1319065)) (node (lf 13356277955) (lf 1135019264605814860) (lf 13356277955) (lf 13356277955)) (node (lf 139103053766869) (lf 1022431477239513148) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 9887797105876965343236) (lf 3408183) (lf 7674701308757696561188) (lf 9887797105876965343236)) (node (lf 3020251171) (lf 963883580558852174) (lf 3020251171) (lf 3020251171)) (node (lf 13893198019) (lf 9298194966416557129828) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777063) (lf 7674521151578461880332) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801155093) (lf 3342685) (lf 8117459208518689669180) (lf 46732801155093)) (node (lf 12550840499) (lf 1144013269854748718) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092566125265038) (lf 1022407285298987028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315497005) (lf 8191075022739054264334) (lf 7315497005) (lf 7315497005))) (node (node (lf 102815008776331) (lf 10604306478) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559963) (lf 9298276004821570879540) (lf 105016045559963) (lf 105016045559963)) (node (lf 65427317907527) (lf 1022438072430329888) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800663) (lf 8560081965106489327636) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1105927) (lf 3293461) (lf 7674593220167616217120) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 16644104312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 117661971955796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1576329145188302926) (lf 1022431477776384068) (lf 1576329145188302926) (lf 1576329145188302926))) (node (node (lf 9961593105863866925062) (lf 3162431) (lf 7305766428382346068006) (lf 9961593105863866925062)) (node (lf 33538124849165) (lf 16912728188) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 1022395190134030348) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738633) (lf 7674584201973245181964) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84023517546404981246148614) (lf 3506535) (lf 8191345275000580702288) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 1135024762163740718) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027423888) (lf 1130491477466808342) (lf 14027423888) (lf 14027423888)) (node (lf 8523735119) (lf 999877188910514190) (lf 8523735119) (lf 8523735119))) (node (node (lf 12684894357) (lf 11543830572) (lf 12684894357) (lf 12684894357)) (node (lf 1548475) (lf 8486529194683838267446) (lf 1548475) (lf 1548475)) (node (lf 999917878962077846) (lf 1022439172210409508) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16712007896) (lf 5903651740395191353366) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 335897) (lf 3293473) (lf 1044923081459957792) (lf 335897)) (node (lf 30239724216359) (lf 1144050653854679160) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 125358687682646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144036915261587614) (lf 1022438076188426328) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 3288604689) (lf 3342663) (lf 8191201142220318539824) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 8412526040109193527340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 936825694951440396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893003) (lf 8191201122429109239820) (lf 893003) (lf 893003))) (node (node (lf 3825410071) (lf 3441009) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930775) (lf 100067638165556) (lf 34638441930775) (lf 34638441930775)) (node (lf 51132995624981) (lf 1022439171270885398) (lf 51132995624981) (lf 51132995624981)) (node (lf 958563) (lf 675621311724306452) (lf 958563) (lf 958563))) (node (node (lf 88521357615247) (lf 12080685108) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091053) (lf 9298140900131284402234) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 846773493613166640) (lf 1794139) (lf 1794139)) (node (lf 139104999932092) (lf 738672806019235862) (lf 139104999932092) (lf 139104999932092))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 7674728322658879438870) (lf 155659)) (node (lf 8191210140627843104918) (lf 13691297868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819341473) (lf 125358016593996) (lf 12819341473) (lf 12819341473)) (node (lf 9224371956933029675162) (lf 138002668585016) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 10403029131) (lf 3359023) (lf 7231916400593078714404) (lf 10403029131)) (node (lf 3825606697) (lf 1135006072748081204) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 139653278580836) (lf 7047094345) (lf 7047094345)) (node (lf 1062977070778040516) (lf 666609714423037964) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10134659219) (lf 3211609) (lf 990906273405468728) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 116559775957036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131405666967695) (lf 1022420479036063758) (lf 131405666967695) (lf 131405666967695)) (node (lf 1663147) (lf 7305586271203111387150) (lf 1663147) (lf 1663147))) (node (node (lf 1270064576834265106) (lf 3473789) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94300641405253634983526424) (lf 136351522422836) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 990910679573217476) (lf 792721501991600160) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121131061) (lf 7674584206371291693076) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1335443) (lf 3293453) (lf 8560081968405024210970) (lf 1335443)) (node (lf 87650737709102135901454371) (lf 15301910628) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161600707) (lf 9372081008709192351820) (lf 14161600707) (lf 14161600707)) (node (lf 16980353243) (lf 1022438074309378108) (lf 16980353243) (lf 16980353243))) (node (node (lf 11610988683) (lf 3178809) (lf 8191291207615796346916) (lf 11610988683)) (node (lf 12550774955) (lf 1144027565653999694) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 9372063007504822370404) (lf 14698504331) (lf 14698504331)) (node (lf 1071984270166999206) (lf 6051252709085342334988) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10182981059645083369476) (lf 3318163) (lf 8560226103384309628990) (lf 10182981059645083369476)) (node (lf 12282388643) (lf 12482723886) (lf 12282388643) (lf 12282388643)) (node (lf 44535523155985) (lf 846758100450377748) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484301) (lf 8191093037137563779086) (lf 16980484301) (lf 16980484301))) (node (node (lf 8043618172539877081226) (lf 1294343) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150620029082) (lf 8486421108292781178934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610110882003) (lf 1022408385884373028) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 990873288056438804) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 581639) (lf 3227927) (lf 792721499105919008) (lf 581639)) (node (lf 99517413499043) (lf 17046683655) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 981901274516242516) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099679) (lf 1022439174357893188) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7600770206283894702214) (lf 3490115) (lf 7674737338654227218470) (lf 7600770206283894702214)) (node (lf 97318390292645) (lf 1135033560538775654) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 1022401787203895308) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751456828358694338600) (lf 8191102043237306908684) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 100615985488019) (lf 3228009) (lf 100615985488019) (lf 100615985488019)) (node (lf 93091568025196665124454420) (lf 15301640238) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107619411) (lf 1130500273559961622) (lf 6107619411) (lf 6107619411)) (node (lf 16040911055) (lf 7674701296663068655630) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832607393) (lf 1144008872412823596) (lf 14832607393) (lf 14832607393)) (node (lf 139100906021045) (lf 1135007169977909302) (lf 139100906021045) (lf 139100906021045)) (node (lf 12691760790363645214744) (lf 846767996055027750) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007707) (lf 7674539171474529533974) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187975) (lf 3195173) (lf 7305793446681575456800) (lf 1187975)) (node (lf 88859811120682653817520134) (lf 837764099294576684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486173379) (lf 138552827412566) (lf 127007486173379) (lf 127007486173379)) (node (lf 811075) (lf 1130525567025397852) (lf 811075) (lf 811075))) (node (node (lf 10805715087) (lf 3490125) (lf 8191237171017337569328) (lf 10805715087)) (node (lf 8707709976289488437388) (lf 9371756731943835041836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 1022438071088152588) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 8117450174931155845132) (lf 811083) (lf 811083))) (node (node (lf 5972893717) (lf 3359091) (lf 5972893717) (lf 5972893717)) (node (lf 65425170161703) (lf 837768494254080052) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995510293) (lf 1022408385213284378) (lf 51132995510293) (lf 51132995510293)) (node (lf 974931) (lf 5903651739295679725588) (lf 974931) (lf 974931))) (node (node (lf 122606352326807) (lf 1026919680147488820) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216705583) (lf 136351925076026) (lf 69823216705583) (lf 69823216705583)) (node (lf 51133398278219) (lf 1022425978875985968) (lf 51133398278219) (lf 51133398278219)) (node (lf 8523604031) (lf 7305658333195195957270) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8560280124589605617686) (lf 77978150488493595035746308)) (node (lf 158331889188880) (lf 13825515598) (lf 158331889188880) (lf 158331889188880)) (node (lf 12752224432) (lf 138552156323916) (lf 12752224432) (lf 12752224432)) (node (lf 1810525) (lf 124809468690488) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 3506479) (lf 8560081973902582349860) (lf 11476787339)) (node (lf 11879653543) (lf 927843788423544890) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 139653412798566) (lf 6107537483) (lf 6107537483)) (node (lf 1892455) (lf 8559955859918876213260) (lf 1892455) (lf 1892455))) (node (node (lf 10403111059) (lf 3342681) (lf 999920069864292408) (lf 10403111059)) (node (lf 11879686289) (lf 126455380754476) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491847) (lf 1022435872199081998) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389533805) (lf 7674539167076483022862) (lf 8389533805) (lf 8389533805))) (node (node (lf 12550660251) (lf 3383707) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399027) (lf 1026919678603984948) (lf 34638710399027) (lf 34638710399027)) (node (lf 990910679573102740) (lf 846764697520144416) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7852564565) (lf 7674593213570546450452) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 106501) (lf 3244303) (lf 6493992592248802672672) (lf 106501)) (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 125358150811726) (lf 55531042021443) (lf 55531042021443)) (node (lf 16980353229) (lf 1022424880303865918) (lf 16980353229) (lf 16980353229))) (node (node (lf 13758505101) (lf 3309881) (lf 8117360117232259432486) (lf 13758505101)) (node (lf 837764100167843978) (lf 117658348290134) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132727140365) (lf 9372063008604333998182) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454243941) (lf 7231844329804901122060) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12147957909) (lf 3391845) (lf 8560280146579838173246) (lf 12147957909)) (node (lf 6863008549520194945170) (lf 13825065006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901283135817486237712) (lf 1022431474555158548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 8117315068041846112270) (lf 1957999) (lf 1957999))) (node (node (lf 14832378011) (lf 10604290160) (lf 14832378011) (lf 14832378011)) (node (lf 1548349) (lf 9298122883533751631926) (lf 1548349) (lf 1548349)) (node (lf 122610110881943) (lf 1022420480512458788) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121032793) (lf 8117423157731438084116) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1630343) (lf 3162395) (lf 8117360113933724549152) (lf 1630343)) (node (lf 125906229469349) (lf 1144039658604183652) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276495052932) (lf 136353669906516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140202699579599) (lf 1022439174492110918) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1187857) (lf 3260741) (lf 882802288551723056) (lf 1187857)) (node (lf 103915728511141) (lf 1144008871808188460) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 1022413881831981068) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915945) (lf 7674638245168773726220) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 6715326495144419672198) (lf 3359083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 17046683694) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 1022424877619511318) (lf 14295916691) (lf 14295916691)) (node (lf 7584210993) (lf 7674728318260832927758) (lf 7584210993) (lf 7584210993))) (node (node (lf 14832607373) (lf 1105966) (lf 14832607373) (lf 14832607373)) (node (lf 1548469) (lf 112162668904506) (lf 1548469) (lf 1548469)) (node (lf 119311441764505) (lf 1022425978204897318) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056411) (lf 720658407509721110) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253509) (lf 3326245) (lf 8560172043696106668064) (lf 1253509)) (node (lf 1035920284480454790) (lf 1135001674701570092) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1035941177349128326) (lf 125358956118106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859779) (lf 5534662810227242549260) (lf 1859779) (lf 1859779))) (node (node (lf 11879456909) (lf 3178833) (lf 8560181059691454447664) (lf 11879456909)) (node (lf 34637770711055) (lf 9371783753541599313964) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534031) (lf 1022398488803180558) (lf 52232104534031) (lf 52232104534031)) (node (lf 1958125) (lf 8191345237617185357836) (lf 1958125) (lf 1958125))) (node (node (lf 10268893333) (lf 3506547) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841255) (lf 113261777895476) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974708232082422267924) (lf 846761398985261082) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 679987) (lf 6125039689778361270292) (lf 679987) (lf 679987))) (node (node (lf 87421577519247) (lf 12214902838) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325111) (lf 9371972912422530613306) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 936845487771353136) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204511707326) (lf 7231916392896497319958) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 720660606532976666) (lf 1597573)) (node (lf 158331889188880) (lf 14362386518) (lf 158331889188880) (lf 158331889188880)) (node (lf 12617908384) (lf 9150611993433217990732) (lf 12617908384) (lf 12617908384)) (node (lf 68725718556749) (lf 1022424880169648188) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 7010609514903689986084) (lf 7453250302387237781643)) (node (lf 15637815465) (lf 13691502668) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 138555109113976) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798918) (lf 6493929530858903093260) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161240211) (lf 3473755) (lf 8117423179721670639676) (lf 14161240211)) (node (lf 3959857203) (lf 139649520484396) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 1044959917650018318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693645) (lf 720654009463209998) (lf 7315693645) (lf 7315693645))) (node (node (lf 12550627467) (lf 3506559) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 9150620987438333214772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232775720983) (lf 1022425977802244128) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 7305703368091958116372) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1155205) (lf 3178773) (lf 8191093047033168429088) (lf 1155205)) (node (lf 55528894275619) (lf 1106032) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 139651802185806) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364451415) (lf 936853184352747582) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9961448974183116652550) (lf 3473723) (lf 7010609516003201613862) (lf 9961448974183116652550)) (node (lf 33538124898317) (lf 15302115428) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947084) (lf 124807724097604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243881) (lf 8191075021639542636556) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 8191291225207982391364) (lf 7822230218758660702340)) (node (lf 33538930286629) (lf 14227767342) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027440332) (lf 1022439171136667668) (lf 14027440332) (lf 14027440332)) (node (lf 7584210991) (lf 8117360104038119899150) (lf 7584210991) (lf 7584210991))) (node (node (lf 12684845197) (lf 810742499852582956) (lf 12684845197) (lf 12684845197)) (node (lf 68723570810925) (lf 12214730806) (lf 68723570810925) (lf 68723570810925)) (node (lf 122609976533143) (lf 1022431475628900388) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643491687329514818043960) (lf 8117504222524730900500) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 598021) (lf 3178785) (lf 891800691847659552) (lf 598021)) (node (lf 8412526037914533249156) (lf 1144040758250029158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 9371981933915436531796) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144036915530088654) (lf 1022438075651555408) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 5435957263) (lf 3211591) (lf 999895880608186416) (lf 5435957263)) (node (lf 130304007577741) (lf 7822230229749414133804) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 1022420478901846028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129425576) (lf 936825693676175372) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7896026205551422750854) (lf 3506539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846776247694688404) (lf 1144040757645852718) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14698569923) (lf 936831194120192022) (lf 14698569923) (lf 14698569923)) (node (lf 7584161841) (lf 8560226076996030562318) (lf 7584161841) (lf 7584161841))) (node (node (lf 990895282853200012) (lf 819754097153851444) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 2072765) (lf 8412643141396086767674) (lf 2072765) (lf 2072765)) (node (lf 119311374647448) (lf 1130524463889874982) (lf 119311374647448) (lf 119311374647448)) (node (lf 8389369917) (lf 8117288050842128351254) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1384601) (lf 3260711) (lf 8117504229121800667168) (lf 1384601)) (node (lf 1384489) (lf 117658348077102) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 138553095848026) (lf 4899528773) (lf 4899528773)) (node (lf 59930430971941) (lf 6936615359831718608908) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14027202705) (lf 3375445) (lf 8191345257408394657840) (lf 14027202705)) (node (lf 91277957943849737030778894) (lf 112161729380396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300615) (lf 1022405085873045518) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941675) (lf 7231790287708884205582) (lf 1941675) (lf 1941675))) (node (node (lf 14563877013) (lf 3449251) (lf 14563877013) (lf 14563877013)) (node (lf 104465887019158) (lf 116560312827956) (lf 104465887019158) (lf 104465887019158)) (node (lf 119311307530437) (lf 1022425977399590938) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056371) (lf 7305631310497920057364) (lf 2056371) (lf 2056371))) (node (node (lf 122606218076303) (lf 1035927978913873974) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325175) (lf 9372080998813587701818) (lf 17114325175) (lf 17114325175)) (node (lf 104576584816600607743361050) (lf 1022439173015715888) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523849841) (lf 8560081966206000955414) (lf 8523849841) (lf 8523849841)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 8560136009401529499670) (lf 90119)) (node (lf 122608365592719) (lf 12483354682) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551833759) (lf 117661435084876) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245066907) (lf 124807723647032) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 2885787659) (lf 3440941) (lf 7010510435711887654948) (lf 2885787659)) (node (lf 3288670245) (lf 837768497341087796) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 15301738596) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132933) (lf 6051198665889813790732) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3422724115) (lf 3424599) (lf 999903577189630008) (lf 3422724115)) (node (lf 62125695688745) (lf 8412643133699505373228) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858267791) (lf 1022413881966198798) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859787) (lf 5903633721598635327502) (lf 1859787) (lf 1859787))) (node (node (lf 50031738707979) (lf 3391869) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279136309) (lf 125356405981236) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510599237781) (lf 1044959918455324698) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389599349) (lf 738671706507608084) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1204363) (lf 3195149) (lf 7674638252865355120666) (lf 1204363)) (node (lf 1319057) (lf 14630838362) (lf 1319057) (lf 1319057)) (node (lf 13624713411) (lf 1144026463994773580) (lf 13624713411) (lf 13624713411)) (node (lf 14832853205) (lf 972880880249536572) (lf 14832853205) (lf 14832853205))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 8117423166527531106340) (lf 81000834017446539126980612)) (node (lf 3959791659) (lf 13825720398) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 9371981942711529554020) (lf 14698537163) (lf 14698537163)) (node (lf 128108608413863) (lf 8191029985643268849676) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182836929063844724740) (lf 3162463) (lf 8191345264005464424508) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 12214255662) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092016033906830) (lf 1022408384810631188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 8560009904213916385294) (lf 16980484325) (lf 16980484325))) (node (node (lf 120409073901723) (lf 98966650806324) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 9372080995515052818484) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232641372183) (lf 1130524463487221792) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 882786895388934164) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 122887) (lf 3326229) (lf 8117315077937450762272) (lf 122887)) (node (lf 88255274378863047984037892) (lf 16912523388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904068) (lf 8412679184486756958292) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1576329145188270158) (lf 1022435875822960708) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 113810124972175) (lf 3350935) (lf 7674701309857208188966) (lf 113810124972175)) (node (lf 90673421238059478307651620) (lf 17046945918) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849541) (lf 1022398488668962828) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500738601) (lf 8117306059743079727116) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10256777044238889312262) (lf 3539303) (lf 8560280156475442823248) (lf 10256777044238889312262)) (node (lf 64324987297813) (lf 1144031961552699438) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1022407285433204758) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 8117414147233648443406) (lf 8523735087) (lf 8523735087))) (node (node (lf 14832378005) (lf 1135001673023848492) (lf 14832378005) (lf 14832378005)) (node (lf 16980091067) (lf 9150611981338590085174) (lf 16980091067) (lf 16980091067)) (node (lf 999917328870719638) (lf 1044959919126413348) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 6051225692985136201750) (lf 2056315) (lf 2056315)))) (node (node (node (lf 598041) (lf 3326241) (lf 7305766425083811184672) (lf 598041)) (node (lf 56628540203047) (lf 1144052852743716988) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 126458199326806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859683) (lf 1044959922616074328) (lf 1859683) (lf 1859683))) (node (node (lf 5436088337) (lf 3375437) (lf 8117423173124600873008) (lf 5436088337)) (node (lf 8707655931444491223180) (lf 8486313016404165951532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1022431474018287628) (lf 1695823) (lf 1695823)) (node (lf 892971) (lf 7674701295563557027852) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 3457393) (lf 5972893719) (lf 5972893719)) (node (lf 65425170178103) (lf 7600896326860307644468) (lf 65425170178103) (lf 65425170178103)) (node (lf 51133264076869) (lf 1044959918186889238) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 7305586274501646270484) (lf 958547) (lf 958547))) (node (node (lf 122606352326811) (lf 12080021511) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 52233044189267) (lf 1022420481317765168) (lf 52233044189267) (lf 52233044189267)) (node (lf 1139548160517701820) (lf 7674584207470803320854) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 286731) (lf 3326211) (lf 7674737329858134196246) (lf 286731)) (node (lf 8191210140627843104910) (lf 13691314252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819243169) (lf 126457528238156) (lf 12819243169) (lf 12819243169)) (node (lf 9224371956933029609626) (lf 124809065988152) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 11476770955) (lf 3408175) (lf 7305703376888051138596) (lf 11476770955)) (node (lf 7046832169) (lf 1144013272002838580) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 15435956326) (lf 7047159881) (lf 7047159881)) (node (lf 1062977070778040484) (lf 7231790286609372577804) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10403094675) (lf 3227993) (lf 999913472794427448) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 117659287601196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609439695047) (lf 1022424877082640398) (lf 122609439695047) (lf 122609439695047)) (node (lf 9224444023323630321834) (lf 7674521152677973508110) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1270064576834265098) (lf 3506557) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 11511308765289750265880) (lf 138550545711156) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 990910679573217428) (lf 1022413883174158368) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8389566565) (lf 8117306064141126238228) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597587) (lf 3326221) (lf 8117504225823265783834) (lf 1597587)) (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 116562057658446) (lf 14161633475) (lf 14161633475)) (node (lf 139103053717709) (lf 999902478013808700) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 13758472331) (lf 3211577) (lf 8191345250811324891172) (lf 13758472331)) (node (lf 11611234443) (lf 14228373588) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9372081021903331885156) (lf 1679437) (lf 1679437)) (node (lf 1044962122311188646) (lf 6125039685380314759180) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10182981059645284720644) (lf 3342687) (lf 8117540274411494113342) (lf 10182981059645284720644)) (node (lf 12282388627) (lf 1144016568389681198) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 1022420479438716948) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484269) (lf 6494001589552452780046) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805797013) (lf 1294471) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150619963546) (lf 8486457137089800208438) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441748167) (lf 1022413883442593828) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 1044916484390191124) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1171591) (lf 3277079) (lf 7231916398394055458848) (lf 1171591)) (node (lf 125905692565667) (lf 17046757502) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 125358553464916) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202699612367) (lf 1044959921273897028) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 927820697673220230) (lf 3178821) (lf 8117504232420335550502) (lf 927820697673220230)) (node (lf 97318390292621) (lf 138549069316208) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1022405085738827788) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205487591464) (lf 792710503989641228) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 118208171532435) (lf 3260777) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995749) (lf 917550) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430150867) (lf 124804636540950) (lf 14430150867) (lf 14430150867)) (node (lf 17114718415) (lf 8117423154432903200782) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684796045) (lf 98965106622510) (lf 12684796045) (lf 12684796045)) (node (lf 12685107373) (lf 1144014369366868022) (lf 12685107373) (lf 12685107373)) (node (lf 103972048106303450790821912) (lf 1022420480646676518) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 6051252714582900473878) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253511) (lf 3227941) (lf 7674728328156437577760) (lf 1253511)) (node (lf 88859811120685952419553286) (lf 954857689606422572) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023044291) (lf 139652339056726) (lf 127008023044291) (lf 127008023044291)) (node (lf 811043) (lf 1044959922884509788) (lf 811043) (lf 811043))) (node (node (lf 11879456911) (lf 3408207) (lf 7674737344151785357360) (lf 11879456911)) (node (lf 34637904994343) (lf 100067101294636) (lf 34637904994343) (lf 34637904994343)) (node (lf 61029271347279) (lf 1130524462145044492) (lf 61029271347279) (lf 61029271347279)) (node (lf 811051) (lf 8117459182130410602508) (lf 811051) (lf 811051))) (node (node (lf 3825475609) (lf 3391859) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 9371783757939645825076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 1022413882771505178) (lf 64327135043605) (lf 64327135043605)) (node (lf 974899) (lf 6493947549655459119124) (lf 974899) (lf 974899))) (node (node (lf 105014166282383) (lf 1035926879268028468) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672815) (lf 138550948364346) (lf 69823216672815) (lf 69823216672815)) (node (lf 51133398278171) (lf 1130512369932877872) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457101795695841518534718) (lf 7674593214670058078230) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 6051252716781923729434) (lf 1138821)) (node (lf 158331889188880) (lf 13825531982) (lf 158331889188880) (lf 158331889188880)) (node (lf 12752224416) (lf 139651667968076) (lf 12752224416) (lf 12752224416)) (node (lf 51133398294605) (lf 127558583386168) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 13624270987) (lf 3211569) (lf 846766893926121508) (lf 13624270987)) (node (lf 15637749927) (lf 12483543098) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 16643981424) (lf 6107553867) (lf 6107553867)) (node (lf 65427989127239) (lf 5682272791614206427148) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 12013723795) (lf 3359067) (lf 1044956066809086008) (lf 12013723795)) (node (lf 97318323159184) (lf 11543642156) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609439662223) (lf 1022438071222370318) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194637) (lf 6051252710184853962766) (lf 7584194637) (lf 7584194637))) (node (node (lf 14698143899) (lf 3408255) (lf 14698143899) (lf 14698143899)) (node (lf 34638710399003) (lf 9150611980239078457396) (lf 34638710399003) (lf 34638710399003)) (node (lf 1761367) (lf 1022420480244023328) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 8560036929110215540756) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 172037) (lf 3260687) (lf 738678303577374752) (lf 172037)) (node (lf 12013854883) (lf 917509) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 13825343566) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135028616763703500) (lf 1022425979815510078) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 13758734477) (lf 3359035) (lf 8560081975002093977638) (lf 13758734477)) (node (lf 1417261) (lf 1144031963700510806) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 9372081023002843512934) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500755045) (lf 7305631306099873546252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14295441557) (lf 3424613) (lf 8560289153779092930622) (lf 14295441557)) (node (lf 1482805) (lf 1035941170838618158) (lf 1482805) (lf 1482805)) (node (lf 12396716465226540187664) (lf 1130517865612050452) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584211047) (lf 792711603501269006) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094669) (lf 10604306544) (lf 10403094669) (lf 10403094669)) (node (lf 33539064504365) (lf 119858981978166) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441649815) (lf 1022421580024102948) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121032761) (lf 7305793440084505690132) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 139271) (lf 3195163) (lf 8191147090228696973344) (lf 139271)) (node (lf 125906229502117) (lf 126452763590758) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 138552693194836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122609976598687) (lf 1044959921408114758) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1140973581) (lf 3293509) (lf 891809487940681776) (lf 1140973581)) (node (lf 97318390243469) (lf 6715425585324827770924) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1130500272888872972) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899561) (lf 8117360102938608271372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7895918115861830975622) (lf 3391851) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366241173668) (lf 1035953265466703918) (lf 103366241173668) (lf 103366241173668)) (node (lf 14698602707) (lf 1022425977131155478) (lf 14698602707) (lf 14698602707)) (node (lf 62129722695729) (lf 8191237152325639897102) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 846764701211852940) (lf 138547525812270) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16980091061) (lf 9298077849736501100602) (lf 16980091061) (lf 16980091061)) (node (lf 136903762043033) (lf 1022431475763118118) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 7231844335302459260950) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384581) (lf 3162407) (lf 7674737335355692335136) (lf 1384581)) (node (lf 8486322021408760414342) (lf 102265185058862) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 126458467762266) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859747) (lf 5903597691702104670220) (lf 1859747) (lf 1859747))) (node (node (lf 14026940557) (lf 3211601) (lf 8117504237917893689392) (lf 14026940557)) (node (lf 91277957943850287122169894) (lf 7600977387255553949740) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 1022399588314824718) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941731) (lf 5682263785514463297550) (lf 1941731) (lf 1941731))) (node (node (lf 10805780631) (lf 3539315) (lf 10805780631) (lf 10805780631)) (node (lf 105015642841239) (lf 8486430114392524308532) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726246480931749908) (lf 1022420479841370138) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111830139851395718072385586) (lf 6493974571253223391252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014032031895) (lf 12214919222) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325087) (lf 1135009369001164858) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961290) (lf 1022435874480783408) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204511576254) (lf 7305703369191469744150) (lf 140204511576254) (lf 140204511576254))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 7674566195271317061658) (lf 1138823)) (node (lf 158331889188880) (lf 14362402902) (lf 158331889188880) (lf 158331889188880)) (node (lf 1597507) (lf 9298185946023162839116) (lf 1597507) (lf 1597507)) (node (lf 1567303803656110156) (lf 891816086956720188) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 1155085) (lf 3424565) (lf 7231970443788607258660) (lf 1155085)) (node (lf 1044931881915957412) (lf 1135019266887614540) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13758980291) (lf 139654620758136) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 675616913677795340) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7748434236364146507923) (lf 3490139) (lf 8117450201319434911804) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 9371981911925203976236) (lf 3557187619) (lf 3557187619)) (node (lf 8191291231262545068174) (lf 1022399588717477908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315693613) (lf 7010483402019495477262) (lf 7315693613) (lf 7315693613))) (node (node (lf 14698111115) (lf 3539327) (lf 14698111115) (lf 14698111115)) (node (lf 94905178115550791936065562) (lf 9371981916323250487348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 65426915254343) (lf 1022431475360464928) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 7674638249566820237332) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1220741) (lf 3195157) (lf 6494001599448057430048) (lf 1220741)) (node (lf 55528357437477) (lf 16643981317) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 9298185947122674466894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364451407) (lf 972881979761164350) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9961593089371192508422) (lf 3506491) (lf 8117414160427787976742) (lf 9961593089371192508422)) (node (lf 33538393350181) (lf 15436333158) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939107644646129676) (lf 138002668740688) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642341) (lf 8560009903114404757516) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1237015) (lf 3408231) (lf 8117504250012521594950) (lf 1237015)) (node (lf 33538930286613) (lf 1135023662652096558) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912791199888) (lf 1044959918052671508) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523735143) (lf 8560081961807954444302) (lf 8523735143) (lf 8523735143))) (node (node (lf 14832328845) (lf 810742494416699399) (lf 14832328845) (lf 14832328845)) (node (lf 1423205656064065580) (lf 136351656640566) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 999917878962176198) (lf 1130517866685792292) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16712007896) (lf 8191291198819703324692) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 204817) (lf 3211553) (lf 936836688792453152) (lf 204817)) (node (lf 8412526040113556504708) (lf 138547391594608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 1144030862041284692) (lf 56630687948871) (lf 56630687948871)) (node (lf 1004422578034032798) (lf 1130524466708447312) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 2214731789) (lf 3227975) (lf 1044931877552980016) (lf 2214731789)) (node (lf 103915460010125) (lf 7896017206044386557996) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1022421578413490188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355080093864) (lf 990868890009927692) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 103366241058964) (lf 139646433361966) (lf 103366241058964) (lf 103366241058964)) (node (lf 14698569875) (lf 1022435872735952918) (lf 14698569875) (lf 14698569875)) (node (lf 62129454063665) (lf 8191345238716696985614) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990895282450497676) (lf 819754097288069172) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685058221) (lf 116560715481146) (lf 12685058221) (lf 12685058221)) (node (lf 1117012018962530456) (lf 1022439172344627238) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 114852565098911132447113276) (lf 8191075027137100775446) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 756688309946728580) (lf 3309863) (lf 8191291205416773091360) (lf 756688309946728580)) (node (lf 2751782949) (lf 1294382) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 139652607492186) (lf 5436416071) (lf 5436416071)) (node (lf 57731139018789) (lf 7674485122781442850828) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7674638256168252850316) (lf 3391829) (lf 8560280138883256778800) (lf 7674638256168252850316)) (node (lf 1450033) (lf 8486421102795223040044) (lf 1450033) (lf 1450033)) (node (lf 122609573945547) (lf 1130491476929937422) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958115) (lf 7305577264003856629774) (lf 1958115) (lf 1958115))) (node (node (lf 14563942553) (lf 3473785) (lf 14563942553) (lf 14563942553)) (node (lf 100617260679318) (lf 8412670159695316156468) (lf 100617260679318) (lf 100617260679318)) (node (lf 119311307530389) (lf 1022431474957811738) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 7674566191972782178324) (lf 1859795) (lf 1859795))) (node (node (lf 122608365592731) (lf 100064484524086) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 113263388508236) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825607806998102042) (lf 1130525564072607792) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523817073) (lf 936831191234314262) (lf 8523817073) (lf 8523817073)))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 7674701301061115166742) (lf 155655)) (node (lf 7010483411371519295630) (lf 102263507779642) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1144019321196298398) (lf 119860458373196) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 122610245001371) (lf 124807857881144) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1812062219) (lf 3457325) (lf 6936768495413189017636) (lf 1812062219)) (node (lf 3825541157) (lf 12080889908) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 136354743648356) (lf 7047028805) (lf 7047028805)) (node (lf 130307766132901) (lf 6124985642184786214924) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5570207763) (lf 3473751) (lf 972885277557686328) (lf 5570207763)) (node (lf 62125695672337) (lf 8486430109994477797420) (lf 62125695672337) (lf 62125695672337)) (node (lf 131406606508239) (lf 124804099670030) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859755) (lf 6124994650483552600078) (lf 1859755) (lf 1859755))) (node (node (lf 1270046982567772170) (lf 3416479) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 66524279119897) (lf 126455917625396) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311307415701) (lf 1022407286104293408) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131109) (lf 6936714443421567451156) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335435) (lf 3244301) (lf 8117360110635189665818) (lf 1335435)) (node (lf 1335331) (lf 119855693824090) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 9298276018015710412876) (lf 14161584323) (lf 14161584323)) (node (lf 139103053766861) (lf 1022435875286089788) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 9887797121270128132100) (lf 3473719) (lf 8191210142822503530532) (lf 9887797121270128132100)) (node (lf 3959808043) (lf 113260301779022) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 1144039658134306916) (lf 13893197963) (lf 13893197963)) (node (lf 131407143297191) (lf 6493947545257412608012) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182981044251920580612) (lf 3244383) (lf 8117459209618201296958) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 1035927976698888238) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1022413882368851988) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 6493992582353198022670) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073868947) (lf 100066162434102) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 102266795671606) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038939215151174) (lf 1022439171941974048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 936830091722686484) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 188423) (lf 3162391) (lf 8191102054232423186464) (lf 188423)) (node (lf 88255274414891845003001860) (lf 16912539772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289283) (lf 119860995244116) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245099727) (lf 1022438074846249028) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 113810124955787) (lf 3547567) (lf 8117423167627042734118) (lf 113810124955787)) (node (lf 90673421238059478307651596) (lf 1035953269224816740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 1022399588180606988) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642313) (lf 8191093036038052151308) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118208171548823) (lf 3178857) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025198314593337380) (lf 14630469678) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1022408384944848918) (lf 5839167571) (lf 5839167571)) (node (lf 7449731119) (lf 8191201123528620867598) (lf 7449731119) (lf 7449731119))) (node (node (lf 12684894349) (lf 1135001673158066220) (lf 12684894349) (lf 12684894349)) (node (lf 103916399665325) (lf 9150620988537844842550) (lf 103916399665325) (lf 103916399665325)) (node (lf 1777753) (lf 1022413883576811558) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 6493947550754970746902) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598057) (lf 3359011) (lf 7674701306558673305632) (lf 598057)) (node (lf 88858040197222780681601030) (lf 1144052852273938439) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 14362214486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827491) (lf 999920070199853148) (lf 827491) (lf 827491))) (node (node (lf 5436219409) (lf 3440973) (lf 7674728336952530599984) (lf 5436219409)) (node (lf 8707709976289488486540) (lf 810742498443296812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139599) (lf 1130517865075179532) (lf 44535523139599) (lf 44535523139599)) (node (lf 909387) (lf 8117423153333391573004) (lf 909387) (lf 909387))) (node (node (lf 2214797333) (lf 3482023) (lf 2214797333) (lf 2214797333)) (node (lf 31339772698647) (lf 7822257255745224917044) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076821) (lf 1022405086678351898) (lf 51133264076821) (lf 51133264076821)) (node (lf 958515) (lf 7674521155976508391444) (lf 958515) (lf 958515))) (node (node (lf 88521357582479) (lf 12080701492) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576148527) (lf 126456320278586) (lf 34638576148527) (lf 34638576148527)) (node (lf 52233044189259) (lf 882802290632196144) (lf 52233044189259) (lf 52233044189259)) (node (lf 1139548160517701820) (lf 8117306065240637866006) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 8117504223624242528278) (lf 548875)) (node (lf 8191210140627843072142) (lf 1144026463994478597) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685025441) (lf 13691125836) (lf 12685025441) (lf 12685025441)) (node (lf 9224362949183415074970) (lf 124809334456376) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13624254603) (lf 3440943) (lf 7674638258362913259556) (lf 13624254603)) (node (lf 7046897705) (lf 12215107638) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 136354877866086) (lf 1663051) (lf 1663051)) (node (lf 1044961022799544484) (lf 7674512144379207122956) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 12013707411) (lf 3277145) (lf 1044949469739221048) (lf 12013707411)) (node (lf 11216124826914660876304) (lf 119858310889516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 113813078204559) (lf 1022425976594284558) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 5903651735997144842254) (lf 1941613) (lf 1941613))) (node (node (lf 10671579283) (lf 3539325) (lf 10671579283) (lf 10671579283)) (node (lf 11511308765289616048152) (lf 139650057355316) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 972894631594852500) (lf 1130500274231050272) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8389566549) (lf 6494001592850987663380) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597603) (lf 3162383) (lf 8560226083593100328986) (lf 1597603)) (node (lf 11476967587) (lf 15435874309) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 117661569302606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 1044938474623098940) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835723) (lf 3227961) (lf 792724797640802342) (lf 112711552835723)) (node (lf 12550758563) (lf 1026937273877037140) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 1144040757645934694) (lf 51132727140421) (lf 51132727140421)) (node (lf 1071983720075411622) (lf 6493974566855176880140) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12147925139) (lf 3514795) (lf 8560262132181328658494) (lf 12147925139)) (node (lf 12550824099) (lf 13690830894) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418185) (lf 1022424877485293588) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906480301) (lf 7010510423617259749390) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805797005) (lf 125354929872996) (lf 10805797005) (lf 10805797005)) (node (lf 9224218816401005428890) (lf 9371900852629469298742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311441748119) (lf 124805576065060) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295513) (lf 7674692292762348781588) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1237127) (lf 3293463) (lf 7305703374689027883040) (lf 1237127)) (node (lf 99517413531813) (lf 1035953267547095140) (lf 99517413531813) (lf 99517413531813)) (node (lf 954875284410613892) (lf 126458065109076) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 122610245034143) (lf 1022431477910601798) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 927828394321764486) (lf 3195205) (lf 8191291208715307974694) (lf 927828394321764486)) (node (lf 95119232770189) (lf 11543101484) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 1022407284762116108) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835916005) (lf 7231916387398939181068) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 118209782145171) (lf 3309929) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995733) (lf 16643981358) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698586323) (lf 846759199962005526) (lf 14698586323) (lf 14698586323)) (node (lf 139654017630414) (lf 8560145012202737745934) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 14832279693) (lf 100064618266670) (lf 14832279693) (lf 14832279693)) (node (lf 16980091067) (lf 9372062982216054931510) (lf 16980091067) (lf 16980091067)) (node (lf 12691900403601495359512) (lf 1022421580158320678) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072827) (lf 6125039690877872898070) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384583) (lf 3260709) (lf 8117450185926272122912) (lf 1384583)) (node (lf 127005875298467) (lf 11544018988) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 8486529212276024311894) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876195) (lf 1044959923018727518) (lf 1876195) (lf 1876195))) (node (node (lf 14026940559) (lf 3440975) (lf 8117459201921619902512) (lf 14026940559)) (node (lf 26941189316623) (lf 102266124582956) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 1022439170599796748) (lf 52232238784527) (lf 52232238784527)) (node (lf 614443) (lf 8117504218126684389388) (lf 614443) (lf 614443))) (node (node (lf 5972959257) (lf 3424627) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 112162266251316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1130500273828397082) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 7305604288900155785236) (lf 811091) (lf 811091))) (node (node (lf 122606352326799) (lf 1135006071204577332) (lf 122606352326799) (lf 122606352326799)) (node (lf 1432213954964701238) (lf 139650460008506) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 51133398212635) (lf 936845486160740400) (lf 51133398212635) (lf 51133398212635)) (node (lf 140203773386943) (lf 7969741119849947774998) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 6125039693076896153626) (lf 1204357)) (node (lf 19327623192) (lf 14227767303) (lf 19327623192) (lf 19327623192)) (node (lf 104466222547104) (lf 8486529206778466173004) (lf 104466222547104) (lf 104466222547104)) (node (lf 68725718605909) (lf 855787289937690684) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 11476885643) (lf 3260721) (lf 882795691481956388) (lf 11476885643)) (node (lf 11879653541) (lf 1135009371282964538) (lf 11879653541) (lf 11879653541)) (node (lf 5302214667) (lf 16912449648) (lf 5302214667) (lf 5302214667)) (node (lf 65427989127207) (lf 5903633720499123699724) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14161207443) (lf 3391835) (lf 7674701321951836094524) (lf 14161207443)) (node (lf 1466419) (lf 136350985551916) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 1130524462279262222) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194605) (lf 6125039686479826386958) (lf 7584194605) (lf 7584194605))) (node (node (lf 12550627475) (lf 3441023) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487963) (lf 9371972909123995729972) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232775721031) (lf 1022421579755667488) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852433461) (lf 792714902036152340) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 303109) (lf 3293455) (lf 7305649331493499338784) (lf 303109)) (node (lf 12013887651) (lf 1089648) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 136353267253326) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 936853182742134846) (lf 1826911) (lf 1826911))) (node (node (lf 7527046280383705464964) (lf 3391803) (lf 936839987327336486) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 14631026778) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 1144052852273938544) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642343) (lf 7674566187574735667212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136316053) (lf 3457381) (lf 7674737355146901635140) (lf 117110136316053)) (node (lf 31339638579221) (lf 1135020364117164078) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396716465226405969936) (lf 1022435872601735188) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523751535) (lf 7305703364793423233038) (lf 8523751535) (lf 8523751535))) (node (node (lf 12684845205) (lf 136350046150776) (lf 12684845205) (lf 12684845205)) (node (lf 68723570860085) (lf 125356540198966) (lf 68723570860085) (lf 68723570860085)) (node (lf 122609976631447) (lf 1022424878559035428) (lf 122609976631447) (lf 122609976631447)) (node (lf 8120901689) (lf 8117450179329202356244) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 139269) (lf 3244315) (lf 8560081971703559094304) (lf 139269)) (node (lf 6641602578041397330052) (lf 1135033558995271782) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276964839556) (lf 139652204838996) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140202699579551) (lf 1022435876628267088) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 2214731791) (lf 3342661) (lf 936845484885475376) (lf 2214731791)) (node (lf 130304007577765) (lf 7527082324569524437036) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 124803965452300) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355080093924) (lf 8191147079233580695564) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7896026202252887867526) (lf 3441003) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103366241173652) (lf 1144039658134208558) (lf 103366241173652) (lf 103366241173652)) (node (lf 14430134467) (lf 936831192509579286) (lf 14430134467) (lf 14430134467)) (node (lf 7584194641) (lf 8117459183229922230286) (lf 7584194641) (lf 7584194641))) (node (node (lf 990879889287708812) (lf 139646432821255) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1548461) (lf 9371864826031473524794) (lf 1548461) (lf 1548461)) (node (lf 136903762026649) (lf 1022435873809694758) (lf 136903762026649) (lf 136903762026649)) (node (lf 2072701) (lf 7305631311597431685142) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253521) (lf 3211559) (lf 8117459193125526880288) (lf 1253521)) (node (lf 1035927981128999046) (lf 112160789856302) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1035945575865442438) (lf 14630649946) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1876069) (lf 6493893502061884063756) (lf 1876069) (lf 1876069))) (node (node (lf 11879587985) (lf 3260753) (lf 8191291214212866113584) (lf 11879587985)) (node (lf 91277957943850287122169870) (lf 7822338316140471222316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 1130485979371716622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056429) (lf 5903624714399380570126) (lf 2056429) (lf 2056429))) (node (node (lf 14563877015) (lf 3252619) (lf 14563877015) (lf 14563877015)) (node (lf 100617327796375) (lf 9298086853637220974644) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400518164) (lf 1022421579353014298) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056419) (lf 720657307998093332) (lf 2056419) (lf 2056419))) (node (node (lf 122606218076311) (lf 1026920779524898870) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325179) (lf 1144016568390123578) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357961242) (lf 1022438073504071728) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1148555359906676926) (lf 7674638250666331865110) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 6936714446720102334490) (lf 1204359)) (node (lf 10805829777) (lf 117656670568534) (lf 10805829777) (lf 10805829777)) (node (lf 4765294659) (lf 1035940071998275660) (lf 4765294659) (lf 4765294659)) (node (lf 1567320846287667276) (lf 1022425979681292348) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 42334217707533) (lf 3473717) (lf 7674692301558441803812) (lf 42334217707533)) (node (lf 1400875) (lf 1144026466142371916) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 139654889193596) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563297027211302) (lf 7231799293808627335180) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1220629) (lf 3539291) (lf 8560172059089269456956) (lf 1220629)) (node (lf 3959873587) (lf 1144008871808729132) (lf 3959873587) (lf 3959873587)) (node (lf 8781587041621250719886) (lf 1022401787740766228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501005) (lf 7674566188674247294990) (lf 8389501005) (lf 8389501005))) (node (node (lf 14698373275) (lf 3309953) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 1116991671688364084) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 48934106488855) (lf 1022435873407041568) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 8117360107336654782484) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1351813) (lf 3227925) (lf 747685502832132128) (lf 1351813)) (node (lf 55528894308389) (lf 16644087928) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 9298194954321929224270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825364418639) (lf 1044959920871243838) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 81605370723237347941498886) (lf 3522875) (lf 8191201136722760400934) (lf 81605370723237347941498886)) (node (lf 26941055082509) (lf 1294448) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 124808529403984) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454227529) (lf 6493992581253686394892) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10256632912558071889926) (lf 3424615) (lf 8560226107782356140102) (lf 10256632912558071889926)) (node (lf 31339638464533) (lf 1144030862041055278) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912791199888) (lf 1022401787874983958) (lf 114912791199888) (lf 114912791199888)) (node (lf 7449927759) (lf 936826793187803150) (lf 7449927759) (lf 7449927759))) (node (node (lf 14832607387) (lf 810742499986800684) (lf 14832607387) (lf 14832607387)) (node (lf 12685107381) (lf 138550679928886) (lf 12685107381) (lf 12685107381)) (node (lf 999917878962176150) (lf 1022435873675477028) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2040040) (lf 8560226080294565445652) (lf 2040040) (lf 2040040)))) (node (node (node (lf 335889) (lf 3244321) (lf 990879885126205472) (lf 335889)) (node (lf 8412526040113757855876) (lf 139646433361927) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 9372081013107238862932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144036915530088606) (lf 1022439175163199568) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 3288473613) (lf 3260743) (lf 7674692308155511570480) (lf 3288473613)) (node (lf 130303739076749) (lf 8043591158634331406380) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1022424876948422668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080077480) (lf 999876089398886412) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 1677910037) (lf 3375473) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 1144050653250650158) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 1022438071759241238) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7583965233) (lf 5903633724897170210836) (lf 7583965233) (lf 7583965233))) (node (node (lf 990895282853150860) (lf 954862086109429812) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139100905971885) (lf 117660227125306) (lf 139100905971885) (lf 139100905971885)) (node (lf 136354006220952) (lf 1044959919260631078) (lf 136354006220952) (lf 136354006220952)) (node (lf 139105000063196) (lf 8560009908611962896406) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1138699) (lf 3326247) (lf 8560226086891635212320) (lf 1138699)) (node (lf 3288670247) (lf 126454441230382) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 8486529214475047567450) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280644) (lf 5534689831825006821388) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1204243) (lf 3424597) (lf 936852081955274808) (lf 1204243)) (node (lf 26941189365801) (lf 9298077842039919706156) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858300559) (lf 1022407284896333838) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056431) (lf 7674512145478718750734) (lf 2056431) (lf 2056431))) (node (node (lf 972865490711134356) (lf 3187075) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 104465886920854) (lf 9298113875234985246772) (lf 104465886920854) (lf 104465886920854)) (node (lf 121510330785989) (lf 1022438072027676698) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859763) (lf 8117288049742616723476) (lf 1859763) (lf 1859763))) (node (node (lf 105014031999119) (lf 1144014369970962486) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911309471) (lf 7896161338824648720460) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610379350227) (lf 1044959919931719728) (lf 122610379350227) (lf 122610379350227)) (node (lf 8389599345) (lf 990874387568066582) (lf 8389599345) (lf 8389599345)))))))
set_option maxRecDepth 524288 in
private def p38152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4196037802104b53c768328f1d09d6419a1c0c04f00a20e02953c6690e821ea4132869ca54b05a48dc52a3a3ae0bd2950c66712621a0494fc6b10f7d4a763c687190cce1f1c498889b13061a0c1a5856b0fb94a6e44f888792ce221a94cc495229d45561539154a52f0bf417a5295891e4712949c54b0c7617da478c96711e14a462d68782a51f0ccc3c1528d8f9a0a9c1f38398a51700f401f9288926f24dc4b3889ea5130f4c1ae5287926a25ec4425285912222ea8b8d1710ee9222e4c9888aa50709f46ef525da4ba01a2940c06924ba02a293fc3f306f149f61fc8378a4f70fe420c493f927e25ec477527992ce24da417c04512fe20bc05e527790c2086a40dc977103601a293ac8f9042a2314432527387a60d5a938c93512f62622937c5b10b6a083a936c909108f25fc423496d930e25b43ba526b876e0ee44df5269842a490e921884aa4cf038c10e5265921620f64c0883ca4c731f430c8c14a4c3217410d525f876e2bba575caeb076e2bca92ed23d1031496e623861b180d496630c86171801495e0808140a4ab495461d863918d9495631d863d185d494e63e9251986218fc630524f98f6304c30a8c54a35705dc0a94825a3562092452c97b114949363ca896f92f625bc3ba490d92ee2432925c85b249325fc4175247842a4916486924392ee217a920c941117548fe42f8214a3971e9c2d391cb0d3523d647a923d9302209291dc17d01ee01f291cc0f900f948de4128981109148d60238849028148ce5158a2d00f92076034881d121d21b64bb886ca46303bc03e522f854a0ee41cd47e78f9e18c43f3522da42e183c386855d0ab60ab4915c2a90061459e0c99166a4530cc419791de917f22fc463891ea44f1f443a487f2a37f1f4c8df52258f9e18c43ef490592f624128a3c54f228d255639c85290de2255427b522381f601f2910c8c7117d487e453894192ce25028e2c6f1238a22ea8e1c7cd07d2470a90ed16d1305486e3ea87e0a39b19a48e6521981da032a90bc7050efa183a90ac45d0d35484e2238030a4231f5419483f30761483e24d84d8a297127c2a786210c1d45263ea9149075e452c197833123c548363ea87e2a417216c429c97f10a548264309207903a01a28a4c7d50e160abc1589148a40b217c457c977115d480e1e183fea3c30a6436e495592aa261c47648b3925622ca4acc9590de126163ea8781065e0cc48f08610901f203c4c25201889a13621ffc19307fd47fe3c0858ca3f71cbc8fd51fd85560f348fdc0b505cd24564c98914a3f318c43f151f7879e1f5439586330fc945963ea9164a3eb044c0ad43ff8faa0ca41ff83aaa3e715442a98030a3e31f540d291daa3df129c25180308d3f19a434f51ed8ce21d2c23786aea3d7126c8c851e9852a0a4434649538ce219d41394815902a254c37851e78de20bd44aa89871119247637889831326254a409c8131239479605a82e8922f261c48b51e3895647862548030a3bf128424e8030a2d745ac48b51dd8ce619d401851db8aaa192c30848e992ce23a28c8c72f232147662a486150be922de33886f90d1920463378729232113c60a8837a85f719a445b88bb101e2044446893d12b20bec34f84f10de1475e44791d592f624fa8e9c2a705e94746150830305e945468a886f0a39f0f648bc51cd88ba1a7a8e5c94112ce241a8e4c7030dfe0fcc1d451c78de2246c8e2c96712b1470e18f8398a3830a9c18f839ea37f188c3ef44bb8bea12ec48a899311c946f648a8993130522464b38890a377042c09d427180a209c2574cae715d61fec57451b9871a01a4458881d92ba20728dbc42308e51a8e02886a304e546d6020808f098e02da8d9c03f052208b412d51b180a20a4c13851af82ce040c0928217235b20f48d5c98110b906362aa860a83170634005818aa353037410951a78222043c3c151a586460ea28d1c32106f546863c085bca33f16ac3c1519d8ebe14d28c4c6a523111a9e33886a70e19466e1168258a3270a6436d507f80a610a424d8470a0eb19bc3398450a0e7464438687d3035541b68c99073090641fa835d06b08fa11ec836506ba0ea120c83551998e4e1b628cbcd9b08fa36728cac50d085211c28c9c48b090e41b223cc47908ee11d4280842309b111e62868478a3231f54155870ca31f1d2c8c6c49b0e1940c613f8285206146260289188a3170a2c1c4517d850a003400082bd048645f4184518984ea00bc23a518780a601f28c2c75b0ebe41fa8c1c67123031f443c1517f8382071c1ad517d912a21ae4c0886aa2f70a44028822d04e9236607980f520a122d64bf88d88bf31f1c45a88bd102a204c4c1891d0bee17e43b286e30fb945e63e787250fc145de3c787c90f46151c8bad1750fba260c40a88b512d60e643768774a2eb1b8437291738eea0e648b8c96f12f622e28b7c0770bb545b64c988b4a2d7203c4ca51698faa459e15583c10759454e33387950e3a454a345c66f0d1545961d686fb0fcd458e4258977106545863e9849f0c1d457e3e7872b0fcd191e3e985550c8e1294304515d8fa6155432384a50c21456e337844d0d2145664ca9157930e22da8aac31b0731454e1208682a2a3261c4aa514f8f96152430b85f49323264c4c8514d82720d5a8a5c60f0f020eba8a4c60f0ab615740184479885211e28a3c6230c11) (ReplayFast.packedGroup 6 0xc949098590a62310ec2b784b9261f23a4480530d8f0e152c2e4922ca6171d2435786a9052a1b7a984c29504e14c1e11a8270a60b10f446b80688b4f17242d353038e4a1f7a980c3db25ff18ac3f148cb9026232a916c43b24594bf604880c8a5f70aac1d752f98a9617248a792f78b4e241448c52f58482264a979c09101a14bc62a6844d0c5e162a186c81911320c32977c6b523b31c6c8ec522d8c2a48b44a552eda37a1f72975c7210fb94ba61e183a8a5cf153c310844d0b154b964028830a5c717543e052018e4e4802970c72b0fbd4b7e04880caa5bb153c30452db86360e7a96cc3db0fc54b5e33f92d58ade4b4e4818938a5a30f6c8bc52cf8e4e113434552cd81de033a965c72b0c5a1f7a8afc63322bd4b262d885dea5571cac31987dea543152c30c9293892617d2940c29b0db149fe2a49257892a17d2917c313062201f2916c56f11fe246290ac11302a50c3e40c8899061d47962aa8608a3b310ec33f51d18e321f728e5c2a7073d470614d86dca33b1d343f848ef91de24142d3517581da033a8aac2a112a11476380851c933f108c23a494b8926252a4c9c79525410bee3a382fa930f00cc94049818fa648b24aac49112a912ee3e584ba92ff1f1c8ba4093809a024a4bdc669239525de3d3921488f3014c23c4975891246724b9c7d3255525c63e6915492d7011c92b4967865249fa4b2c7c9252525763e6922e92b71cec8e849598e5e47924a6c3e72381252e3e591d887371f341cd467f8cce19fa092c03502491a6e334869a848b00dc1224247806e091a121c0370485110e01c8442887f00e421f443d807210f2220c0390881029601980a4814f00cc05340a180660282051c033014502a601980a88287011c0a14141808e05020a2c047028904fe023813e825300d409440bb808a02ea05fc045017d02f602280bc8187011406140c1808a0302134c04904d109ae024826a84cf0124133412d806a04b2222c039088909b6024826c825700d40954127806a049a230c04b08c1118e025846288bf012c22f44678096119a232c04b08c91a76334869c9107261c44148fd930e23f2499c9871265219e4c98866903f264c40f422b932608aa49dc993127520264ae880891a72574469487b92ba21ea437c95d10dd20a64ae8828925f25744a6489792ba225a41ac95d106923de4ae88f691bf257446f480792ee201a46ec977129523464bb88d090f325dc43c484b92ee212a41fc977107d231e4bb88dc9153231c45448a1918e2282444c8c7111110864978420920724bc48148eb925e23aa4a8c96712b124d64b38964913b25ec44e48ff92f623fa496c97b12692316462892c9247231449148d7918a235a4a7c8c512a1244e462891291f3231447c48e3918a238a495c92b129d230649588c0913324ac44c487d925621f2438c92b10e1255e495899e900b2604402492193022482467c981119d21564c08854812b25fc04a492592fe2492461c97f118521d64bf88748eeb25d43ba48cb92e61dd2464c9710ee9219e4b587748de3256c378482192ae1bc2210c8cb0841207e46484208457219c1154069904201a240cc81f00d1205e40c8068901b205c0344013901a004a404c8090025202e4058012900f201c0094805900a004a963c43b0e361e4c25e809d05d208e434143998f9a0e621cfc7cd073d0e763e6839c8fbb1f1c3ee47ed8f921fb22fec7cb0bf917d63e585f48bef1f2c2fb45fb8f9617ea340c6670d011a0e333868289f7014c27d52bb809a4aea8d5c04f235548660269218a3fb1cbc8fe51678faa459a351c2930d45485e1488270a3930ca48e451f98f9e47e28f4c66f23d146ee01e91baa36f014c8db51f5809e47d28edc7d323b506363e9818ca34b1f548d2519580a646528cdc2912335462614a918891b303c446c427380a209ca13ac05104e909e6028827888eb014c23a447380a611ca238c05308e111de02984768feb1f443fa47f38fa21fca3f8c7d10fe11fde3e887f684ef014413b4259807e0962306c7d30c19182e3e9860a87631f541d846118fa61842304c7d30c11183e3e9860ea28f1f4c8a346278c4e457a3f1c7cf0fc510be339842e819b013406640d1809a0342357c6710d5d0556027815482af013c0ab415b809e056a0acc04f02b1033e02680ce8193013406440cb809a032a05bc03b016d04ee01e813a82a7013c0a9468d8cde1a32347c66f0d1d1ab633886ac8d5719c435546a98ce21aa212bc03f04ad097e01f825e84b700fc12d425d807e0972228c04108a1113e020844e88ab010422a44538082114a22bc04108ad0ea63ea83a887571f541d543ad8faa0eb21d7c7d5075d1a4633786908fcb1f3c3f247e18f9e1f823efc7cf0fbd2f8e3e38be299031f1c640514b8fa6452a832c03f20c941d63e9921692a701444a94803808241d204ac8030025024e0648093012a1c32962c4750ce610ac3c152c38f06047495f52c18aae156401852bf8e0e1c1404d91dca57b077c0ec808b016d13ee27d842908e54aee04a80ca97c71f2c3e68be2a5731c7412082c499031f2c3e48c80a56f199c3348ca2a56b175c3e045c3987218fc63541498292170a959c5d10f814ac615583cd035e0b9a957c54d0b1d4ab661c863d18f5170e2ea85c2a557153c3c1503ba0763e0419f9060a5533df477b84eb1ef5)) (q (ReplayFast.packedGroup 6 0x1e1ca6b5149833e18a48a4550b81d64bf24c2c781130953a621d94e8aa13127c30455078b1e13542c6550587961f829c3c54d0f054a869508619270d25de3348976aa0705d40aa55018eb213daa7fc3f70fe553f632487f6930b18442558984a3e347c40d2870b076153ee1e293d6a31f19c48c7543985520ab4a1c54f9893e476aa7bc25529eb0f441aa489581be0c24050923d112953ce19483a8a9e3205444054ef92a22322a76d279123553aea7384bca9d319fc25c94e791d624e2a72c29904bd538e18c8866a9c31b3c3e154df88ba25eaa6ec3210f05536e1528398a9b3127c2548450a9af1af433f54d5864e04bc1ab54d38e4e1364270868b01ea1b5403e54d18a9e18949b05383889a16424a2c729270522a69538265128a22a41b853078da64c1c35754cfa97e05dc0aa91ab06eb16bc1ba8782a99b05542028156a9972c2c58786171631532629d854301de1492a63c06500ce0e2ca548128a98b035c10954c3867e090aa60c157297f045c08a8782a97b117ca5dc8e3107152e607594b783ce0322a5ac1770b6a0552a59c6f30e021372a58c6af0db1138e27186f909b549d607292750a6152be19782af075d52b609294ab871252a64598842a94f11ec20f812728fe10f2a52c69904d1528e394868ca943141429e549f81ca48fa8c6c453089e1c9c8c6549d908e04faa4dc03301c22032265c68509961142a25d44b102d526637d870b09bd148e47188508a3b147429148998e921fda185c81911320c2aa33d46710d1525e36e949580f6177aa49c0fb0a85524603b85dea91f13442a1548d81ea1502a45d4730a85522609f801104cd521ea3f8126a90b065430554838de61c0426f54818c5e1632a3fc8d7108951f603c8540905f021c417547b8902206aa3cc32106f151de37c870b05c551d639687e4a8e7130c269870ca8e308a402e805f10fa22cc438826b07161ad4123546f8af61e0aa32c15f0202049ca3280bca8db0c0c537546b92822322a34c0e901120332a33c87504d150960749424a8cb20fc41954638d12114aa30c1190f05517e0778505019951760808126a8b708c412d54598d121b7a415c06500c2019c1218871108620aca2bc12500160282a2ac5950bb5514e9f28126a8a3040c0934929906a24a2a27c96b289b2124a25c83d024d51262f48856a88f002c051544590ea21a2a21c871108551061b3822904d550fe2d28c6718d61fec636543d8846267c3678452a86f0204a1b543ba47a20c29fec12527fa0502a1cc327006150de05e94371061215e08481890282212c42b5437a47a028aa1ac083014206244298822a867022407480caa8631dfc1be542f894a193c308542d852e096a9fdd1ef27f550ae0b09419021220cc4258140a853010403e54278d12115aa12c089016d508e627861718e950862af8782a83f45c44b84bb38f3e1e745d9541d821204faa0dc0d901ae4142a0cc0870179505e07280db1e31505601a8039006e3e22a09c567024d504615382f6a81f08a4121540d85aa0962a05c5c70f81502664693171909501e15583aca80b05d40ac540381d6033aa00c74b04de1aba9ffc12527fb20f442453fb8e961c329fcc7450fd94fde1e583230fc21bec1d753f586324dea9f9c33f1d614fc61e293eea7131e3c9c453ef86520fcc1d553ed87ee0f0c9f552eb8f1e4baa9f5c3ad27d31c0c3f953e78e364e8a9f2c82910814f8e24984bca7c32e24642824116294f7e0898154a7bb10043f953db8b8e4caa9ecc72d07b21f829ebc32907e60ea29eac2390d014f4e3a5846f0d514f463a28b4ca79f09043ca8680a79b0c644b753cb8dde0e7a9e4c3f3278f0f0c20a53c582724f029e1c3b712e14f061908356a6830f049a053bf87ca1fca9dec72d0fc14eee1fb83c526cb4d943f053b987b61f829dbc31b17114ed63cd896ea7670f543f053b1865609ca9d7c321275b0f4c8a653ab86420d529d4c0dd01514e9e1208346a74b15242fb53a388761a0a9d0c25506b50f261e49378901f203c3ee48fd91fa26529cfc3c3064645329cec6710f054ce63a59338a7371c9c34553998dd617d29bec7910e424df29cbc71f181d4e561f287f4a7270fdc3fa5391811200c29c7d1b70b1d4e3618c879126f54e2e12a835ca7131c7c3ee53878e3e4bb29c2c17302a54e0e12a868ca7031fe464a537f8f520994953921fa43e0db29bec3bb0fb94dee33487a912dd4de619183aaa6ef32549bac7f9193145563a39154a6e704e42c7537185620eb2904d20904254dbe03d85e0a6db1d343f9536b8e160b9a9b4c17702b14d9e24d865ca6cb1bcc3f9536384ca42ea9b0c1390b194d7e223858aa6bb04e40ef535b80ee150a97dc3cd25f54d660ba81528b4f151c2d35357907a205a9aac25526a71ca4348535180ee17829a7c72708a54d3624f932ea6970a9418d839ca6931cb49a3c3e30fc94d162a3856ea68705f42ef534185560ea299fc49f0c52183a99ec2ab23494cee36987bea67311bc28d5337877e469299ac6cf259d4cce213844ea6631d243f8532f8e5e02d426f532d8f2e25ba995c6b10f794ca60138332a64f1b3c99153258272176a991c6a90d5a1bcc98ad1e926294c860cf9148a63f08c412b531d833e0f0c8a4531b9206263298cc7310e194c5e36787bea62b09c4116868ca627108c23852138272) (q (ReplayFast.packedGroup 6 0x4d1630d934495730c84a7a4ab58ce619c43be84730b792aae55a8aab0c722ae2b45c0d7247d5a261ed91f8ad0f1cec17b4c2f954a195c6175685952a19645ec56838e4a1f92b40c60d0c1e1554331567f8ffa325a1dfc323077e0d5ab3bc32907e64d022aec1752cee05542ae860889b7136c26f87272a3559f619483f306f559ee339866f08a559e607592deacef05d4ae595dd0c1d59d62aa86490c1159ce22e86b512f5479632591e4ace319443fa544d82025132b37c483083e13a4b0b545d82be5172b36d2072cd7243c2e7507f8a3a267cb20907f0e961482b34d23d2c79311633e8c44accf0e2cac6813eaaaf555c365566588e2580423a56638966597e040965eacc31b5c8adc72722b5597e06a80a2acbb04c42f0565b8e4e1a32b1cc4e92c7159662f48640acaf08a413356558072120c9035653aaee028aaf8c0872be15576100955caca31414238564f91c601a2a54c08301c24974b1f5461a9520e3a175c17d0bc10b8617086fb05d5046e08d9460886b0204030923d107a028c21a8126ac9b05f407c8016ac97148c231564982fa5792a8cd5190b95591e3528274ac8b095ca90825aac8704948d6d1ad04255906211844e925305f42ed464381b613bc2f480bd1252190ab1fc0e10962028ab1ec083014558660b39618ac77194c92c563988fa117ab1bc5e9156d49a60b09269028158d631296338a9e183ab18c0eb2c5f1424067558d9166213aa26c15f289a5632b16c4e50a814db632e936d0cbd58ae06a84b12c5313bca1b53df83c24f7ab13c0812c4b035405e546581aa5192b11c5092c4303bc2a0561fa97e0552b0ec213240a0e32b0dc5090a81586608095beac2f169422f56158532461aa3dc54f0c15007e025947a802f005c00f807cac2708c41995611802a007403e55ff83ee57faa2bd23d28ad583e0b4833d231652a4096560da97e575ab05c0f90a7958262128450ac0f25b449e869eac0b012c20f9304ac07302c6398619191158063a586aa811f059ca28408d811a023c38655ff8b6657a2afec1770b66176aafdc035043a217442f883d1036001c09355f98d121142afbc4ef017957d63ed861eabe70bcc05d551585225452af8c4eb017957be03c80b70052113aa25c035289557b620f869908c157ae0fc92fcabd305dc9ef55e78a9a1712af2c03b01e201f227fc4ff0a161c32af1c47b083e117c21e925b919e236a92cc74d0fed493e329919c8a2f145c92d924e8a2f4964927450f8a1e145c38655e18206577e2b594a6abbb07dc9ef55db8b3e0502aecc103067e0492610c2811841491610a92450b95575e0bb85b302a9575602495d3903222cc1c455d1805e114aae7c161021249a409f55cd820605ac2b39265824e49942e555cb8b6e045c0aa52bb8a224aeaae4c1132355571e1fd865f0cc6129430755c584fa08a412355c382be5706080944eab7f08548d68126ab7b145498955bb84e6009c06655b9810e02eaadbcd250d3234c2adac59f1ac924ce3408933127956ce04891dcab6310ec726542b81ae50aaad3c7072b4d56be0278051286156b6027811323ba06440a955abab1e36bc70183431a5156a606b8d10ab4f0ba4aca82e6ab4b12c407080a896eb1a645ba55a3867a05a409255a182be5636080813e98430d841c44b958d6630825c9c66f0ce22e445ca86b71725562eac58e4d09063982941d58d25063712acfc343281d56764208126ab3703a404480c8ab330374acbc0830141565633786752859564e0bd85850bc12e7e07380d91a212e6e5cf8b9aab230d0c5be558fab1e34b419d8d22ab1f0cf419f8db2ab1b0a241418daaab17122c2438e42aa771394a9d558981ba039467255879036205c4139457907a515a185c75d06155616ac28dff04fe377aac2c28d0506371aac1c84d02815606698859f1a3955e606e80832af155fe4a888bb073955f62f48d5eaaf7050493685ca973f1acc5cf5579814255de4128214aaeb55cc64186bd191955ce35a86b7190955c68b6889a9ae335c46b4833f1a3d55be2828472aadb19f46cc556b82c20502ab4c04b008e3552ab3c77d0ce219cc2e085bf0a0211caab2c56b16f9558eab187b30f6a3832ab1ce150f6e3992ab0c66f0cea0a6412d555f85320b9296bc71b08764b5aaaec5092865556e337867308a64b2c40155598cde19cc2c18452aaaf24ac40c55558ce219cc2d8847486170bbc1855553a47a0282aa8c4c908a1553e1b38d40aa6700f4a9955398efe19c433a9538aa9b1accaa5cdc51a7a0cfc70a55498cb2195ca488540aa8f0cfc6e0554581ea13342a155438cde19c403786d8aa7f19bc338807500761b64a9f55419b5e19f4702553f8e0a19bc3388041146228ac51b84e10d66282c7368cf1096a3932a47c0f5291d54f6730875f1bfd54ee07a853caa7309cc1be52518fd2495492855379b22361c19f8d20aa6b0a4c1395533821a022c8ee55318cde19c403d86d8aa5f31e43288ac0aa5b03ec2a0552b833a066401855298e9a19643fb55278c762f7a40ec81d0b95549646f890eaa4708d419955218e521a2aa8fc1770b6a055aa8ec1770b6a1772a8dc42308a55466469890eaa2f16e43c151bb82e646eaa8ac22d04ad1ab6149829b0d59544e19782af07514c2635793090d51544634882990d15543e39384490d21543639782e8a9af) (ReplayFast.packedGroup 6 0x64c1d5579b8f1210ec96a94d6af33100c8b3522d8a9248b2bcbcbd30c2a2f82bcac49f09bd5e4e47f856ea76b19a49da551780a64b04a8b811c9813186c30b8c08af231c143c1577b863e1e3cbbd51e3864a478abc7c74b0d515e369a38782af171e3c3e397898a8e5d0a376c6ed0ee20e62bbdc5472ef55e1e04a8822af0b08e49d157838cfa10fa9d2c61727495c3e30b970eaf03122c40d577f891614c217cc049008a0be2bafc43b2ebd5df63a38950aef71eac4bf487b90f62182bbcc05100a61ababbbc70b05c95dd6133887b10995aceb598246ae6f1524b9b577384ca256a47ac8f50a615dc639a86b70f361a72bb7c0bd2497492c10a576d81060374b29576b820604929ffd3ff027d590e08181672c855da601a80390ae95d9e322892511e55d0e3349742aecb19a43d394ee901721f44055763805a00bc94752d3a5a61a0abb0c71509261524333879308765d6c8e3881512020604472975f8aea4f8cbaec11f013a0752badc43b0f26199c24986150e2a49e4474895123b21d4425c575984960d52babc3dd016a52648fd54e7a9ce4f8abaac5550f055d4e39f8814a7c718549f1575182a2082aba7c02f08925c0a196c32d00615cfe3c4973eae9b1bbc1ce54d78876535aba3c6152e8d53ae21d94eb29ad5d2e3c4843b29ae5d269698574ae8f1c442a48789092610ecb8f94d7030224e44758903097a15d404e9745823e077245fc8bf293d5d0e3d3896eae830bd48eb869cae7f19a43cd97068ed3152439d82a70f9a1c54a4f91c70ed21dc4b9c573d8e921aaab9dc29f12a15ce63e68919123e25bc91086ed073d5c9612682e2a93f1854b9251099036527a7d4c0ab03b53e967d48fa522115cde24a85faa38f185424991c6ae6b1be438582e8ae135c240d55733807e00ec17057318e2a1c4460e572f8936137ab96c02d03555cae08d81aaae431854b9053cd8f3e4f3299ec0f3016d471e8e39724a20f1c8c4a84fa9a212159c2b591069f4b3e942b28fa8878f0f1c99e4cb18d7a32c2b94c4c709ae1c32b90c79308765c84b92c5492e495c9e93c88e9258d5c9624985faae3f1854b8f572390ce24c2b90d4ed0d051156379870109b110962128454ae3f1e4c38886bd0a9210ec249867f29da17eab8ec6cf0d555c6e212844eae331a3434784230e4e113aaabc48b2aad5c5e0bd813a88db014c2368030ae2b0c64b8357138e021842b88c17702a9444635b8ca4a21344447d5856922115c3e2a485fa885b10b42af570daa221b74345570b8e2e0b1ab84c0290abd5c1e3e5854912d95c1636e868cae071a44a888256ae03250434f56ff854e0c7c13288a786da0bd444888a6adfb031428e56fb82160552b7cc7190f1a1a028f1c781064e478c30856f7893e02d4b7ac72f09c15bce01880532dd55bbe017842b2dd54a8e13292a32ddd5bc615387412aff1f34abf54f385424ae29eed3dd0e0653ca90fc265243e543635a92a6a85b1cbca86942d05cd53c618182a129e20b1a90dc72d243524ce38886b312665bbe35992a6a9b70c6c1da94daac0f19a4b0355fb82ce57eaa45c0f529154fee33893fa81331c2404c443582ce10d2b02c47b2c09599e0b19666ab7f059cadf54ad82d252b297cc79d25f14b1602992c492ab1c544aa44bb892612eaa87c3dd2a1d5b1e24696c6ad770354b5d562981ba58a29a2c78f268949a608492688c87021c3215527aa4e2f82b76c16d298922a63d488a8a45b1e4c91651af806a46bab4dc31f2d355bae3a49308ada711fcb6956bd82d25af291cc04f24715ba60b495d8abe3036caf855f781b657daaf6c4872bd9576e0b295daab3f09f4acf55bb81da56eaa9fc6f52a7d5b9e0b38126a86f0354a1b54a585065292a61c28729854e063fd9380903f19ac40f422b8cda08aa210c66b084125d60738974a4cb1c9c93256c985325b22b47c3e12d1d516614c9458ac8f0a54b23540f84fa503aa6bc71129ad569e37a95a692ef1cfc4bb540d852e5032a0dc0db2835505e073941692d7057c4b5494d8f9a2532b72c4052a51485e1169216a33700fc8cd569b854a0fa41cc4099823602640d554f3880253ca9a3c3272d3548a68ef9229032e0eba932c633268d48ae0b59264930302d4337849f130213843868199033a1124915550f84aa2564a8782ad055200c4b71c327025e0d6ab70c49f0c52183245fc8bf073945ae8b587ecadbf08b413954f7864253dab6ec65711315b6e2288029016d5b6614b8256adaf0a6c36f56d58a0211daa92d5250b955b4e2cb84e908bd5b46023816510355b3e3458258ad9b1a9423956cb81de14240fd92dead931a2412d5413820605aca0956c7851e5b160b8881aad8700e4468881b001210f2b60c0ed25f95afe381870b0a495af619f812cad7712d4a1b56b9895a14f2b5bd30b0dad5ad6379870305c55ace4388862a8c3518409656b191660e3a011c02308a15abe44b8860ad5b08dc15956ab8536488a04bc099012e1c322c0c5810f055aa607d829b06295a9e07c85428d431a842818472ad4b0cfcae256a38ba21b5ab50d1e904e55a7e19f875f17115a760419652ad370c940185699805e0962b4bc5092d2b03bc29e56938e3e124c30c84b8a47305d491c48f18dde1ba4478894109ee1d6434d5691864a0c9c8f7568f8c661f92b46c19b032e4772a7ac0ed0125)))) (q (q (ReplayFast.packedGroup 6 0x241eb80890698cb253492092a6976755c471e8c651766537a632d7f9176754143e682eb0f12489cbdf8c6522322efc6488c6b1766151c4b69748a2331eb42b097bf0bb2489c63287cd0f124fc43cf87ff191a319c2a385c910ce24c447d9173162a0f5c88c83b70fb62e24896856f0c5210c4607935525de32128b9c7cd054a0ee48b953f185d64fc2b3bc2a72fe95416175831f177e0bac18f93f09c7b55c4a8296771c7a31eca6f922719225cfcba4c93d192e1adc9538b509c7b1ffc3cf878918ee152430b897f07662afc110841498cb1eb42b085d90cd238f42e48c64acef541418f957197da1ffc5f4550585d651d65df93f18ffe2eea97cc3cf03260eb2883c491220d4bbe3c492eea3e30994bb841a5834a192c4c291f0a58f1ff45f4528796d24eec5c743cb8796469437d950496831c4418193cf126f4a1c95c48a185fa1062313c93706950ffe18d82a504820e74ab8834a85d70bac3fe862705d61f2497c878911424b1c333867728ea18cc5a083ff08761c6c9f88be887ff2f4c1ff8a9aa7e353ec9f89677053e0604a4f91c712361d1493c97c8a8eb4be431383db241a2fa2963c3db22f22f941ff8aba96830f6c5f48b8927e20ca40dc83569143189c63b97eb17d11b161e792fe8c4f0bac3fe862689e30fe427846279142189c2a492f907b60bac3cc87c90f122d04309863328ea1b146428667147228d46078b89061a124c18d8b1511921cb49e892c6ae8f1c6c24986670f921e243a282a72f2620543d9893123b151d697c8b410c66184c45086270a920f6c3c4832106ae0d54607811f04721b14ba48c8496832284313854925f20f6c17587892d06321451c8a3516822e24186947516290c361da830c96830f6cb418c850a920c84b478b41181e0d5c49c843b0c2a047c481857496830f6cb418c8506425a3c39e8c0f0e1e5e141aa48a1a6024be239ec3e10fc91b1696892f88c4f0bac2b9c7fd18ed0e1e3e486690e7a53ba186c31b054a1e643e486670e3a0904464877524f2221c4509221279e4ae4164834707321b1436180df070e0fac18642eba5f21e243d6856107b62d04bb083f904423264ba3862b032a0bacb41862703b231b46458c15023e151c2e494d7087624e44818572ae8f2d0463e92f92ec2088464c83db2e8e184c3198c1529d65d2e8bc8c8aa9d71c5424985492e3e5d2ca7581812eb95d1e5a092f919320f6cb418c8b2ff65d1c60a57fba5c24be2bb0cb41158959ce8af8c14a61b45b44984b41a5f20f6c1fd93bb0fe61fd491391790fc61ccc3a686370c2618ac31997fb0f9a5ff411097b92ffe1524c008b41054e5d842e49673261a1c544a58c831866246c334977cace72ff4605967318195d86631976118092d065a58b2f261a2d02c00cc85181e4c3463357ff98ee31d46188c6108ba1adc2a385c912f55ff63f9874d2cea1fd2bfdcbe917c22f945ec8bd30a92495ca7694d6aceb18dc3e68ab70a922afc53e82a7154a2aec54d92572eb6246aa7ec62b07c21f8a9eed4fd0e0259d297cd2f927ba537eb3f8c9ea7bb4be41fd87f30fea489c64b87330e9a18dc64886b718724f74bdf8c6b0a8e1724a6f53dda5f25fec5f683c327b95fee97c83fb0fe61d349138c91192e1adc3fa97fb18f615243e58c910f3619a461c8789171a2b0c18d865712da31ac49e8976aff74be41fd83d3082a088456157f98ffe4dd2bfac7470922205297cd2f90ffe5fd49ba51739c7a45cabfad7bb157d4be697c87ff0f5a0fec9bb577d892a5df297cc7ff0f5a5fd4bfc9377244e5b9497c8c76aff35fd43fc8ac52fef1fcc3fa874d0cb95fd63ff87ad2fe65ee49bb57f38ffe2afa921d243028954263149508afe3112421757db833a12ac30842eb8c965f6c0ca815105d55d4e3349752afdf1c0c8fd579d87865e72bf6c63b15615fae0cf97e987864fbabf3c49f2ce95bde31496f6a5f330d46338c8d092a18e422e92f8a76b4ed448c57e582660d72bf1c71112a15f860ec81df011606aab82c2572e0956ee14995baade3125433496f0afbf0a4c18a57d5afaa2dbabeec19f25f55f6e2aa81510c9616fa196c32b06595f5ebeb94fcafb306540c657d7832a5f3a1efc72d07be1f82be7c7012f9d5f565c4852916e55f4e252864f0c190636325818c9f4b010401e8fa4afa319a439f891c869b0d343c1553f8ce619d483a953f2a555f3e2aa86490c215f36b3a87012f650bae175820aadf705ccb7d573b88de1d2c98451e78cd21d0413291e6a58f23a493c86670e365cec96353a38cce1c6cb9193a2ae9310ec38d974927451a7e132869eaf9718f493f43ff879e0ffabd7c7cd22ae5ebabe4cacf1696090438e8682af8f083c105809101995f165628ab70c7a2a92052c08101aa0292be1c0b503b55f0633484952ea506a618d8b62834f06a40d391dcaf571944bd557bf8c921fd2bdec64d23395eee2029670af73195c3fa57b7971a4f345df57b583261972b47c72b2d1d5ece32487f0af6310143f957af8dda25b2b70c651185f0654b704653985e2a943298ab0985f196461757ad885611c2bd5c4050fed5d4632b9750a7ff04040af93feaf5311b498454e38f3e538abd3c32102660d5abd2c7490d5148d6402815f24695e4e24986150a92199c38d843b2f262082bd1c65911315e86020803f0d215e7e31b85f4af3b) (ReplayFast.packedGroup 6 0x20c0b38189241646a2370c5490c2e45cc3ee86e10dc625bc48c914eaec30f5c5904a8387ce2a0abaec29906b95d2e1da8b20ae930c5420d5747a42e5c62b9fc29708355c7e1fe9226a61f4c3c25e571587fa5f5ab82c7252f412606b9987d30c522602b80c3e716455a160438856acff0ff4b6e51a18fa21e0c2e291a102ee59d6a5f8152ace70ff4bdc528d863e4a329fec10127f955ee1538398aae71cb43f3538b82724e2a9e5c42308a1245e8ab8917279555c641f945c95ff1c5457f5505827211342c8878106ad53ae312947aa9bf0594abd53cba79617f2a6bc221032a0762a3ac22d2d9151ae333871b27e1519e38084e0a7e31f343a282a712a14ed63e682a50e2e2542991c6230fc5172699185c8a74710c42c853238ffa5a242b98c50a5df213c0a0499d8c4a5f62373d221133a22f4409854b0c761fb437385fca58f165442b52878452519c123521daf5e265290dc46f0b891d0e3a1863f0fd9483616582d70e1947de8d8841aa25f19a4a3592a69f4b25049534da1815a128426f430d82e6055a175c2eb0ae60c346d08bc107fa2a3a6d0c2eb0ae64b1a630d7cf2f6524ee1538bde8ae70c342b983f70786318449d974b061a15cc1fb893b149a3184524850d18fa32648fb8c150a921f2c1c887890cce535cb8f89310302538c9fb9286927715cc18683f5127531862b9830d07ee239a5a5c241163125f63fd8c7691471adc55e45738f3e0c3463083db22f2457c897831f0ae6228c1fe8abf157615243e687890cce219c49894d71535228e2b9912f18c20f6c8af91790fc6184c4be82211696228c64587fd1909228e45187fd2e8e303a4bec93b158915ce897831f0f9a31841ed915f22f21e7c3c485731b4231cc6038c77168e199c38d94d7054e24c443397f51f4a25f22b9cc6107b61f8c315857318f944be63083db22be45e45f28bd31b422f84bcb8be929d6088454a4da1a602318210cc66b0cda08646d0511990b6085a630c30d11ce0ff46308ac29f4b493c6184c618ffe0c3447383fd157d2f7e1cc921d0fb92b3e52687f9148d2606bf7898092f70a9c567493d913a0d1a1e5c6292f850f1e23686ae861b0bac18683c707962efc9dd92c717811436315931c87974fc41e3c30d07860c3449e83cb27760f1c8b38ac2878f0f2c3fa830d127a45a40cd91670f8e25ec1e5934103020cc43bf8317078e544c9dd87890c6e14343ff8bdf191a15249da93a494471504a41450d85560bac3a496eb18c21974286846b10224644b798a2b1416288cb8f8a3698c30bac2b097a90b6200fc4f18959070a18d47d2497b861a24f40cf9168927b0c341e593bb05d61e242b09119225e24f428b8bdf27da489c3fa87cb0a9206040c986370bee5fcc48c8c910cd25eda49ed119061a544c1e587ad18c225ec0cb819b244e24f24bdc7272a260eb41d5870305620cc44bd4c61a2320c341e593bb0f1231849f6922703265fcc58c8c89192e2e3464891a5848224ca897c30d0796067c9f65119861a469438187f30795318688c8b5097bf31ec3ff8c7687970f2c18688e7078a32648af8c1517be2ecc1d64bdf87960c3447383c50302067c63e971f2e952ece37d87e0946b01dc18a497baf425d3c4bd43cb8f920c3447383c50f3e1e241e58a350a921ff490d917923ee2e2464293e1181e0c649d14b4b965e2d34a758b4a946b0c3447383c50ffa48343158c7687970c341e588e692f724f4bbc803088d311a421749798e422c5249ec7272f425c14ba7806f006124ee3fe8abe91cf1724bfc8c9e8b931fe4b3f436f809e0134103430d86de0bac5d9830d178231845da854911ce2ec42e48bbb07b64aac3f191791752184cbcd8bb691cf5ee4547436f97664b441b747bb8d165904991436f92f60c7c3cf830d0f121eb42b0836f11ce176449d8c8b190a318c91385c90dae320cab9973f225e24f44bc87bb2ee124ee473836f0a9225ec18f879f061a1f345d987890cce5c1c433893d12f224c4451922725561eb436b85610bb21e7c3c48bdf0d7a535c6028c0d0b925dc43dd912e9147152418f87890f9a1e7c333886712620f6c45148e7861a239c64597b91575239e1b7854912f60c7c3c487cd0f3e199c43389310bc60c345d983db114658ec3f197b90fea184c319967491473264a6b96728f770d843dd436f861a2ecc1ed836f18c231f463992270fc631d43198c0729ae24c449d950d168d0dbe1ed92ff18ed0c3617592c70ffa2ecc1ed8bb322f21e244bd879918c231dc55f854907d20c7c3e68bb3190a199cb83896f1146265445c830d162a0f7c5c4838506de04f41f48221169a1d144a687ed030218dc105430d8a920c7c3c487cd0f32199c433893112de239c45c8a39146a1c74186969b17125a3c607843b27ce0b0c9f152c78ffa2eea630d30117652f7e6428c0f25de32324bec5490a8e31824bdcbb305d61e245d3879f258e1fa49138be717d21adca3a8bdf0b9225ec3fb8b2b0de64a9c9d98941250e25f41c287ba92f717242a387350d6e18dc4bd845d2d0951d69138be70cd21fa4bdf8be10fe62cac37992a7276624f4b8a9286a7332e9c1f68b2aa58f4b1c5f7512d8c265f625d9cbb3225a55c210cc809043145ce4c4898312de24549cc421990c2085e10b805d043144b6175947507ce2d441f391198ffe2d3271ec3e716a5)) (q (ReplayFast.packedGroup 6 0x42145a782a70e761bc21c9c36d17d60c5c18d831f17162ef43b68393213632741cb8c9b07f60f7c8b2439786da2fac18f8bbd0eda0e4c84d8c9d072e0ecc3b8831b17160c5c3b38c95117a24e45218a3f12ba4f1458b8c5307f62ae4a7b91a329aa08e41258c8727ce5be4359868318221ac464784310e5e02d48ef91832f4a226426e85b70a025eb23b6c36d17d61db48a38c9b270242f28a3c36d17d61db41f2831f177a0c6c5c58317228e45961ea947906aa45e48cd514786da2fac18d83df17151dc61b68beb06362e2c64a87170e262c5c1ef8c9a8edb0db45f5831f177a426c64e831b17161db43b88767192a250c45e898d0f9a2d3c153873b0736451c64d87130fba1bc42f783fb18f2605c91394792f7e30dc6478261239a31a28a3cc9506da2fac5a7873b054e0c6c5c587710f9a0f7c58b87170de24214b478c10a10b124c2489084a1370db45f5831b17160c7c5de876d062e32544cd89390e6e1fb49c0863719364eccb4783d521361be43928c1106aa31e46438239228e4f9c62950bda39e327285dc2a7169d429e38d878d0c321f7284dc3170eda1fb431d8c6909e22b02842d817186d10a6357842908e13e461f295288c7f0f9c9468265250a0bd2235c46b06da473c5f5446b86da2fac5a782a7192a2e2c3e69227191e19a43fa87f30e9a30dc9b28c9b27861c4c45d977d2a5d0db65218a3f309e2c5c85e985f078652bc9f78b4f177a0db464e83f727760eac64d832321362e2cc3283bb26c50db6c2f83c306da0c8cc3183aa86db617c1e193ef177a2e2c18c8b4f08d6323c13287a5217a18fc452836d30c62e2cc2f83c3169e4fbc5de8c8f04ca52bc13c90bd309e2c5c85d833b07760cf48428c9b1f225b648b281c5082118fec2f83c3169e4fbc5de846b191e099485e984f162e223c4ad8c948a1b0a6412c446bb0c661243f4985f07864fbca578a43147e0eac1d6833106461c0c158930900622e2c84d97a908d6326c6348c370c7e429c286865ab093617c1e193ef309e290c51f984907560c8cc325849878661248bc8c9ab0cb52bc1d583ad06621bec38182b12e064c242118030865f0cbc15783b0b0c70fd45605861892a30da9b1cc8f04f24d8a9f4d3e9266d617e0c98ac0b0bb112c2c8509b990e544c85e984f162e2e2c12e83bb0482426a853c335217a613c58b8c8704ba429ac2dc2411b691dae3b587ecb0b31cfc8e65857a44e323ac2ac6370fe942f656090bd193a064c9f650bdaf360ca485e8bbcb0a70a541bf585188965c0ac27cac122cf0fd48b3584d993a1fec64a584ba4b230dac24d38107ee3272c22c08b00615d563e99754af732d3cbdc8747186e493cc0b854b18d15ee65a782a70ede1f344a885eb18f25eec56053c587660edc9e28b8aae870c7c3e3877522e2488464e93958732473e9ca8ac10cb230dc3288c79092a0f94bdc8c690c6e489c64787cd169e325415395010e261c4438b8c9b190e473c58b55018e7e1174334882122a24754476950112ed45ae3c883b706360f94608871f22d61f74309861b18a6153c3078701308a1fcc64e516ba2d6611464e516b93121f341f28b4f07ce2ef456086512e2a45ac44c8c690a8a5d0c6475847b08a3274b708ac0b08b0fac5a75843807e00f41ac58418e4e1b7ac1fc32109e15d1e3a497a52e8e1aaac1ec3fb0fe91b0e21c86c30cfd60ee18194cab07306cc20d51558cce4552c1bc3d3083559de3e69676b06b13640e984dcb0671c2c26c45a78f3a169ac18c2eb18ad59e60f19678b05f0d7c90b582d8592037c162582b87f210528aac71d22a960a60b6821d240b48141c45827837a1362870c49f0c52479285ec3ed169d3d168708f4505de42f215cc6ef0571500690d846f267250040a791eeb04b0a9cbbe5823a49e30dac10c61718a5607e94c861725d960763d287ecb037065499f54e78a9210ec30a8574920f10eca7393e6916321bc45845a9920e16a28b8c7c9063e45c48e1581986065a1ac0bd7bd18f1605630d91d924e21f72bafc5492ebd5eae2359308ad2710ec8ec87592d255c4e18a8418ace30ff4b38516baf561944b8949658c7645ac4b24b398e721cec59c4ca98d6e1acc65458139bf61d7c72f42b9857212f2c08c94b29da4f9ac07c6290c8d5c961549724b01b12943268608b017162c0e2858eb0130fecbfb58078ba21972b95c0972e5560169f2945cb00702440d55801826a164abffc3fd0fe55ff632c919ca85f153c0ca942eaff706548a557f387fa1fd2202c4050fe95fbe2c194b2afd7195c3f85489909621e4a4457d7810202ea853c241214d5f3e1e791f8af93476421d94e6af87202442c8186af831cbc15583cd12b202d4226824d245213822b1c1070ac656fa49ed37d0776090449e8988af6f067c8ae57b38a9618e492b57938862047c2c84003a9be000c40e543987c247e29d0c3dd02724d54bc993a1089650e2bd7c10128955e862498950a50f09f4943579d8f965f02bc1c4872f055d3e393974eac6307bcb1847438f461d0a9a6c62926994f9e3c993e6af370fd4bce51d98f264762b98c7132e614f3e38e93ceaf2f461c03e804d0a39575601b95d4ab8f07c4ae357938e520f7409c935504aa0ba49d0844b01564d1abc2c76f2afd4906946924123e1471615391c52519482e44782f4a2e7072420d514f8206) (q (ReplayFast.packedGroup 6 0x86610c8ac086db0fec3f9424b865a1e0a10cc21918f2290c51f819504960db464d87910f1e1e345c58c53190e1894a68854f133a04e49d094910c1e16448da934303ad0db610c930118f1092e10c8c7904962e2c1b694fd19350db6c26821918f206541b68beb0ca25eecbde9331177a30dc5a78c8f063e1d1c3d4826507be5c5463443df843231e41b68beb0f9a1174b0385450a8e182c3128c528497086463c81952602326c1258c530c4a51ec328984c8497086463c81952602326c1b68beb076e0f7c63484bd2fa6092c61b83d7162e59c464e85ef308e45aa2f7d4db0abb45643a144bd843231e41b68beb076e0f7c634831b032a184c314916b22ee5dec64e97bb1779092e10c8c79032a4c0464d836d17d60edc1ef8c690a8e088418d97d3186e10541f283fd193a1e8c90e874284333254560872518a6157463482191936092c48188eb102612f45de983f17161e5c2f78b170e2e0f6c955822122f230446438615293e0604baf44bd86da2fac85d84bd193a1e941b68beb063e1cdc3928c530a92086464d87cd07b64aac8bc8c11190e124c38a86670f2653ba392c2192d12326a2fec549265917e625380c70a49157625e8c9d0c76086464d824b10261574608894b2d12314a2aec2192556326a25ec21919360db45f587cd097a1c3c39687250e562c5c6438c9518220a9433384930bf230dc2fe8c690a962b04b728f910aba2ef49da8821063e1eac45d896f29b61e4c5c5943918a517f6c1185f9897a1bcc2fc8c692fd62b022fcc4bd0432326c3928c870cce1cac608836d17d61f343968b17054a325431c895508b211749858c8e8bef199cbf144bd897a2c5c2fb8c370ece086464d824b10265ecc30993488bef5ff456045ef84324f6464d44bd897a086464d836d17d60a949d98b8b06360ed42fb85ef0bfa30dc2fc88b907323e4456045fd8bfa1d9e6349673158117f610c8c9b0496204cbd986130fbd17e61b68beb0f9a1d349278c690a9625bc3d587f307f62ef22fbc2191936124c9558c108bdf086464d824b1026199c334876f190e323c98193310c265e7a25ec219097a326a2aec73b169d12f69d9922517161e5c629446b815a138210ccac1043212f41eb984d07fa11aa10cc36d17d61f3458b83b9309a17dc5de831f0bde0864629878f0a924bac4c48ac126f617e464742198bde0db45f585f7177a0c7c58b984d0aba304439083b9054a18bc10c839d2442263c3ee937d0f1a17f210cc5ef06da2fac2fb8bbd063e2c5c64a984d0e420ee41528a41147a060c0c28ac104420ff410c85f9191e1d9c24a85f3186e19647c891308ecf1cd41b68beb0f9a254445d93948bf30ff412588132cfe54a43b68c688bdf17dc5de8b17192a6134390836d17d60a942fc85ef0bda2b041fe985706da2fac18f87cd0cd21cd43d487d929dd17e61b68beb0bee2ef418f8b17192a613439083b9054a17e48ce9331186e323cb788b4e8bfb2e2c2ce8c868bf30db45f5831f0496204c31b85f9186e196456045f9892a1ce4bc285fc8bef2c5cc26872106da2fac1dc82a50496204c1fd85f730424ebc5c5831b0bf20e7445d97b90fea1fcc31b874d30c217f22fccb170bee60849d78b8b0f220db45f5831b309a0fec64a8721054a1f342f785ed15825b9461b8739307a195c63492272eca323a2fbd84d07f60db45f583b9054a092c40985f703022b0411096e5186e5eccba88c688bef092c409836d17d617e41ce87730bf617dc24a8637309517e6c2a85f88b3b0f4ca8244bd897a1dc4608855d309912f656083d10496204c5218a3f0442224c61b84bd1822543c05a984d190e1d9c38c878d2f66167463444bd912630dc24a85e306da2fac38f855d097a32746438667214e262c9f88b4e91275ff4c2647718496204c1b68beb148628fc1d983b9076e2c5c5c5984d2a1e02d46438ac10e321e34110859d18d21d9cbfe876daf6630da3b3c61326ba60822cec3fd06da2fac5a782a70cae58ecb6e87f7186e323c3818c950d665e744ac893127a912f625687d7148628fc9d086350979157656086190496204cbfe8c372f6659cc63444bd87ba314c3c7824b1206204c256871f0c361f7471489830ece4474b209123097a02742ae859d186e191c63c8549293e15d40c097448b3b0db45f59677169d157638f878f0c361f744c18e2906da2fac3e6824b120631a42a393450b3a15d4433811f062e0d5a25ec61b1c521c7c3c7824b120623ac1b68beb27c612f463c86ef091e124461b864718d2151c9a2859d0aea165c2cf9743023e44948018bbd0c9e1574bd395dd03b11b6e338866f0db51d9e218843b26aa321a1efd12d0c96290c51f8c2f133a06546088c5323b61c7c3c787050fba260c8b683df1716478cbaa43df832a192c617836d17d645ac9e18b4e872f262c93c93ce87270ee4b4d424b86da2fac1cb8c9b07260edc5c583b9162e4e0464e83df177a0c8455c83fb06f2092c12786f1a44e09ca1efc36d17d62d3c153839719364e0464e91cf192a250c44983df191e489c1fe8ac087bf1cec95382650eb60bd21c9cb4f072622f41b68beb2af60fac85e439786da2fac1cb82a527b22c5a1cbcc95072e327439b836d17d61f341ed92ab22f2304464387150cce1bc424992ff18f10e5e64a836d17d61f341ed92ab22f2304464387150cce) (ReplayFast.packedGroup 6 0x2d4a4e4cd471aca1a646aa4787aa9e36221a4c6710cea055413c87070efe0d243c38a610786373420d83af1b8e1bd495881af13920b046684a61869209941e1867114b205544ec8c5a8f0f0d240aa867114c227641328a590f0e102462d4a618ce219d40aa82791b92373c58e8409081a2d7c5318a6118b52d7e64e87be86930d245f74b1d8f5a1ed49b28dde8f0f19c43378ca50e0e1dfc33a933726822e7458e825d30b50d268da831f0ce20d241d9957b117625049538c9286930e440aa83d1069219fe3df85738ce219bc9404349a36a055437a867129ee09945af8573175e0d24a6884090fc219fc3c38cb4a9a34d9471f47878ce20edca68467fa6ca38c21a4c15507220d241e8c41b0826088420343498ce20554a7b8b5f0ae62ebc3378265194a46d418f83b32af622ec45c922124f222744c78349163a4c341e98b9c86930ecc338866f194a1e1c3be93d907a232d45ce87190fba0e141a4867f0c265e4aa7bd1b50ce219d40aa82790cde1b5c6ef51b58d6246d2a68cb9d02724732a1cc3e727ab2f9c1328b2c99671ea43a083e72dfd2f3e337867116b62d743598b5696bf32cc5e7826516bd4f16adb8d3ca7434e846cd53b389ca46da9d7c66f0ce655429d0cd890d3236a2996c487091a391252dd0a7237527fe720867d1b7127664ff8a5b04ca276297fca531b5145060d081a323b9400e3c9932c994f45046fa4ba1994e400c5d04c5b8e0e1dfc97f4b6dae022db25d7cc5b04ca2eba9cac15517814e16338866f0dad4c369e7930d29b54d9614d86daa10b19bc33a9084a6c736ec66784b11b6d4d7666f84b31c854d166c682bd1b292bae57583bb07722db299fccdb1c3612c4711532d8e326052931d263193d272e6668d8d057e361a4e4c9cb13925a32139c29504e54c5605582e8a6170a4c4a952ffad1a0eba972c40d06f148966d98de5057e336a8f1cdf71b820afc67551a3850e0a2c6d651778862163a8a3cdc90d32381a888c4cd08a132ae33886730b6a11d25b0cdab0cfa3742546c5872cf5299633886752a6a50c2529d56d1b0d27c60e081ad257d055664c81550d6232aa0aac66f0cea294c19a8a8d1c2a05549ec825d1b8a0cec1ed8e3082ab2a3470a8a53066a05543bf866f14ca0de48d98dc513e20cec1eb8e3094cb05543378cad14a632641f98b6117f629941d98b412ec129960aa8a65151a385452983352b5e1dfc33786750ce638c419e833b076a34f46e28b212366569c1be80ab22212a36529833502aa32648a39561151a56ac8f191ba951b19bc1d983d707b62c846568b4116c1294e3378671151a294c94095af0efe610c383866f0dea19d41e9835529aa14348ee80ab05cd294e0aa86f514a52a3654683db151a05541e98ba4951b2a348d14b7186062d82546c6f50fc1294e9dc8ba493e332b41208b2082ab32641af95af22ee47340aa89f114a6385469e8b712a96371414394ad01fe040c8ee8d8503222a325b8c7070cde19d4339959504ba37fc1eb8e3123f6583c19e845116e256c45cb4a539932055465549f18cde19c401f89f114a6553452c41558cde19c40aa80750db105568bb91cd2ac2451ca9886710cde1b5c3e08155244a176cad787d70efa16cc0a791dd2fb62e3c31a92631a72551c70752258ce619bc8bb815508a619c464c86d70f824a048e69561228e54c435895af0e261c1c37a85db029e4774056846b05ca184c5c787912b560ecc3ee898b24f2322c9e78b1aa43b037caea4aab867e52b20aac77f190e19c433786d70f824a0493e914718f254c464c86fd0e0a1df433992b308ea0554af480250192487499f865f0a4a1504555521d8dfa1c143be866f0ce6150c228851f0b22198c3128aaaa39b1dfc9395177a2ee47348f1d1470ce219bc36b877f190e4acc93e96faa39b45dc3eb91b5239a2ef28e7c037050e48228e6c03d2b5e04c48ee87c30b0a161c85d8e6d24c611ae38286f508d546d664c8cab8f7e32aa8bbd1770fae46ec8a391a38f7e2ef28bbd1770fae2ef28bbc77f07a60d5409986fd0cde1efc6438c7922d70a6452094b0a17719d433990baa2cb0804aeb5147990e50c28a1c31b10cd450669385691bd1449637a81c703921f92891c1c909b12aae5559812a223042c01850bd871622c4a074cab8ce232aa85dd52b20e9429e0db8131039a4afa655ccab0d7a1acc6594cab8cde19c48888caaa13719bc33a82d3210b0a5c12c500384822c7a7c8c00b2dcd3276338866f2502106a64dc7c32ac6086264ac1132b65323e1498418990f19bc33882950db131e6337867118d301e436c4c53a6a2150261bd83104312d061508b40982303745f5c16704252ef64738c9c9717239c10c4b4f85d6086258bc88311192b0639486cf0d191f9e1ed87e722be113a55cd1431eba13ac8a049518aaa2542521c7492ef1290601f9614947f547c2da802d08e128f60b4838f115a20f4435812982520044123495d98ce18ec63b4951809e014c2e24943a5ca02f248bd71d0e521b3c98a48998d9e5d1a449c67308e51f66040976e8ee712cc27794368ee30d9c135476d82164e123b3c3c322911d0e0fa95c88e5718bc0ef463f8e8218fa392c37903ea0df2374d25b08c51b9e31d854b0dce245c1cf89950dd21fb2305c1e7083112f63d3985889571f4c38284ab2f190f7e3e997910c21))))) (q (q (q (ReplayFast.packedGroup 6 0x3934ac582b50eba0c3a083c101008e390c7028169006a19c4339883b1082211c903958b08fa390423a859502860d7c1b38b5f1ba1004600f8e431c0a05a401a804f020e225c42089e515b634340228817247a21ac1858db7067e5ba40928d7901fe00441218ae319be597c161935d25d2386a571c6750ce600ecc22430b803e390c4f28035020e38140b48adb1a1a011440b923d112e2104027811f0efe19d4339803f06160cd41ab812501fe040c0188d790116337c98a965e8617047c5fd8de9008a38140b480350cde19d48d9956104ba374472682b506152b6e00f8e4313ca225c4208107009e38140b480350cde19d456d8de915c636dc01f8c951af2040c0928335067a46ccab0825d1c36374472682b505ba450466f923d10552b8e44b884115b637a400f8e4313ca041c0278e0502d200d419f96e9024a35e40038011192a205c01d886b19be0afc1214adb9c0a047c5fd8db72dd235e40f996c093cb034c06d80e101ca343466f8d9913770224a5b4897803e390c437889701ce2fcc6f4930b1ba1225e01a801f1c86041c7028169240e01246e880071c0a19bc44b91b31b6e0cfc4f24897823e1dfc338833506b252b41af917a820f122423e8d471c89007e0838d79020638140b4801f066a049442188b3023e1dfc1ac83570f1219c4a56835f22f637446108e33112e102c6cc4897820e35e40818e05003e0cd408f877f06b205a4092883d10ba2fec56d401f820e35e40818e0502d2007c092883d10ba225c6cc89bb15b7499c6f449bb820e35e40818e0502d2007c092884311661e2489148979c0a19c433a8897179e54d46e84897912e36dc0838d79020638140b4801f024a21044148de91376337c4dec2bf105526ee6f488971b6e041c6bc81031c0a05a400f8125108622cc420886f0f1226f44dd82bd17f126ee70281690cde19c45718ae5281e26ec6e88e4d23160d7c5af49bd912e1c1c37a81c705c526ee70281690d6a0e3a44bc1071af2040c7028169003e049442188b30f12558472687b5071d20ae04180df0141007e0838d791c0a1e240b4811f006a1df43bf87770cde19c433a8673067e0cf46db8e1b007e2fecab0906504ba46cc16e8de91c9a0ad46e88cdf01be0124acb88271036007c6e68e412ade4b0a083ce05020e3664415833d0362386a415c1071b32047c382877d0efe1bd433a86731056337c4de8db706b2225c70d95a7058626fc4dd81b32a56391c2c884e115be2b6c30a8ad6937b041c6cc882b023e1c1c33786f50cea2fec4de825d03620b9a4dec77f023e0d5c44bc107272920ae08381af1b31041e7028169023e041c07180dd01ae37a466f8d0d17f600ec0dd804d2d963254ad58e4b1aa646d49fe47898cde19c413d828f0db23932083ce0502d2041c10e46c3806a0afc0509457137a00344158816820f38140b4811f19761994337867110be21844578897020a36dc5fd8de90516041c19a838f0f5a1ed48c98e4c820f381408f8bfb1bd20a2c0b480350cde19c433a86732ac209748d98e4d056a374400f83091c820bbc23985051a19041642f88af10ba21ac41e8169006a0a1c19f96bd024a0e3c1c480070022041c082879f0f12206c121824710ce1c7449886c2a7ab139422f53b9851a007a9cac1b11b312db60818b6ca66f0d0c092532d8e0a1bd416c81d309b2509298ad35d25d306fc7234bf39c8619bc33a80e701b603840728de91a1a337c6cc81c7281a2fcc70d8db7056a567a972c0e5042946d62ca86710ce6169423a8e40a28301241418816979f2f3c1b0840d1c652f3e5e782610efe15cc3df92e51c9a19bc3388bc7178b0ea45e25123979e0e3a6e6d32d0902351e6558e4097f71dfc84d83572b292f3e5e787ad26c92fe60e38e1a97e71c1437a912328492f3e3da8e4c96db059c0924b578ce219d413c4b23810219c4339962509ca13d42398e4095a706448ee4a998fd60552541c6710cea0bcc13c8dd094b7035c0718d0494b31c1c37a931493e300f44f849d9807a296a305cc870f7d0ea635a8218869335240858d2682ab19d45fd866f0c1609749ca834902aa19c413c89d91b560ea41c883e715a62db24ecc67517f619bc305825d272a0d241b08daf164619c40aa89d915064e541a483e50e0e1dfca1c8265076229648a043a9875219c433a815504f22fec337860b04ba4e541a48dab07862db454c824115e50ea6338867502aa09e43058bfb25624e541a483e50e0e1dfc1d48a6127aa3732305cbfb272a0d241f281550efe19c433a934104f22db45ab8b2d27aa37241b183851a8e2fe433f860a96af19bc1a493950ce219d40aa827907ce2f3c8da928106922fec9ca815507ce2f3c338867504f246d4ab087070dea4cda54ccbf307ce2d5a541c349272a4ba45418a98a66f0f5c17152e986920f94383877f25d12c8e5698b2297f71c1c1a483e5266e2fec9dc460b9b8e4e541a483e507ce0bc454c860b1a012fee11c92b1272a0d24337867116a60f9c5fd8be717e62fdc3c68932a7731dfc1e98354a5631bd49dc51b59c2a0d846ef434986924e52652c6710cea0a4c13a47878f0e364264ec03d0cea19cc048810d00612ebe18f8b9d854a2f7a4c9d16d13252b4e5ab824115a52d7e3388675052a09d258ec0d715d7492c05d4a6390b6084a530caeb17f65d2c5d243498692) (ReplayFast.packedGroup 6 0x13c0898ae283e313bc27a8e4e803f1ecc10c4011802234bc00f81f10b2a090c722830f0b76390423f873d037207440e281cf1af2386c6cc8cdf02de0b74acc882712a72434083473d802234bc187810b02e607c41218789007a1df4723858b21761cf2187c1f104861e24382877d0dea354c18789531c8e162c4d087e50a2e559c26c49a184860c3c72380111a5e07c43c489530efa162c4e78d990b2a06dc0e68a831af11e263be804f00a61702121c24300a237440f8801f0b66354c3bf8e0506fa0d9c4fa424383e2007c2d98d53061e391c0088d2f007a1e2409c813123ba11ac4d08d990382070c4f88cdf2b4e386cb4b824326ba2bea4d0c0111a5e00f43c4813123ba04e40f8801f0b66354c2ca89a11af22964541ccdf01ba49a252cc1f1003e16cc6a981610b2a0c3c0088d2f0f1204e401e813123ba26846bc81090282213441a846b2aaa39040448d0d2be250aca9d8e429343004469781b7036a064470d8cdf2b4e090c537478983e2007c2d98d5312a60c3c72380111a5e05ec2ca873d01fe273c6cc878902c24bba3c4c0111a5e07c400f85b31aa60c3c7238953139e36640bd8a590e0a1bd445989a10a2e138470281cd0bc2386c3d68788934307c400f85b31342354a4e7c7050dea273a39ec03d0dea477409d846b0e7a145a52cc1f1003e16cc6a98953061e391c0088d2f02f600f4382866f0dea19d43398cbb1c361f946a381f1003e16cc6a98cbb1c362a0caaa8e41002234bc01e866f0ce204e409885d123ba2ee47028dcd1c9a1a646e891b3194a36dc52c8ad51bd1373670d87070dea4d94ab08de905c636dc56ac2bd06762b52541c1f1003e16cc6a980111a5e0d7c65d8dcd02722a0a6e6c6f503e2007c2d98d53061e0d7c65d87e51c36254c72380111a5e05ec01e87050cde19d43398d478a2e136423584e1006203d405a85e101fe04bc03e825d0f5a09ec6db8e050676599a65dc0111a5e070c0db81cd1b3235e466f80dd2b9d2a0e70d87070efe19bc37a8e0506fa29948d98de905c636dc15e833b15c12686187889688f3508c648438197f208620f8c0111a5e07c4b7d838108f205eca1889a088f3004469781f12df6354c187803d1c8a11e485d80531c82167c55849a1802234bc0f896fb1aa60c3c01e8a83217641d40db81b50bb6386c66f813905ba569c4d04a83803e555472083811ba219c42ed8a8314661a64aa18e4c9507004469781f12df6354c187803d02624774235801f0cba55541c08dd11c8e38141b38a8318422ec63df8b5798f2150a541c6fd0e0a147c044935d17510e060088d2f03e25bec6a9805112a611e40bd8380939f07040e184e10fca145a23cc77d002234bc0f896fb1aa60c3c2c58e451c8e007c37a8671155a2adc55886150b3e2a6c23c8e40861f004469781b9061d254e0088d2f007a19d433990bb2a560c3e0e28d79061e36621c0c953052a1efc2ef41f1803e0044697803d0e0a1df4383866f0dea19d40f8804f02e6042c0f595dd02ae08048ee8d9906be343404d80ad039e07340558e470c1e386c3f28517027209746db8e0502da5bb4143833b240907c60088d2f0ce219d43398d53070235e40f8807b02f611d470295391c8a390413a859f1ba20d9c5d84381803e0044697803d0efe043456d819103fa47746868e3300a20e046e88a8306d2273a0f8ccbb003e0044697803d0e0a1c1c3bf86f503022d5c0e281c1038607bc0f88e4709c2386c1d787e51c66145c1ca8131140a4afa5abc1811976007c0088d2f007a1c143be87070efe1bd433a86731b3205841878e4716ae073470d83af0fca351c6e68e4309b2145c10a81310b16216caaa92491c8257c46868e4b809a4e426e6d5cf02c2007c0088d2f0ce25b54720821524d2217c2cf88af1c8a30843d68e050f130d7c0b0867106ce1e246e8838f22f60cec6db4d47802234bc01e867101ca038c06b8e431bd23434b6a804d040a142472096ab1c6656ec72683951ba21a645f34b579b32337c06e95cf06be38141b38b571ba10c3e0b0830e9977004469785e3032a35e483a810903a207140e78e1b1b32337c06e82dd28693276a3e86d8984305ec2ef4bf98cde19c4aba4bf382164772591c10b22c9225e37a87de803f392c00f8e47164635e42f487050efa182433786f50cea225c9ec873d17f1225e38286f5003e2fcc2708e4b1c8e2c8c6bc85e90efa18240088d2f0cde19d428b8139112e2fe612e8db718e62e0c1208b0e912f00446978139164635e45f98cdf056a569c0e18d99112e55e25f9ce4b003e391c5918d790bd21c143be8609002234bc37a81cd1c361f943ed8c7a964700446978b23036a337a591c0111a5e2b6c6868e4b035a3664591924922312f3e0b0821495b7013464e49e58ce219cc23a401f802234bc00f81c51b31007e00f889782da38123aed23d2b2d007e00f8d79061f004469781d1039e386c66f957905bb0ad4121c2c3058236dc8428de8820f172c17585ce803f00440dc8d2e80230044702811f05160a1c6f48bfb1b6d004600f8e431c0a05a40088d530202090c66f82dd024a2104083886f01ce2fcc6f48dd10617299465242dd9c0a19bc33a8335067e0cf46db8e1b05ba0972121c0111aa60404023801f1c8638140b4811f006a19bc33a80e1020e049419a833f1b6e2fecab0825d1bd2)) (q (ReplayFast.packedGroup 6 0xa261c08d1a83e31bd4aac8a8d10061c1426f866f0ce24a0436c829928d21dfc1ac8d1119e6341c682969f19fd030e3e09384803f346c3de801f1a2502fe00880bf05120044b3d801117b6030c3be866f0ce607c46a3858c861f1bf420687f283e319c427291b703e20c3c02087050cde1bd4339955908a2137c0d7853295a739842758e548a671df43bf84e50e0a183c299811d0dea137c33a86731b42071c018914d0cea01bc337825b15a52f6e2728bb981f215025bbc3e902a92d961ee8258960f0d9ca264b0582be4ff2569d5ab13cd23ce1b394ac905f139492845cd99c213d4677453383d62ee2144c67109ca46dc6cd84eb09ea36746d3866f0ce6114425689f1199a597c413883f2cf615849d7877d051234842c681d728ba57fc6a04289921a27c466680d5006659ec2b080410cde19d454681391b3e11fc2998d410b3e5b440b2827b0b9a096c3d68d870db60a246d44533827204c409a8879199a035401980b90cde19d402790a7257e569cad6825d16ee0d7c6c38da90ae6321c6c68d89050a0bbcb2b40bf802219bc33980bf0a66366c22884ad105e27c4a1b8ccc905f19bc3398451095a546c338899f236e014c05c86fd0e0a1df46ce85212aaa16ec6cf8d41091220bca8395331506359a417c4ad0ac21c1437a8ccd09be597c2c488272ae23482299c0110cde19cc29989f108a212b4417943719c120be337967b13e24ebc05c80410efa19c44cf88f3035a20bcb51858c91e7014c3be877f0eee4afc098858d19564b0a417c5610efa06b42c68cab0ba220bc040838119e120be1c08cf11a7a51946b247e7831e2b4a299c0b900221bf4382877d0cde19c4339845308a214cc8db80c311e61482299c0110a6602e438286fd0a3e19bc33984510e0e1dfc33a8d5301864cbc6868d310a1a06bc0e391251b7245fc70f83af16c914ce06187e701721bf438287070efe19bc3388d750a3e395466f8803095a06bc05a81c7224a35ec70f83af105e14cc61f8be707722c1a417cc3d160a0ee45ed45338916036c359882f0a65337e337867319bd35d637e87050efa19bc3388673236e546c290845111e75554a4047e781721bf4382877d0cde19c43398e4f236e267ca8d852108a21584aaa85bb095a35640618d332a0e517467288411052597a05fc01111e602fc6ba40c38382071468640bf817e030c3f38e60818719bc3398451095a50dc06147e78f7e0e02061d67b13e2011467884810186334c06c828d0fce35e46d581ad198936ae0ba811303c2054c1af85610362336cb078cd69af359ec2b089f1198e06b4662884b82be5eba3f3c0d92cf615844f8804119961f9c6639419106620fc4258d788fcf0a3406c8481008a02e402792bf01fe042c662944b02d2335a095c87d106d030e4f8967b0ac202e4020812b1996021c061805d017a20cc41f884b1af2331c02792bf0216335c0b48cc4818727c4061930b19a20bcc3f348578bd2169442b40c3acf615844f880b90082332c04380c3106620fc4258d79198e013c95f80ff0216049c66247e7881a3372095c9f119e24ebc67586732cf61dfc37a81ad03621f9c5fd8cdb229a1efc66b95ab0fb61ed45d140bf88b202fc06a80d91b5627c42b98cd2817f19bc3398451095a116438386f50cea04ac41388332cbe36ac4f8857319a636dc05f8087199606b40d882e719b61434ad5917d199d36de1778c8719a136ae337867308a202e46d54d79a8ba042466295db1b9904ae41f86730cde114c2b0845901721c1c37a86750ae635e40058081010e36dc4f88ccb035a06c466282e702561434ad54d79817211646bc866f0ce611442568045017e20c491e80a31b6e27c441f86730cde114c2b086710db209ec14c8cd7199e00dcb5e8d99198a37365468ce89b6f19bc33984511b571bf4382851f19ca135438287070efe19bc33a932f035e44940e381c10a1a0ebc1ad8e231a662d946dd4d79990e35e46ea82ef05e637c42068e389af3321c4f885731af200cc66882ef19a535e66bc8c87107e19cc33784530ac201146e38dc9051636646eb8a8d1a4a5af48e695611b5535e641f82ef1af1366623f96c49af319cc33784530ac219c436c86d725020a646f08dad2d7a349c54687c09aeb19bc33886731b3a27c42288ccd095a00cc04080d50146209c4119249017e35d46438d8905de4a046c64d75808a36a42408b771b3e2a346908d9102d20a3c40d4b77808a5b1c6c848f3802223cc5bb8da31aa719bc33984531a8f18bc2284b7791e62ddc0084d2f87721f725bbc70508b21bf405c85270a3e19bc3398b7719bf1144686862f2cf52dde38287070efe06bc0e49125038e07041d78e2b1a72200c99783570cde19d412e8b651b8123ce38284590dfa02e4293851f08fa0044383877f0cde19d430988f319be34340d79125038e07041d78d751a3e200c997967b229a09746b48b6586862d945bb83b915b13436382866f0dea19cc26f845099bf359c66f80db199a020425988f50145337e30987050dfa02e4293851f0dea06ec3f28c39037632ee3ed8d94977316cc32e48f38cde19cc47984ad08a123ce23e80db0a6223cc92495f095ab1edc10c4a8381b619c48db84e514b314c4417c82f11e527c63378673222126867348e510b4a357a39ec3eb02a90c3e72f84eb1ca50b760ba93de8487) (q (ReplayFast.packedGroup 6 0x2e8e00888030a6215cc256967b0ac202fc0208cf11072597c6c28d1b009a32545ccd6191ac92dd602580bf02ce00d400888030a6212b4b3d856109022a0c40b944b107a002c09680a3066a565466796bd19ad2a0e298828f19ae00444018573095a02fc9d482b5210a4c2c941483981ba023c9f2963c8a632fcc0dd80f30cea19bca06801113e20c24aac8a8d100612b4b3d8561017e01043be877f0a6203945ed8e5b1a6636ec6be804d01124c2c04791dd1baa38244218845023a0cfc49181770c3a01f42f4829b1cbe39842d9820128e20d7c0ac453197e606ec00889f106122a3440184ad017e2dd46998d1f173233cc5d18839249223e442d821500ca14c454184eb1a612e8e0088309151a19c4af89419276634c25ccc6750cde50340088309151a2dd469189f11a662fcc0dd8b99017e01043be877f009a022498591dd1a4a34a408e804904fa05b46558d3108fa44225bac0112cf6158405f804116ea013404491dd01fe56fa5bacbf3037619d4337940d002227c4b3d8561017e2e8c6aa8d111b3234fc33a866f281a00441848a8d01e601045f981bb1ae227c46be877f06b21bf4382867102ee32ac03e851f05360a4c6b58d7b1b0a13ac5ba4d99820656fa688c0bf02ce0044184967b0ac2341c67c8d1119fe33d41438cab1a1e012c23e881c9aab0044b3d85612c3202fa5d1c0bf02ce0044b3d8561009e014c6cc96190022200c25680bf1aaa33d423e8ba29b3302fc5ed80112cf61584b0c8d589af311f49034d5d8902481a5f9c011061259ec2b08bf3017e059c33a866f281a2a34ad5812d1aa720f442e821699bf46b40964bf380220c2454686750cde50345cc80f313e202fc0208d3301ca2fcc0278177195601f46988d2904f6012c23e8c3f82da48225f9c0bf00220c2454689f11a66039433a866f281a348c68e8a652b5634a465282871a4a0d9cc1443098022354c1844b5f8cde19d4ac2940d25052ad607695ea903b040ca2546c3809e2fca184c0110cde19c464d830913e21b0c36c430999361df433980110cde114c9b095610b1a04c409a8451017e1c1437a84df187e15cc6ba830919be37d46d6816f1aba2d7c40e827d1b8d20762b98df50ce619bc2298561008219c45af8ab51b8e559c6a48049133e20746f54d5d802219bc33984510ae602fc6ba8453026212b402086752b5e00c403f965299bf0c2405f8c9b002219bc33984510ae635d43be84530b1a04c425680410cea3574027803100fe028c91e885d19be08726aec011193619bc33984510efa114c9b095610dea1c1426f8d99061202fc2b98d75187e12b42b086712ace35744cf8d791b7e0afc4ec4d998cde19c413d86d89af355a44ec82bf1a8a20746dc49d9aaee02a2184c0bf1936004437a866f0ce6114438284df0ae635d43be845326c2558461f858d0ac219c46748cd3199e05bc14283092ace331c4cf804719c2207623f881c861315cc6699561199e0a1405f816f1aea30fc0278d79198627646db8cdb057a0874b5783089af302fc0b780110ae635d4338837d19c2012c23f9208956b19cc33a804f006256b40a98157257e031c1008ab49aeb038c06e8cd29abb05bc0b08d5c903b167c40e48e784321fcc4734d47809601246e94d0d98a21ffc62a46c380de1b0a66fc16f02da383261fc0370066333a5edc0e52b512e8e2759274973300d401b8d229727313c35a8c4c92bb1bf438294690192081428d482d9cca56d472a46c380821df433786f50ce659ec228858d1b4204c48ee45339aca12046aa4353811202440ee40cb8ce22e4c36183a90d7a2e62061c10929bd02fe05f8011019633ec061828913e23334019866f0ce61144256967b0ac24ebc6d1877d0ce215cc6c680df0a6625746cf858d15b6359cacb8827105a248cafa861d1b2a17a46d38509236e366c02583531b0e0a146cc8d9086a70d4cab0495d93e215cc2998ccd1b1a037c337867308a212b4b3d8561151a34846c881690152209c41f812d066a5584a9b45338cde19d415a850d1395030e02680410e0a19bc37a86710cea19cc6ce828908a64e1406184510ac217442eb8a8d2ab2267c6c88d2109be366c8cb816901d20224025807d00624a0413d80ff1b1a039ca2542899b5236443df87b5043107c63ac953c819700445cd81f10f7e032c4f880f903e2556caac8a8d00821df43378675268615041448505249e142402685c5192a07741e983d704ba05541c0938111ce552c5d1437d8a0a46da065c1f12ab22a3440180410e0a1bd426f87bf01e21bf4382877d0efe19d4339934305120134044803106fa032c0d7811d195616cc28d437d8efa1dfc0f381e3023907c6aac88032cf61bf438286f50ce20df49c281f109be1744078899f0a3e146c04481ef01910df633786710dae5564546857313e259ec2b0955b00821c1c3bf866f0dea19c43d685d1133e550c36c860b217609ec14c835905ca14ccb18837d03ce57a4a0281dd08160de21bec7070dea0b943bf835906fa35346a28d491a3a331c15f833f15c10df63bf837d0dfa1fc45ed895d1c0e50fc709495d8dfa1fc40aa836712ba0d9c0b18d3b19de37ec6e1833f0202531c90e495d92ba30f63fd8bbe97b71bf43f88dd3287e37725cdc0c319351b0e3388b9b172514ce6798cc31a0e341467f81692d7a0cfc06f93e50d85) (ReplayFast.packedGroup 6 0x503467f867d0076018406986fd0e0a13942928349009e007cafe81770ac201f42208293119a340445a95ec803f035c05f83090ae6007a1a4c4e501ae343c06b83090ae6346c06b8cf500220c2402f830b1a0257b434c88e110fa5104683424380ba01841a4418f80220c242b980d7017e346c33a866f281a33fc33e805310ca14040c780d7061202fc00885731a3619d4337940d19fe19f44f288650a02090c218877d1956200c0e7858e9007344c00888030ad2073c67948038cde3132121cd1900a60044218877d0cde3454323818f048632ac67c8d130b1617a42b28c48831f08443378cf514ca341c6528d0106ce2a44104818f15c502fe05f837d8a0a219205fc6f50612200c0dd81bd0fca0044218804d2a661df42c887052d9618241218181007602248ee80ff261615cc33a866f281a035c02e86710b8a23e427280bf06fa296c68e8d3b1a463494698867d0d321694637437d86fa357a52dc05d00c20044337856b024e20ec42088b511a6296c6248c590c32111252dc011086227fcaf68b60817f35946e280bf1a7a38c472a85a513430d0c9fe48f98612013401d808923ba063c90c4893802210c44ff869916c1200e04480d310060332432c6711125200e401804d007602248ee80ff061215cc33a866f281a034c37e84e50a12141443288f91aca27c43fb8a991c7d23e633a83090cde5034044880309ca142428280d311f24c2c00886fd0e0e1dfc3388d6b1ad234fc6bd95ed045227c434c88e10fee0ec46bb8be710fa05541f594a491f319d4184866f281a15cc044804d0076477407f880309ca142428288650efe1df41ef930b01a626844f888f9019127c60ff80c8934300443be877f0cde19c408e8d451392073c33e957d18fd23e633a83090cde50342b98089009a00ec8ee80ff10061394284850510ca1dfc3be83df04221bf438387f704160ec40aa814b11f21fac71a48f9809a00ec04491dd01fe0c2498586750cde503402a88f90fd6373a47cc011083e19c434c95ed17ce236c47c8db507d60fa459348f9802200e43378671045219f4402818518fd21963bf877d07be0c249858055002200e4383866f0ce237746e18d831ac6394c7378229083e19f434c95ed158e31fc46d81ff100a0ec40c28bf090070c24044804d0076477407f930b00ba01840698011019a13942848505100637746e9841f0b4a0d261a48140900703fc02e85372ad604fc1b38e130b4a381a29bc847223114ce007843c8a635dd409f437d827a0174030801109ca142428289a11ca2050420f8349909a237c22f430981c635d452d80e51be2034c184804d007602248ee80ff069237ec28480cc8693085c42d88472ad616542d289e51bd50c26026803b011247741a48d49048635b41848d53011d0c266a482430efe1df4aae83df009a00ec04491dd069200442b0856b1bee1344a1293d90c6902fe6c28d1b2d9639ba008c0bf0a62059c01a837d0022200c256967b0ac214cc4f88d7511f20c24432885d10be14dc66993b919c1219605f80110a6627c41be8d7510c90c2647c8011061259ec3388a8291f302fc008853313e20df46ba853102ce23e493080bf00220df46ba853102ce200c256967b0ac220f429b812d19ae0cd419f9561199d23e605f80110a6627c41be8d750a62059c40184ad2cf6158467892610a6f48f441e8f91014514ce1be80110612556440187050dea137c29b8a8d0a6639846ff8b9905163852299c37d0a662e8c147828d1bc114ce00886710916120447c8e4f10be014c29991b6974714dc00885312cf61584afd80be97332e64025847d017e14c40b380112cf6158440e884b1b0a090c6b24b998a620044184967b0ac202fc72a8cab17312a3629b8011061259ec33786710dae1b642e8827b0532267c5d180bf0a62059c008967b0ac20874afd885d08fa20f45464ba38a6e14c43328cbf1c1236ec08288f8951b14c4008967b0ac236e4b5e8e0691f314dc05f886597d614c229bc37d017e03940718df08a6720fc37a801106125564401870509be02fc29881672cf6158402086fd2aaa148404491dd01fe049a298c011061259ec33786710a62267c2e886d700220c24b3d86710a62267c2e88a8d04322fe469e453180220c245468803095a02fc1be8d2701c634c42988d3308fa14cc29b88f910ca085a299c37d00220c24546875f1a4d14c605f837d00220c245468d2701c6200c256866f0cea27c466285311a7a34a40b6821d10ba48f405482b5057e1434691453180220c245468d2909020df40088309151a349c14689f1198a00cc05f804b01c630fa1bec01106122a342b985331a7a0df46988ba3051e34a21bec53100220c245468533198a1bd4aac88030e0a137c2568671236e0df4272943719e52e8e05f853300220c245468d2902da14c466280dd006615cc69e804b170f1204904453380220c2437a9559151a200c382853109be15cc05f877f0ce214cc06e80d719e2330c1be930b19c233445fd835919ae1a64667833f170d14ce29980bf02ce55da5bac3811ac914ce00883090a6259ec3388ba316ea14cc6708a83933e17441c0453397462dd454180bf02ce004418486f52ab2200c382853109be15cc256967b0ac2010441c965f014601fc002800b28965864299804f195647740898d7a8a6719c4299837d19e9)))) (q (q (ReplayFast.packedGroup 6 0x279429b8deb1b1a35246fa859f3016063c0e281cb1a4e329c1738101294e027c584418f802210c438286f509c2063c6fb45cd9226041a29bc309097715cc64d43b1861201540708e091cae1f0456a430980aa038418480df1be24c2c6ea8d590cde382453283670ae639841d887bf0f6a2f121d8c05501c2037c6f8930b1baa356400884310e0a1bd426e866f0ce23824532836717862eac33e843b26c62eb4aca813917f50c26069854100220ec402a80df01aa34141be8deb083e3524184817d00c21df427285090b8a37ec2ed85a50ac2117caf188db096a20f46fb945d0b0a349a1d8c30902fa015406a80d3002219bc2b984bb06fa33d468d8a651a0e329468083670762461c14b8cff0cfa2eda1d8c0110cde00fc1d889f6897712ec2b98a65194a27242e685371a36343c34c8d008b9b32943bf866f007e00f4c2185cd1126451c4f4840f2b1d17363bf9843007a00fc6ef954b1c2a0d9c4ed44bb8ae61dfc33786712616299425d8537007e00f4527984313f227b4aa58011086219f45b0954106ce351229bc04d0ae61df491d87bf26861714284947c89772994008866f0ce233d468d8d011a0e0d9c4fd8bc313f219f491d829719fd0ec633e8cfe8613015406f80d5003e33ec6c6837d0ae64c2c6c493a11b5235043388d9114ca1efc1b387b5178d063e25a856517fd052eab389e480ab01546708053198e007c666805d002210c4382877d0ce219cc0a5803d038a06b4675860f1996273c2c581312aaa4774677847500fe17a4963414b998a01546708cc7003e333402e80110efe19bc33a89e50b2a052c2b58ceb0396336c1ab95a727fa09741a18cce829757046624055998e1df422c8055198a04040a586370b8a063c2d28ab0831f169431b8011083e116400f8ccd0dfa1df43bf82430b9a330c0f681e30fee0f7c417815482970154663814b19ca039c669930b19a23314080801f199a017c2078bfb19ae56ac479414b99de007c666814b198607bc069962e829701546628011083e331c03080d919a615cc678814b031e33ac184867d17f6333a184c0110ad6110446b884528b9063e00f8ccd01b2334c662805d0396336c9fe833506865654667414b81b60364669857319e2007c6668cc50202004420f805d00c210c43be85950b3e1684674817d0bb615842c886130366332c043945d294e20ec420885311a60624220867909750156663801f199a034c00884310e0a1bd40bc80550b2a16942cf8cef19d2052c66180db19ca176c2c284e10a85052e2ca801f199a034c382877d15b6063c0f78ce5038a039c3078cd3061e197a02ac01108621c1437a805509ba33940738cd32616334400f8ccd198e00440e28ceb095e335c53283671751015600f8ccd007a004420f8cc700ba018402a8cc301b2334c2b98cf1035a332c0848141109a214446f891308c61a64668805105264afcb26810719d1015600f8ccd0022107c6638adb1996042412184e5038a004421887050dea1384b05401f80c2034c00880dd01ae0c2400f9589198615cc9858cf119a20df4670841f0d320154663814b199604240c784630a4655aa0c7c37d19c21694b0d8cee829700441be8ce1083e2b6cb658cc519de169405fd64b12d5015606e801f061256242b98cf101ae330c9858cd106fa338434c80bf009a325402a40bf802219bc338803f0296293a02ac01f01ba0c2406b8cc326163344ac4857319e20df46708699009a0044383877f0cde19c46658055007a05cc05f8cdb075e2f9c1ca8cdd03fe48c414b8ac7029719f466740bf803e037418480d719864c2c66895890ae633c41be8ce10d32004484d8ccf0cfa102437e87070efe19bc3388cdd07622f9c56382010fee1cf45aa405581ba007c665830901ae330c9858cd12b1215cc678837d19c21a6402680d300221bf4383877f0cde19c405f909b199e19f402a8a4f13e2477466e83b117ce2b1c100814b0fee2ddc5e14055803e037418480d719864c2c6688ccf04520044ac4857319e219f4662810306fa338434c841f00aa018401c866f0ce201fc0098809158e238c42c82012bda118c0c4863919dd02fe10881d4803f0c2407280d3002210c433786750076503400f8bdb265a36ec02680892616388c6ea80bf0a6e35f40c786c31a660d0c8d745378cea19bca068dbb002210c438286f52a6634ccacf82b5304e02da0c7c0e5003e356429b818e8b7f0a6c044803b0efa19c433980c912ba081423a918702f616fa0c7c0e5003e0c245ed804d007602248ee80ff2616375402e80d30ce219cc0a0813f0b2a0da423a895d1c7102fe072801f002219d4184866f281a36ec5ed930b1baa013401d808923ba03fc218932d00ba21a44378841017e3564a4e83671c1102fe711803b0d864cdc699401f8cea0c24338953501ae02fc00f8d13031e343c00883090ae6346c33a866f281a33fc33e86711a021a6440187bd1941200e2b987b31a35007e06b80bf031e343c00883090ae6346c33a866f281a33fc33e8671003e33d41858d010d32299468383671785007e00f801101ae02fc0c78d0f083e0c242b98d1b0cea19bca068cff0cfa00ec069804f02ee01f468382931a021a641a488d52d725e0a1a4c22900c2017c43e8871125609acae283850d95007e00880d7017e063c687841f061215cc68d86750cde) (q (ReplayFast.packedGroup 6 0x297452a87c70f220eecbe887dc807b292431b807100ea006418a874709220f8c256853f13c600fc020807309f22704150880f1be6423c6f791071316439c161803f00e20f8c256853f211e278c01e8f9d068a37bc6f983d5008212dc25a873d22a225843ee8a5d14a21d84358868e901f27a401f82f106060afc4d983fd214513e601e803b007e3a3c761833f1db501ce038807500320c543a3849107c612b429f8015019a278c1ea803d007600fc0208f531cfa3ca477f8a2b1e7213e425b82bf06860d14476880f1389006603883e3095a14fc00a80cd13c600f401f8a4900323ca477f833f1e7d0066524807107c612b429f8019135227a4b39801b07c611c44f4807300e201d450d83fd11f2489c9198a310db21174359913e8033292403883e3095a14fc4f489e307aa29744d98791003218dc32b8651143e289c95083b72f32281a00cc9b313d20f8c00c801b00ea1014998827113fa11cc52a8265219613d48674a498a5228da515c03b00823d4c25a8e7c93ff0c0ca7943e387c62924bfe89a893f71ffc10c49e5867e40ca4c9d4db0482264a1eac9e507aa278a4f2c33500e20f6c03a87e10e5a0c544e88a3713ca27024fcc5b10bb527de153863e93db1e549d349e987c6292225ec2650979027e04f8f531eaa13a47a845bf8e3a1cf21f1ca3713a216fc4f483d507c527a6038807527b20c521f1c9e513820f8cb9949e5ae0a01c401d803f00820c0c51589e304823afc84592ab0a86282c258908e93bf12cc87349db87864f5a4e7c78f0c7a607a4e4c3eb2785268618c886892bb13d4a1b49378876186c4794913854a4c343ad92b891f300fc020935291eb0fa41dc8bae91e74df493891528b7f16fc52243d5807a00fc1ea484b808e212a449c7a522e121be31d92a09007200c27043d587aa0d72434c6672499219619f9014905f157c9474803893615023fbc54129651f9e94087be8f0f1c845ce473d8cce205444092b88d871e4c96b4679a79e0ed449b465f8876454a2dfc7fb146d163eb2f84eb11e914de20f80692c0a238c2b0945508bd0ec607697de872b03bca50430ba9860c26a2196e8851346ec2be8782831f1ea4897414b8e3653a204fc09f227613ac89c409f89ea13bc89b4055803e0044218877d0efe19bc33a8055013e35040e481c1035e071c6af8d1d0b2204746a8856b061233d406c814b1a923594a068d4522fe19f4ac8414b813e03642b98d48825f1404432409f80aa007c069801108621c14383877f0cde1bd433a809f038206d40e781cd1ace368c3f28d95075e052ca06812f1b3a136406d84af19f632ec5ea8c1d072a4bfc2df8d96825f007c02a809f038219d4337814b281a06d46b381cd1b2a1bd40e787e51b460044218857325fe04bc67d8087031e1f6c33786710cea328ca9a93a0831f007c02e89e510ca14042ca94491b4d04be33a866f281a004421881c10ae64bfc3bf81b50e0e07341d78d950dea073c3f2867126160c241be93a1025e2f9c5c883b71945052e02a809f036a007c0e081cd0efa1c140e7860f1b1a036467d8309026204bc0a595610511052e37a87e51b461c1c1718d87268a532a04fc0550076007c02e8061002210c43be809f035e06ec0de8d211b461644080856b024e20ec45a814b1b1a03640738cfb1b3a01341be96cb0fce366c6d39433083e16949ea414b803e36546908055002210c43bf866f0cea50346c3835b0761027e02a801f00ba0044218877d0efe19bc33a811d0612027c6908cfb020203646c6940d0ae60c2c6c392ff1b12052c0e98d9506860494a2195c482970c2c00f8d210022368c2b587872899027e3be877f023a027c02a803b00ba004421887050cde19d40be81c9038e44942c8860f029603642ed8595031e50342b9830b22fe14dc69c8e2b1342370229bc01108621df42c8867108f2145c256846b23ba014c9e28053002204042b594a713be387c1a18db8831f00446b68df71a4e04242b5944e82971df40e48011086216440be830919e634542b585db0b2a570a04fc0550076004421887050efa1c1c3bf866f0cea19cc2c7809f281a063c29b811d0cbe07240e3912522fe183c1d7814b1a2633cc68a8d0b19fe15a41a189df16ce2de45bf80310772186405580ad15ed052e3bf8055013e063c29b865f038e1df40e486750cde50348bf9125002210c42c780db0cf215cc0a58e651a6e36fc7138e630cfa0d0cab246798efa1c14307801108621bd426c85171cb5052e33a80550cde50343be80110862163cab389e50ae6052c69c8d232b0234f42b28c4482970044218866f0ad2052c72a8e1f1b7227fcac8414b8202052a32fc01f00ba00446cf8d2119f615a408080db024e367441d956713ca211caed8d9a8a6f19d4337940d0efa0044218858f003e1dfc0d781bb1b3e34846c38d9506b615a41d8c34316fa15cc97f418f80aa00ec069877d0efe0134184811d0fce4bf204fc01f013e36346cf8d2101b2039c0808cfb1b3a0df46cd814b8b3e063a04fc0550efa1dfc0d7811d0612027c1d88d130b3e052a1d8c59501b237d44f2859f1bd5052e6828d0f02962e7a04fc061013e03646798101031e344a184c03b0cea19cc725418f80c200442b4922a813f00442188df51a4e329c080922a80ab007c02e801108621df438386f500aa037c18483b12ace) (ReplayFast.packedGroup 6 0x4c049dd8c7d2d1235aa6bacd7504e12c2658484129ad74eec62b8d6b078a1f84387915f27b24eec58d87cb0cce090460a849327ce32645a9893105421cec40a4d7787ea4be26bac2950f7d35c621d92d527cd35ae9dd8c8a97672ecca7d4d69a44e1b643df4d6787ae07526b1c29906b135565c78d539a8a2d4a6a8c78124e5352624284409a8b0f9c00c4869863621a269fc5d1043134ee15f9598884f109c2294d37ac66183c088813a9557040c5554d31a7560d5419282709a5f0404ad1444f899a113a693c0d52b2d34960b285cf24da13e24aac66908ba2552691c2a5276a22ec1cd4d1f8cde1e0a298c30b27b648b2006c27f291220cc05d800b001a14c268ec17b0b0e176a68cc5b31a2b07acb7d414586c60512689c1090b360502060c4ef0181331e1f593f8978f16c432d4b098f7e1f0452784148bf30884c1543398cce0d0c19c97230d05129e14896de84df458cb13408d811a02da0a7d4c90a3505263a5977923da11bc9e9826f052a17e40a7877917fe129c99c852501de01f40498543029261020a7d3d323da0a54137846f0e965de466385bd2436053c0bb8bc719ae14922fcc1510bf22ffc2e24267961204ac1334d118f965e82687c02b04ad34361b395ce9a1700cc01b8039006a3e3474284d51f1128a61fb93e893c300e44f091531451341e4c487dc99e71e3c30b8cf326364baa67cc03919f24472682c033007218542498715261e33ca680c0f3062933fe1fb93c699f7469cb8b48cb8f8e152446592988c4f189c8a94cf9806600e401a8eeb039a3eda67ac03700721e543414cf38a925da2674c34b25360b22670c2f1161133761b393fe91df09e4017847289ef1e9c22e873f0c7212542a588ef09ed005600a90a699af00549184c5b802a316a668c01530c912ae00a84aa8ecf00543b3424b802a092a667c0152641331e00a9400998b0054be04cc3802a5e5a65fc0152f510f1e00a83c6865b005419641a5802a069265dc0152a2d11b600a846c994f0054b794ca5802a48e2650c0152451326e00a9690992b0054a874c7f802a4d1a637c0152639316600a914898930054a954c45802a5aaa61fc01529a5261600a8984983b00549fd4bff802a4b025fcc01524252fce00a92bc97e300549614bdb802a48ba5ecc01524752f1e00a91ee978b00548ef4bc3802a47ca5dbc01523b92ebe00a918680630054018407d802a01f24efcbaf13be43d425890e893bf12d44ef4baf9daa3b4c2578ece975b09fc14590b694a30a045284bab85820af4761453788f614da5d1c77d274600425cfc78d23a125b63338795063225b25cec01524452e6626695ef04a2115a370c7c70dc12b1e39d8ac6946f012c51b45fd8f9617f247ac72111e9006618d8018972303745e74b7f85d63432373c7a30dcd0ae637282b892cb1e8c4b24b798f96609249ec79112792dde3c7981e8cf30a9433c41f18a4e07c25b3c7211a5d10a6380842896c31e4ca734b558e365f22483c71b120d0ffe1da83fe96731c6cb90412582be0492593c1032b4527c607689f09613035cadc44698aae11a257bc73716712b8e06a97d6941715345054ad583c6542a563c71729e126063938980870f1e841c34a998f96471a548c73525452a363d4921e950759ec8c643ff8f2a0ffa532c7cb2ef929763c594e294b71e2c9e64a558f965d6a04cc7050131294601c9604949f005414d923a9493492cafb41258202049200dc4b12d86209c0518005001e006a522c6a5258928de0728d78946312c43fb445f82be04042d2845f2b0528ae00a844d0aa647cc8ef80af09c1069e00a81a720e9289e3fd8a46943f1ff410c458d8a9a17442c64a1b8de61be428f45198a322932509d07709d63c82505c053009e17442e04519a5b2291c3fd8a3a8617252ca7691d8845308a418545118a3214443864a0781ae46b2501c5b326d127f6923810693e72d3c55649e982de08524f1d1750a3253d24e8c2c110551dd62a487a50e6e0fa4b83877529de265491087ed0be60e7a4e2d51d2a36590421185b50daa1c9c8f496649383035c6cc49b382d2037408291a888bf20d446f80bd001e117a1c4c169067e0e224d4c41f08f6110249fc03301c2206249dc03301aa203234dc69b127e13da47cc37f27620dea476d1271e9a13ac894480f82da084a3fbc0dd2c791d9601a80331d051cf61408367071a56340a2472385e20bbc86345779e763ccc1768f4c858b1c5c1508303058915c684e94e5223d14fe0b4881c89f305940a044b78a522f621f1c5770eca15c21eac2e105ce08bc12d4345802a01f414d87be813f0054b5587be80eb070c0db820680e7417478d84eb20b501c606d84eb018101062da951f005a11d201ec78f0c2e4bb4b87403b86ba0d5c14b823104b1006e01c84b109064c1200ad28b00360054505401b807627a41f1801a8077274400a8a0b00e20f8c2a089e3007a0c644f483f707ca28dc1ea803b0082138c3098a4513c61c4c50180198f22006201fc3b7278627dc45d875b1f4900f64f483fb13e5006e038803b00821fdc3f94019876e24ea00ac01507c6284a00ac9d10032270401e807100ea006418a83e3095a14fc4f48015019a278c00d804105424cc4239809f00e600fc27c880f21ee13d4876403f807600fc73e8f29057e3ce2039c7230922278c1ea8529095e))) (q (ReplayFast.packedGroup 6 0x3c3c78d8f152dd23bda6eecf5f1f9a3f4cb528fce9b8f3ddc7b98dbb82c61cf26dacea109d639ca0f6c1ed280535deb19980699af60140504be589ea2f9200dc4830035320e223803098eb1b5c8db970c98e71efc36a807c98c7152c97b97b28eab2f148c842fb854e1d041f387a9129a22ec17d889112820bd43aa92a6989719bc394870c9867185c9d291bd25d530c60268cd697cb035422f4be188fa585a5eec2cf176b08bc12b4bab8e0a1bf428f4b8389d657c4a5d8460825305a419f812896f700d4ac34b3582be577a587c16f248920e625688388d4708b435180510d12466c9068bc52c112c3607284b31722216c42e8847247a511cab54b0ba97e540a252c54f094a18943044aefa42e0a546984aaf97760e1410c4a3580f628d254cd0a522060cfc7d948f191e254021c3c027070d09d611a827494db2a1c54a8a6f261a2aea52ad2c51b5611d240ecff7201a402c7b380e3009611ec40e46238c4646fc37c963285770c6c15d4a3dadfa330a4e1c0ed00f925ee4bd8e8f01be3e724bdc0e101ce3a22417cddd15891f26143833f14791dae34494e48e1f197c387876b067e3ef42598fc08ed7444c259910c8e1f42ac25990ac8cbf3a4476f833f1d8d15c61ed814e8a6310c422880112ec50f1e07580ed08310f1611b82b3070f009419942bb86322e9a15cc051052a01f20c7c319031d053e980814f22f231cc15d814f105e2cd415c83c71b761f848bc915f27b247e41c38be11ad60f14a57825d08ae31dc3e482410f2a35d4333870f0df21bcc5da8b47188e0a84499830308764f9c63a908b12624c24355829b062a5fd4b5487c122de30c42d89338870f09041da82a529b64c3445d9279110e4f9c95c875b18950aee0a793d9161d053e15c87e10df64f640a783ad07ea29bc15d86670fc2053c6b58b351b761c3c3f18613070e14c42b891f9167515c624987450542344448d89990ed617d21c3c2bb105e09043ca87e10df60ae40a783ad07ea52bc1e293bb1ad629f4bf697c5151e2afc499973b15790aee0a782b90fc21bec1d683f522f22aea0a7d17905762f944bd8dbb105e536c45e88130576053c59a87e10de645e48fc8c8b0fe61fc41fe863712962aba15dc97b105e36ec3f0870f13260aecb448bdc857725ec4178241029e2cd43f086f3302218dc3f88bee829f25ec59a84930f9620bc1e387e10e1e1f8c309917922be4f640a79689070e199c3ca824117d21cdc5ee854908764f9c6b889071262171c40a932b0576115c2b8438792f6053c8bc8be4829f5a246dd882f29b622f440988bb054a0c6c59a87e10e1e1be437987e30c2645e48af927909261f2c4e187970a92252cbe583870c76197c31b8c631866320c237814e9387313462887370bed25ee59a917927b22954536897b0f82171c8fc8dea92f725ec9ec89c314de371c576497b8c7620bc18d93d922f22c443ca86670fc21c3c58a8b0d25661f2c585897b0ee929b69ec8aee94ab4f6458d93d922f22c4459a87e10de61fcc3f883fd0c6e14c49ec968914d920be1e393d915c20f1c5c182b9078e1f8437d882f075a0fd4543482f878e20bc5c449658fe218dc298482fad122cd41e39179105e2e141e38b7b054a1f8c30985490f2610ec52a8901281615ba489c31f0ee920be1e38b688573244c3e08181078e36ec3f0870f0fc6184c8bc915f27b22eac5708b6f17122e1415c8d6b105e2e3a15cc6670e6e25945c085d116f6527c21d8b391532246c47482b8905f1f041e387e10dea1bcc3e79689105d2eae5d589138fc61f040dc917922be36d42e38181078e36ec9ec91f91bd2244c6bb8c471bde2c3a6bbcdbb22be1f8c48991f90fc21c3c37d861322f24f646f98b0b189a2ab46bb899317b937ce3cb949f0a92246448f88ff244215bc21d8b111576536c6bb8be49bdf31cc120843b213a3e2419e90969bd72c44587922d161508c6118825c9bd3097c14b9838905f1fcc1fd87f1105e046c1fe865d03564ca48cf4dc787f22c22417c7f307fa493c08d81ab0052009c4174bab878e2e0a59ac3c71b76457c4898b6e8e732eac6e347358e761ce439a8b34972f1e4c3cb8b969bbb5fb455b4dd7969a14a459943c7ad121f8437d86f90de645e43f194d51bae0d549d5835d064a1f043df81b9026607140e785db083647dc14d928129620f1c5d780ed0135375e3df917927b21f8c6eb8357038a35e4017841b052e466ca6a93010fc21bd437987cf0f821e0c2af85ad29611a063c986809baf0c9428687be960714a45814dd38586374633e8b109b9f2fa425bc4b717a537366e6875f0eb640ba6e6d0250eb240aa6e3d09f057e3b826e1c1f303a936fe5628a8f07d22a526ddc3e50fc21bcc8bc8db90f7e2c2414d97790db12c965928bef1c7a2f02592d39907d60fa45924db987ca104a57ed4e50f7d2be6359930c92272be46dc83b529b622ec4438c0f12262bf25d9c71d25e90f161e28bb29b732f4c1e287e10df635dc54d4afda5a2302a57cd3d915f52bd657a8afd12ee2be26dbd25524a536d62c184569b5700b401783329b4f01ec2ed4d9f892651aa6cdc32504b1365e11b870c9b130a2c90444ab895212aa6c1c7830b1610c40084d7b8d664f3a6bcd73f04b1068619881a107551a7e3a0869e9ad70f146b587e327762e3c19193f7037249ca6b5c3c522f2) (q (ReplayFast.packedGroup 6 0xf740ef83530835093e127835c86a70f7409c82d506b9094e1de822104a603ac09c83d306a60322702ce891f2a3b321c5c05d01c243e486b8ff721621ed41b3838a9abb435c7fb8bf999ba42c2129c3bd0c12094c5fc83d31d7d2fe61e98139208e45341ae83251e3e5a9a129c3bd07a62fe48308253107f3a2c9b0425382720f4c0ee82250442088c9e086092b92094c5d78fa302720b043048e7920b60cd42b088c1207e38d442090151fbd094e1e98609058204e419a856104f64eb4802835d0f02416c12985911c0a416c019903f108220a47ef883f095a4f2c84b90d702d2357284bd6630a5e212c7fc4fdf9e723cf47ef8f08a0c308941e98139208e0c5282dc0d501c23ce2702cf9d1f3e381477c505789160a3c4254fa385824032702c4b3107f00cc022965f104e20fc81f8f611f3a3e8c7cb81631c09411e14b835ca07f517409681691fe140be41d8841249220a4b1385292cbd40168028e88a0573ce43ac8f3ca02b20a401a80d5202a3fdc0af8d5ca02b1d64b3190fca01b3b643ac8ed2a00b39dc76c8ed31d36036c7ef4bf9877a18240e380f104462fe409c835d229a0c9412c9611259e02da5fcc13900de45345fc878106ba164412996da9e3f4b3c12c4e7d9cfa03740728ed29cfb3abc07090509aa3354478c80d51d5d0ef609c83bd20092fce5f98e7d01c2036c73a4e7d9d6e035478f4bf381ba039406b8e7c8c3b17a430e43bd97e60ef26eec83f10da51746ee4bf380f201bc09c83d3275a2fe45f943bd82720ef4802c3d303bd357687c8d5d21d93f7e245884a9c9b011401a8e971fbe3f6c7e9966302d23932800d6630916011c0b1828f24b93fbe7cf8f9d1d123dd477c8fa1096658a27f4cf7d0eb23e0a7e7ce971fb61dcc7ee4f6382da05847b14fb3809a03a403e4fad9eda3e7c7ce8ef90c863e821dec60902720f4c0ec808b07793e96a0d94171e713b6e828875920ad39e67d187591f390ef609c835d229a1e04192859104b24b3c22583bd17e5354606e80d71ced335e7d08e891df225747cd4663a0ae3e8c79e89c12055182609c8cd70b1a39e41ee8edb03be07746a885d7273e4e2c1ae914d29aa0a643c085910db20884112961105722ebc03e81ab2962290ca6c86090e96198a6a8c1391aa24d8276dc3dd027202d40588edb0bae4e2c1ae914d05321e04011c07d0046164276dc13926c2164c3c085512bf20d6a73cc13907a60d5c1ae8781064a1644344850c99af0f4c09c914d06ba1e047d9497b96a20c0c58c42c19f5a0b02401c8030a850b061e982c0912b1bdc38484de877b01ac63f42c1a29a0c841de8aef1f9e4acca6a8fa50bae055c3d6813906ba0a649cf82fd066a158420d8fbd07a2013436c86890b2218bc0e481b32d4e25ec3af8bad05823e547c98eff05de22524bdc2fd00be25ec7ca8e78858343fc76d82c119ad22567d78e8f0582225266bcfa71db63cfc66b8ffc9f9f0ef409c835d05323e9417e939f229a0c8436e83d19f7a290c1e84fbd883605f47dbc22500f93ecea2c85909f4b1f047d28fad8f024eb27d2c3bd02724dcca2c9288994f1f443a48097194d3e560b49460912b3e9c7b88e8f0516020c44a4dd79f9620ac7514b2f9bae2cba7c8c0d91e3d20764258fd91f96059c40e4bf9864e1e040568bf89f1b1b74521807c9f130d9c7294f69899a57e27aacfbf2c3240427a9cea31fca34ec7e54f5183f6600a799c2bf01513ca60228f0a9ba30afc6e84f1781b2037c73a4f0fa62611c4778c42b0b213b860228ee11066492440d893b00723a32770d4192c4e3a0266bc08119ad3b1e33a86f50efe5b3c1ac4ec383ea46aa6aec04b1ab93afe07c939f229a1e04190822108261efc9b093430a82493c2034e7981b2037c73c4e8b8f024532743c48710951b1e089815680130cd40b48561025a210c459838f0d8e1ee435e884111a620f401a83d31d0e481c8a080090882106c72f88c11fde160c7f443bd8eb60ef2743c12d1096210c36396b0877b0f4c1de4e7381ea150a66fc16719bd0ef61de8e6f85fa106a72bc75f1de10ef61de88c182720f4c9e0921706b90ef672b8139066a0f4c9e0914d062e0ef47d690b911825a243df8bbd2e7a08643ff8c9116a24dfc5df48c186d24ffa1dec3d31cae0bf471a83350ac2058c737945d1ca6210c1b388b3118243041c79689077939be1e981392782395c7ca83672d121efc734c2190ffe2efa5deca1f1779395e09c8e571cbe3da2731c75f1f7d397e0ba813907a64f0411094d502a5395e17e8e3502720cd42b083d32782088411194d502a65a24800900502d204b442188b311820e3c1dec7ff077a0c0c5a84e5382d252ac0964e4d9c0a209a725c1770bbd391e25685612c81391624194a89c871bd438284dc9c8307a40ba85b32b96571c5014e3f86a21e0a71ec2d5267938e602480451e2d38d67198e35051a09fc85c4e359c6642bc14190dc9c670a04147828b2169389e141828f207d388e824828120c5387e8308281208d386e75682811d61384e38686072e553836a3f89a89c0f05b48e74e05851e5e026fdc4cf26b537d62cf95db0a461192121c41f048537ce9b88030969f2d3c62848a18d7a4c3233cc8a10cf10036177800c88bf13d422f4def9d1605b473f873d1d0d37ae7568e831d2e3ac4755815f06ce0a0419f90bc9bd3) (ReplayFast.packedGroup 6 0x3a0ea0a8d79042a2174430883d146e3a0c023945d2caa3ed2741cd79042a217441e8cdf1ec939c6241884a9cbf143c6bc821510ba20f442d924910c2397c7268f9c9cbf56fca2e800b017a3c22726cf991f2e3e3c14096549c735454a9091b29c67412c7e8903d160e3dd2287c0470a1d386e821905d203a08a481c4e05a0323c64829864320a9230601c80e5118114ce02385329b9f038c7d24bf997f23e9266fc08f19be3f2419f8fc49af3059c7b14cc382c2490c1094ca79fb251347be4c9b850a0a2c81a4bf981ce3e4259ac08123522bac42e83032aa52ad67be858520f52a76023800501463a6a528c23104ba278e33a878291a70a1c14790929183120c90448b390863e5419e908690870a1c19f8f9490830e1c0d54609820212d459a4533809601247f5450f8092011478344a580a20a4c03e4451a7e63aaa225c44b1efe1d9477b8f5f1d063ddc8008f828897036c0728ef68717149c5f9838b28ba2104414844b20ae417c75896631e35112e8418f252cc63af21c5c52717e63934782412d81de150a011c12d0442008c00486310f820bea167cff309623fda160d62728323a9a096c12d306d088e4fd8b50825b002401186250c6204e409681cb01ee411c8a68781044608842068e5f175e1f042e097f7177904b69cf8009004618bc312863102720f4c823914d29aa0d743c093731c4e075420a87c1025a4e2c5de83fd035600a4228412d827200241e9914d0f024dcc1ae87c100460c9431890471c4e07546bc844b062a01ac63f819105f5003e9278bbc8013008c31780090a8601ac03c83d3001e3ef2004c00f00460b042998009059e3b4c09c804d07a6160c312939f29aa0d742878223044a18242b081391f3a0cd486b8169025a210c4598e5f118238cc1c584a480130b3c299804d001e0f4c011862502724e7ca6a835d0a1e088c11280090c130a6403e40098272008c31283d3001e14cc167939f29aa143c72f82210c5e18c416088c11c6a403473c87bf01c227ec004852f153900260078023058215844258ffb00123fc2287c1d508220b7e04881f903550b3e29980230b0615e43179425011201341e98139239a45341ae8c7f05be0b3ca34877b009a143a299c00f00460b042998f3902723e742c183350ac2435c0b4812d107a21743048ed320b6234c11182251cbe12947fb82b917f1234e7ce8cdf20a118260e496ed20a114ce007813907a64f0401185830c620b0419a8561229a0d7419285330c12088c1128e5f13c60a6415c8a4100fa289c52696eb1f1a1b643d68677156a234c7448f971f323d847c78f9b0962058c52848d3a07e21044698e871f2a0a04796902f1d912ad602f905b1c09278e3048023044218c43df82fa8c13003cc1b453387a645ca007c0230c5e524c00742fb93f62b0a007c13907a6008c2c185790c6247348a6877b001e013417d8221081a293c3df8bbd088b1fd43f986f313c50bee07683d306ba47348238415156a326c18a80ab03a9003e007822105f626b452742fb801e088c09c83d3208e08945d7840d004606cc0e48221229a0d742c185790c620c5416587bf177a1fcc380842f013626b463f400f87a6453419283170ef6008c3128631273e2f8c09c835d29aa473482393c10b0618bc19a856123ee105471381d517e63b0c3048533194e3d8c0078e8f1f4e3d9c7c991a905020d9c902400fa7823b0c7b1835d208e158417d83fd03fa084c42d885d249248f44678dcf001e19dc12c82b50626569474886df0ba24ad46618db6801f120c2228e93096214a400780bd1ce1373e7468efb1f722db604095f685f70d7482393c10356101c014801d16da4f04203818106ba4ad45ed803b0d0e1b3cb95874d165e373c5478abd05f62a92653c561066a4f048fb84151d863afc2994b6d8dbe1b743438ca68a672fcc3b28e390a663d7c7be8f771ef23dcc0b1836709060a04ae945339c4604b44208b6d0a66410c7ec905d05023e225b6cfd520b23374820453391a620a424196550a66386a304c4151d8606045f991f706ba411c19a87bf16da3afc3048f1f056a0b5c5de87bf030210541f2973d07fa06acb95807f0e9a0284786923d1f4e21744074f1f9ec647dc18a96cf29221bcc2ca86ab1e3e2ef420a83e507fa493c7864f1f9f4e3efc7b38f930f6a1cf2786cb2f1b9e472c45d894104322a3c8f88abc9d7f2fcc66f42fb84ca0bea5b6cbf30eca3fa4711812d107a2db2713c2d51a01326e0268c7f01da1dec18a80cd05ae0b2c287cc9b0a1e10ba0a2cf3f1e9605147864b6da0da38e45b688169c4705a40b3815f1fa52db67138e22940f281c5b64e9389061102252cf9d21f2439c86b84a51fed35766ae8f9c9a6734f43ac8d32938701344e14533896214ccb1f4e8b9cf227048154e879d9a434c24184b1088920fe028807c8c133a3c3ac8e92894b0a3c74343bda32a5e921a9cf71146e3dba127cfc3202e337480d402384a60f7441f813904a60f7412786091746008c1a98223044a59342a196110a8202d424d81dd1d7e08841ee8139273e45341ae81ab0ef6483428384a486a7008c09c825307ba077c05a80b10a85008e09c825307ba093c3048945077a088c11283532eae3a2c0114353844a0884111813907ba093c2068353273e53540ee87bf0bbe58445ec81ab27ba14621dec2530272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20767d382991a1d14467418352878b14243df87d1078a1e0c3af8d58878b142473e85150e9a1f443bf83c5070e4c1c28880c918d21a1c3af881c8c470a6498f4533a84a142473e8d790f7e188c109885d10c248f441e85330f0600446ac8d6d1462334a299c5150a121dfc1e28387260e14440648c6900f21a1c13a8f8d0a663934a2e8cde8c47414471995151ce113f6391844b2f7a60249b497f708161efc9f6968900121d341eb85d70ac21f443118a7b0af2160c0e9878314fe0f147468d7909ca1eb457a854309fa140403c80d30e1a3a3c983931f0e6209d433b886516062c1c77a87d91d012c1e109885d107a51740938f0300165dba581c21310b649246cc94191ebe3bf477d847b241121966bc9031160e2c0c127c865049d2c1e77b8f7b1ef211ec7704b039bba20cca0c8f1b10863c5257acd7917e603f415c875f1d923f647be905d160e410a53fcbe309ca29fc2a1850100f24c1c98f82751aa235e4719821310b649241608e771e4e340c77c89b31e6929fe6a880fd0572397c7194a7b8816075c7398a7b1e3e1d7c7dd907b205a373c6cc4a7b9e3e3e947fc90532c323e7a53cced51e76277ca1b40ed81da0d1246ccb431d6d188e5d88fc888970f5c39187d10cba112c6ea86251aee2e8c0eb86f90e0203cc046444b8e46112ca19865d0c4a075c0758f8e88970f5c391865d0c462bfc2a7853b0ac20ecc31b87d11baa00243128d771746075c2c886f90e161c044b9809d011a112c3f98079262e0f941d090050d6229e446c8a7594de0c0c53a4a79965e12dcbea82a712e222ec443894114ee0c0c1634a7796062bd253aca7514f229dc53d8a7f0f9a0a9424895009bab1c8c32e86251aee1c046bec40b0fe5356602a8d590c1637546ce8d7d1a1a3822391c3fd0e4535766548d5c903b41ac7be8eab1039236646c8f391f3a27048124723a06a40e40f78722a07340d43f986fd0bae1f44110836f040e0d1493d94c0a06b002410f87f30de6489c3e887bf083231a407981d70af2160c1698690802f01f400b86d900420ccc68f50078da601f2391c5d706de0d1420c4577965e1c8c2bb900721c940be1b78207013637c6a5f832d02ad07c6a9e81f10eb637c276dd1851db540ae0178474a0432b942bc85831c861e0a766cecd286e3cd280dc54f30192d0e5a18a83857e40e228dc4e32932126c54184230a352f76393868d27362f74b945017a01e442c8668f592003058c0064aa983ea57a2551cf9f20023fe2550c08b016d281e8128f9d140e3ce2549caa915422a8cbbd8a92a02b59ec26c5011833e5ed2432c8652035136637a870509b1366e37a870509c12b666cd83568e731ce456c4ae597462b926f9d513034237ca6cdcd9b06b9401e17990b2a00b1a2c346931f28dd04763bf877d02390c36085830ca003436466e90b28d4f0b3416d86a69ff701b42ed4fed953614a4552400d86ce0032747c0471d1d3fae36e807b0bb93fa623e848b21e53f960bb86c69c375e94b9e8471005e09c26f5ce1b01be37aa7dac1771f693f8e3598aba9fbf0a6c4e14fcf8b4a1cf2391c7230aed3f26aaa8baa9f87126cb7a4be5a1ee3e7479c8ed321da2f947fb425b804e096a174c6f50e0e0ba27dfc2cd05b61c327dcc6f50e0e0b9a7dac7d12c3d388e37c936a982f2f0c7da46b78d7a1adc60b4d799af2388a572d46f09c52b7e39784de95bb0a94abf4ad995ba2b9456f84f715b13ed6c2e80309f5f44ac887836320213e9e52896131a3d3e8e37c9776885710ac75f4f99a04a3ce40438fad21ea40948768ff721ae43dc0b4885694e715ec2984a6b94d60edc5394f939f3a437c86b833d1ca5190e86d90211e6a190c86c4f8b82ce4822794c031178610ba658ccb11e523ebc19f909e9f130cfc88542d983ae0b640ec4f859d7e05447c14f7796b23df270dd0191eea412c8198229207927967ba89e5209532c6794833d06763e2a654cf9d21ae0cfc8474aff8e261c5c57f4ca3995232c46514b59a0ba0cfc81c4b498c5e138426c80b30a812d0e70d8f7c966f2cdc5a18b5909ee2d22798c16d2c393ca684c8fa7068643fa792c04b0092011479842d3ab2a0a5c169931f0f053bfe0138f249d1b00d401c80331d19278eb22945b13c539f673e8f889d57417414390389d1f012c7944d3b81a6586c6a843539dfe3a1442e8861247a20f47558f5f06a63a3c69d8f8a9d073ddc741828b050a3f8a7bbcd790426217441e945d1d063d7e14582851f09388e7118f5f02c63dda738d04b20663f448268f75050e39c27c8c35f2a463d8a7c6cf9d1f1a435a7c7c65d257658ca36fc6df2d6e01ec964444b88620044b04931887170e2c2254f8da8ba5af47f24e7d81c639f27c4ce7d01ce037c75b4e85806a00dc0198e849f0700a4b964f73874a1e0a7b7c23506e60cca4e5d2ff13962c426d6c01105c2334c6f28dff1ba636b27b2c11b10813c167ec8fcf1e093d8e1b49101200e0d9c862436986d23ff41b08fec86d30d8c1b490b69e970d8cae74f1f95363c7c55b4f3fab361964a344f2da67a38f49a94f25805606aa78fc6191585154e2a9854f2fc13c367d8944d200d3c1e37d98329dff05840b68ffc9d93084c42e883d1d563bfc7b88ec3810e5dba08ec11d176d3afe33997629d7b28d42ef4eab811e51747e54e8781ca011c0b0965524ed) (ReplayFast.packedGroup 6 0x4d0c2ef81d702ee3cfc10344478e5e0b9a1b7d7ef1445087e32c808d0c5e0dbc10f8541088e161c27181c114f1111e046862f06de08840ec421f8166087c0ed436f8c5e175c32c8a930a820dbc2c381cd09c50dbe3178ba307fa18bc3e887f30de61c04a4198351b42071c79f946f088e0dbc6f88206952718bc059821f03ae161c21497fe94f71cbc15482e488531bcca3343539b9e2fe20a7cf0f08e215e475f413f82c60e3445588472b4204fc0848f70811b10a42ec808d029e10a43e88ffb1b4e45bc53d8a93062a29e434d85db082a05ec3f78352956b0a04860435383aa0b341a94a9394f6023420d4a7b885224a2378c3fb11f11a6eaeb9369005604541fd86f086a707640ea863501560b6c300835289fb18d427e4429811a47e4214869b05f5228e45182188d37088453c4429885218942c185790b0a002404687d10bae1a6c0ea948f27da3cfc53c865d30121d347e48783070e106c07984a511423cb43df806f00a652c234dc5d7085218942bc8009011a1f440e493ed04420894c04936d07ca10343df86b107a21b5414c82e114d90f461e880168853023434d81d902f610a42ef4a7987fa105234dd34308532ad453c907512e658cc37c864d0d360f942eb8009011a29ec0ed81d90b0e04c49f683fb1ede0cccb09842900421a444509477157a3f8c5364a7b94f241d44b98ab52c6646542a7869b0fde0f942eb8009011a1f4420693ed07f608943df86b1260e005c36a829928ee29b253ccab50bae002404687d10cba29e40ed81d91ce615f409893ed3012566c7e4878306660084450841a94f32bac55a865d09ca1a6c2eb8009011a1f4420693ed3012390411287bf0a860ae453c959b019207741c3857d0f062a4c53d4a7994f22bd67ac90f501b2405a53cca79038229f47a2875f1f3e436419e8aa294f307742c3875f14f12bae55a808d23f23c7a565ca0d148e18645124ab587fa1fcc37e808d0bae1f4411081db03b23cfc8d382070bf2055a549c75f1bed2a0e3ac8bbf202644cc1b19114914303cc1a2462ba01a1d6c72b408d8c56023461046f18de20de2331c06d0bbd18ae315808d0cc51cb64fd8c130a5230e2331c3d71d7918ae315808d0bb218c4046862b14fe072c0e9866305f639f42ec8561040a489ca4b8dcd04a73b6c6cc82528cc7023417d862b0396198c10184188cc718ac0e583fd040d18ae046862b081e0b6616c8ebc8c57023431585d88bff17fc83d462b8c56023453f85610fbe1bcc6be87f326061b7c33183e50fbe1cb49818009079e086455d8a6f150e228454a4663840a198a53fd35b0bbd198e6e68edb0cc61d6c74546639db6373c6e686631b32398a315c62b011a0bea34dc7f32fee1c04b19462b84421a6a129ce790eb6398a046c08d03a2094c3158da710cb45bc53f462b811a074412981d10c5658cc38084090fe518ae68e862b08125fda315c1cd038604e42be817b0fa25ff41fe87f3244e18ac38187010dfa11dc5918289085e40ba315c1c302f60dbc076807484a718ac046817b0c6e1f4443285430bb614ec03c857d2f7a1d3428097f715061f7c98186f50e5a469c3c18253079e3dbca5887be950714ecbde817b0bb60ecc09c8a9b156e2b0c5588a870f224a8253dce5b0f052196432808d14eb05ec2ed4865811a18ac3e885870afa2194b1990750df21c044b991a70fe60d3c1d083e50fa20f5c1fd8fa70f7e1a444e0c6b114d92196432808d0afa18acb7d811f0fa25fdc09c81310386073473e89df0ae227024efcab51cb6403c81687832b9e442c1d0835f06ce0ccc11a90cc938318ac78f4865811a161c31581cd15361d4e3af89de89fb145c24bc49709f90f861f08cfa8d370ff420c462b811a0ff40e184188bff1d7c82945119bee1d7c72d43c59e723e7481290e70ad6270213ad4171f3e3fe482990272c86573c86c835f06ce0cfc85992172121023643282752f7a5fdc20483c504ea5ef429992d9078a369c8b785431606219413a97bd2fee1d343e8980908164fb41e983d703ae0234398942514364c5c52a44978ebe144213ac3c522de369c53f827486a704743864275878a219453a81cb0cba17fc309853b22de074c3158b07019e4fb41e983d7168619742f18da7160639f41d986370fa22a0c5d88aeb0d621e0c20c8d79263e0f943f783fb04263a145478dab0ea6216c42e8a9308e2211c429923d1d1e4c1c1a98f5304ea2eb4904849714f63c4a24bc18b021205040c4977b0f56116c24b869b15952bae6e68af5010e2bd473e84191af20fec5758e1b0eb60bbc13b90d097633b4c7ce914f20492a0e73e8b0320a23df480e8eb70f06040ca1a931f15052d0e9b483fb08312c1e4328fec960719c433786d903e129d61e2916f1b4e24a453a82d9062929d61e28865125245bc6d386370ae23fb40eb93ed07ae0f4c05b8aff0052009c012847104ae5c4420c87ef07f635d4984853b14ea357257acf390eb63d6a53fc3d70629219611083c50ca2219479f853303ad219611083c507fa219253dcb351d5128c61408e4490cb081c391c1770bb514ce2b886348a231d6487e44fda1ea1d6c8a2444ba1523e247dd43c58e46112cbde97f708120024391844b2f7a5fdc3a683d70ac21f449f6980908164da43df84fd0a121454a1281d70af2160c29983c5103a35e473e85110425)) (q (ReplayFast.packedGroup 6 0x11343c193070db106a604680af0f7e096c1e887ef07ee00241fd83e503525aa435887d1023210b45d1972b14da15c42b087ad0cee1c9c34384da85eb1cec150876112c2257c8ab888b07360bd45f38265174d136e78f8b2321b242443e48f9e885b15e43178b570f050f4691397f70fe61934301853b0a8210a42268c68835302bc04687d10f7e096c0d494932a5a15cc397874d0c9a53fcb9541a984b6175c3e8842d0fde0fdc1fd800907ae0b847dc841b053203e40d4860507a110b620c81b10825096e32c81fd03ca54b420c41a982365cac0d580090e52096a057c08d015e136c6d3916f125206a41f8c1bb2e9106a63df808d0fa2136c2ed9531125206a4057855f0fde06ec1f8841b0c0e3efa1f8c7ef0fa2046c045865d03560e941f88f3f0f064b14216851e89b7023405781a90bae06bc3df87d105be06ec0de83f707f6106c079829b114200242a98a43002d0b7e0d78a8a835302bc04681fd03ca2a2a057c7bf011a1f440d480af1252176ca98811b0ae2157c3f783f707f621943c184db0c0606fc31a82df2e56210420d872f0075136e3df87d1015e176ca98808d0352046c494855f07ee21943c183fb0fde369c1608a350836230c3038a732f2a136c983919894e702bc2ed8929058228d420d83d3011a1efc0d480af1252176ca98855f07ee0fec3e8811b10ca1e0c1608a350836230c32695ff1f4e3dbc50dcfed0d09230e1e9884090cb1814b84455f882a1064200c3d714690fc63e8811b074a10043c196ef0abd02be0d487bf0d6202343e880af07ee0fec1f8862b20422a4c08c86032402002425b46859646357225bc3e514d9046608c84b687e302bc1fd83f707e21fbc0d487bf011a1f4400488650c0a180c5d1859102361e0c53983330d0a08dc70948658ae20b7c43281bf0af2106c940867f1eca4e72432cba303be5cac1eb873085bf19bc367811b05be12ca27bcc0b261a2f4a1f8c0af0fde0f940d487bf0d6202343e881b31746046c1f8862b15ca137c9008a93074a0fec20584f70c9a3c3c98391992eba29b2298cff72162435c1b38f9289ef0e9425bc00910810fc62eb87bf07e2290c3698fb6896712cc32e43f1811a1f4405781b317461fbc0d48ad507e21974a7f84b39f065cac23a8a1a87e31f445d1811b0bae18144b98591074a0fec0048225066614c40108c72815f06a43df808d2bfe1f44bfb87f3015e181432686fd0f06046c1f7901100123fb47c88a8e87df489cc2988f883531efc04681fd03ca105420c829b037e21942b0808d03fa489c3df95ff03ca106414d88f904ee0bf420a83b30fe62c0c2b886590e6a07ec5f98d790d6206043f484b31ec600241eb8f0d15fe1d844b09157194e084c42d88c307de0fc415381a9073912ce2eb808d03fa489c3df95ff03ca106414d88f905fa10541d987f3160615c432886590d62060431b8b0717c612dc25984f717b512ce59784b7054e0024bea831b073a22ec91088871282263c53b970b058a08e45d483e70c7e2a642598c0c97532efc9be84b317512c1e0c9808c85b70b6c8394b03a90606fc20a4a8b8376105227bcb2f14660a9c5068a1512aa2872160c3d703bd07766038bfd181a13dc60240afafee1fcc3019482815b3fac36e82992cc1024e4f2875f1eed023604687d103ba17647fd8da722de024cafe85410bb624a4bde874d093605ec16094ff1516106c05780ad023a340ca454a8b8cfe0c54166948a815f02bc08e82d0858307748b780930a825ff4bde97f70bb605ec0ae8509011a139449484ad03aa359c2048b0716460b0434dceaf286e3c62160c21310b62174924923d05823c443fb8e76812707742ec916f1b4e024c04680b5062a337c34d841b07a610641fd83e527da15c454787bf0d622a2c542ca7d15862af454a803f150d29564f28cd28d37369c7fd96488c57127c9b342d18e5e0b44386409383ba337c8b78da7011a343c32e97f70936024c20683150e5e359c68e84dc8127023466f81dd1a1e197424d874d30121764bfb93ed1b4e1a6c8b784ad0fa22c0c5428bb1083607441e983d71af218ac52a80930a3d295635883e50fa22954545c6cf14d9024e0648093004e4c248cc462b9cfa3b6c6e6969d0c552a160ee892894d32a2c53483b91509343e3148d0e9a77041410e4d0fa2c2138cbca855b269d337e0ee808d19be0ff48b78da7016a0884b894d03856600bc01582372841337e0ee916f1b4e023449483fd0fe652cc68e8d672e25334e7e8904b207a33747ba46e18f1e1b825fcd0252162414486b8d0d1fed2ec6271821f9a3a075a0eec1dd011a087c4e0d2cb05f5077604681dd016600248a5821f0cba126c3a687d10bae5fdc9f698091e7e270428f8bf90012175c05a8bb10f7e5aa420d4bb1aa8a452c9f697f707ca02d4056862f0fa207045d84bf9aa8a0f9405a80ad0c5e07345d8cba30f7e522c35882b3004230fc53649c1975e4cec52a41dd811a18bc8a5821f0cba1d344e08c2103ae35f40ee49c180120234317914b043e197424d97f707ca2ec42c384e11f861c9c9f689c10f7d2fc65f6899319112c4e4548b12976318bc5d6c1d7081607725a1c77f0efa2fc2591d46d14f92c1e69d8aeb81c63c5a549c72f15be160c26e4a799f761d7c7cf421f87fa0234317821f2a9229e42c384e3039a070420a4a798c5e) (q (ReplayFast.packedGroup 6 0x69c00b92cb05f6005c04683d107fa496412941a7811a0e1c0d38405b07a4da20d3c08d233a0e1c00b81a707e33af49ec82fa874f10343fa41a7802e176400b808d2662525c1e88561002e0e9c53f81a701a10e9e1e88561011a4cc423b8387002e075c9798a7f03563b6c7f68f550eb60e9a1e8c01726850e9e87c8be5090243b21c3c08d233a0234202801707fa08841c3808d080a005c105820d02ee055c012949101990e1e7f28253a9225f1a068cdcd1cfa094a00bc08d070e0e9c00b933106ba1efc14c86d904aa034420d83bd946a176a1d3c3d3070d0e962748be08737086c42f8861115e28dc1c790d48717269c4dc89a3136200fc4d24387811a4cc43fa83fd07f60fdc2b883e5150a2a3a1b7d4630f7d0b3626481de83572bac6a841a7837e106a0ced07120f218247ee400d9d6239d474b800d1d59043627a8f5881a3005c49440af8ebe3dd2056c75f207a412c7578a312099026607e8c6901a2009cb814017811a4cc48ce87f1002e1c04379862f1692288c2268c690f7d005e004808d0fea005c3f886fd0fa2025c04c83f707f602b40ef85790c4a04643c140ad811a1fd41fb80990fe2005c5548097233a4bcc37e87d1023614ec2eb8701037e0f5c20492dd01fa1efc0d5961105720a6450d4099811a1fc437980170fea2aa404b86fd0fa2046c8ce853b0bae158438087032662171c0d881b325ba0fdc112840d0f7e06acb0882b905ce09ec14c8fed19621ce4298401780121f4404687f10dfa02642bc87830e0218448ce853b0bae1fd404b8fb5002e07541d08d67301210241c387bf01a2207407e82b91435005e04c808d0fe2025c38085790c22175c38186f326621fd41f287d1039660241fb8225081a1efc00b82e70d621b545364099811a2eb43fa4097afe602360468099036a02640bd85db0fa2023404c80970372161c2be8d9b08521e0c3f983a503fa02b43269809023102b604b80990b0e02340dc81b709c606b4a96841a812f0264610808d013206d404c8a75011a026408687d10afa025c56d8783015a1d3432687f3074a3d42056c08d012e07ec9794097813215f43e8808d071602b43df82cd033a07f43f78731012e19340578c790a863f2204bc0ad0fa2023404c838b033a1cc416687ef03fa15f40dc865d06de181c3388a432306025c38681a72d590e2e0dc81b70fc50dbe04c8587011a0b340fe865d0c0e15f423b842f0f7e067436c806f0fde02b40dc87d10e6254fc6248d970f05069e0d38f72833b1efc04c8587015a1f442be8d1f03521be404682cd074a0c5c0dc930315fe19bc36a86cf0fde07f41f286b1021a06041b782fd29260c54259806b0c9a067423b8f2906561cd47f6876112c625848ea9157151e29f495391cb17cd0dbe04c808d035a0b7e0db841a859b1efc05680990afa161c04687d1244e1fcc37986fd0f0606dc0d49281082506a636a869106a24c7a057c783074a5caa056c09902f602343df80ad0fde02bc0d486f50e0e31e433f860b22d60b920d4c08d01321efc05680af0afa05ec3e88783033206dc170928114862f6a0ccc3510532516a057c08d013215f42c3810d0fa2347c9aa9353074a0fecb0940ad8f7e15f4aff87d1244e0fbc3f986f30e061bf43a68783015a35a4940955e815b161c086935526a64044b09409983523cfc04681a9037a02bc2ec808d015e066416f81a91746026405a8009015a1d243e894950dbe18ac393915b176a1c3204ccba3011a02bc0cc82df0352022c3e8836f267a470416696d7244e1d24625860701323cb41d2946e86df02bc04681a901160dbca4880b686df02bc0cc808d0352022c0dd8ba30fa2198c36f872902365c9460b42df83fa489ca4b4199811a06a40de819885b731fc1ad4199833202bca4a94910352023405a81af07e1096e0dd841a833302bc2ec8ba329220dbc04681a903762a840d782df0fde096c30381990836022c16682da84b706a404680af292206bc0dd8aa10fa2096c1de97a52e7a1a9c20d425b86de197404681a9015e52442ec81bb23f21f44045866315420b7c12d97310fde29fc0c089fb256e0fdc1fd8be31f062fb41118e6908ea2534153873b252a147a12dcba30236096a16fc1a905be02321b7c08d03fa079454581a884b7528c1268c16835302340d481fb012202bca4880c883bb18bc2ec41a9815e17640d489c1035212b4057808d2bfe19640fe81e52a92489c5f985d92922525c2b0836f25964b3cbd8862f1af227ec0ee8e6919463ebc1098a8310ba248430f41dd8716096a0d4c0af0bb25a2405782fb015e1764b44865103522f8c057808d03fa196431b85c713f62fb43969227166e0a9c0ee8c3919222554635425ba0ce329c7ec836320b906a6057934319fd053e0089209118211ec72740af811a053c057948d2ffa19343a687f31ce6134caa284d10fa2096c3df8691035219c45d18da70db1096ea46874d0fe65ff473987d10f7e02d40d486750cde14320d4ce7309a6522c1d3972a829f023405787d1029e45bc2ed85412ffa1d34326825b29fe06a404680af029e45bc2a0864d2ffa1d34a7f98090bb6096c2a189291b4e077c1e987d10f7e5cac08d9199108221948c1425baa621efa0d4cdfb2e55053e057808d0fa21efc12d83d10fde0fdc1fd80090352181432686030b2214eca3e814f1746) (ReplayFast.packedGroup 6 0x217c145850d124a22bc3fd8641071e31545a88bed0f2e1da2237cc130ff6305222fc1ab1daa3cec3ec9052844f149c2b884db0a7201f42b883b307a60b0411383a78a1a0bd63fd897a844f09ec2568d79035613943d685950d3618141d382130c22532c42e8717054248f454e822708de11e417a86b90c7e28049044227895a126c6bc84e50a4a171422f84290daa109a0cec19d03c207d420c419d836206742ea81b70b2a10640fe81bb044d0d063af8df8844f15c407e84db00fa089c25684fd0a2e0ae436a8af508ae1d4a113cd79044e1d7c1608341230a3c147be829916b22c121a0c75f06a6084c342885d060648f4a6580a91ddd089e1a986051fde0d04109885b10ba211c91e896b1fee3a6cb318f08833b0f5c1e9854101f2106457b81b703ea0e8c0fe83e524f61efc358853b25c212b4069947d291a149c0c08595076606440ce8227060a53940d382f70c861a14c1d825e85ef35e452a86050ec2084ca65861112c2257c42e82a11106222c91e970b2cbe0bda182c6cf2e9e11ca113c6a511dd067657b8d790d624b8425680d300d617542ca85c50aae2ffc113830508a631a40d384291d1a1abc130819d0aee1d84a6586110c1a257a182caf71af21ac497084ad0f5a19dc36782770d4e0dbc33183050c86180a182c2130d0a21741828303247a21aca6580a9048a3b12331c0170cc6532c30886e305e91a9e57b8d79095a1eb461f8e8d091e198c0cec6a70c860672353ce8f0426217491e8685060a0c0c90494cb01523bb423d8eea8d0b14343fd8b508cc7005c23c94cb0cd21c5c17a8d231655190e28687fb2559187ea6583030c23158c59d460d9116256a305cfb11c6e38ec77291011366428a304cbeb042605b47d546079d2e0afc7e646059daa3fe479d8f9f2cbe48dc4b541ed9e9a07b427a91268c073aec7918f811fba0296052896a8b0b3c6482a904f09ea1a6a052c849109a48f441a80a506062b8a2bbced521f63cec4ae90ee8a6314c429692088ac72d1c30b8b508a375cbca4186f70a35157e7a08b351db9156e1458f3088bf06ac766855b0d363a3c66b803508be3cdc5c38f3c88bf50dc76b8e9b1db23b44240845e8ab738d4a8a88d285b33dd416c904f2bbe41322a9d349016a145a298cfe924e9147e1bf82b90f7d143658d830316a5136e5138a4c89672b0c217c7fb158910b624586ca880b035c0718f3a87e33a44b2f8f0087a3014c0188bc3084616421d3c1ab1e623b321a0c34120a90e1e64d9033050e412a1a0d0511d5e414c3b98f18833b420475d819d1f01025e35b809685bf4f2c368899e849f093c7b542dbaa2a4c7c1bc42d99eea040c80c4275a1e2436c81490fb1f4243ac0b495e084bf06ac7ae90fb1de6444c840816d1669096e06b80dd1cf5094e1dd83b517a908deb098333046e0b8a0c7c297031d094614b9515263e49f20f6cf4d286e3b9a0eec251294506a601a92a4834f1c4438b8b10831f2b6412f408d8aee2bd2004c08d233a002204bcb951835002600480971841026eb8686d6812f0234004809b031e025a086c10d2279063e99887f10de629d42c3818f0f7d025e00480970b0a29d208cc3b913ed025e04d8097011a1fc437e87010fea00243e883a708120fec1fb8a750afa4b743c1811903b5026e004809b039a070420d409b8012026c0e881c50835026e004809b05be002453a808d0fe21c04306809b0de61f7c00480972df61bf43fa811f0fa2161c2be8429234e14ec73e813903b614ec78f8fed13bd026e00481ad125202343f887010fea07b4381809b0de61f4400486fd03860b9c04b83e5266211dc2c3857d0f0610bc3df86b103521b640378c7f07ee29b2076c04d01d9005e7fc905321de43ec86c90b302c23f3a004c00902ee02343e887f50fe2533437e94be8013094c004801703b9063e079829b25020c5416a8690802f005c004818f01e602d418a806f1b4e175c1a24009811a467400481a707e2063a004c08d0fe21c04379801704a60e2c0d3818f01e606f47f681d30fc200246d38ffb0c6a0c54308855b01560b5416d8cb1150d002604687f10de6074c3f087f507ca03cc99885d70c4a00241a293ed30120e1a129c1a704b6005c2ec8253037647e417d425384a6063c16c825b831e02348ce952d011a1fc412d87012662005c0c780f304ea369c05a831484eb48043f3425b811a005c0c78253034e46743fa8fed081207640458e3d19620d74543418f811a46740c781a704b627042ec425b831e524429e8017034e50cc0469331031e094c1a985d9292e3fb42b08edb11463d520c7c017011a4674a468253002e096c129808d233a005ca3487f10e024cc423b87f5034e1fa41fb83fb031e074c20d418f8ae2076430683d707a62f8c1a98a7d16462a1c7d68f991c0a09d43218759157a2a3c2b18341031d0e2e268853a870f0e2c5024253811a0e9c9a181a7002e0234acd80f102fa4cc43f487ad0fea46743f8840b291a1c0412981af039202d44948561001248043df86d929ca0ae413d86850ebe3eb4459864284a702343f88701002e1fd420583fb07ee0f942b881a702fa06bc0e4860d125200243df86b104a6579436a82992d6a29b2129ca0513721c4c56589e713ea35144e941a7802e069cbfe9468834f088404683fd041d005e0468017070e101200bc0170bb2)))) (q (q (ReplayFast.packedGroup 6 0x14ec07786550411128e8ae8532892f3adc212c96b246e58f2205c85b10ba211c91e83e10fee3f2c4b58f7087c33aa47518341821255aa088d26f0a39005e1818af2801f005c338866f0022225c218800f03e21364aa186d70ba21444046d53f0a2d003e00b88970222003c0088431291a366c29d401787b6023400b82fa838f2dfc10c41b18aaa4582046c0170ae20d0404685b3019f1fd4259408d86821efc20c8571022217542e8801707a60f0c0e381b1044a0ae428f83e1081615c428b84b3249e033c046440baf7e191cb40851908de046c63984250ea63d8a1f0d48309c622543f9851900fa1b542138ebf08a50d061eb83d3081615c408885d1002e16541a0826f2f9a12ca1a0c3410bfe0f84a678cfb0c12216c4238a7912d62c8c7fc44738fa205dca5f837502a5006e070801a88d30394524403b881200ea17cc47d05f100fe1f3803e85ef059c17b445f8c5e331222ac0df1e65030606d80c0885305bc6894405808a24ea1c4c287071109f613e9440878b27ec9bb439b893a5fc20b2c4a308d1000e0b2800286a700ac65d42f981c2163a17bc0dd0fb10bd63858ca085a330ec2948c148223174408882d10c8e493c17a96a7038e143217ac1550efa1ddc337857107a60f0c1eb8a5105ea37043fd8c8916962e3217ac66f034e15c4a65841907ca1fec16ccbf117190b4629d948d0a190a7615f8ae8840b31f43fd8c7a82230444927820484eb217c40742718ff63152088c53b02225f9c102c0170ae212ca08dcc3d1781044629d84ad177251f4a4696210a4e15c42ea85d1002e165410287d102361fc499887f5085246dc1f283fb07ee09dc792967507ae04441388b230c0909c613b83b308f20f4c1eb81d71dfe572412b8270823717443e88111002e1f4420c83f707f6075c8cf811b118509c67428d7929961c5c308873b0c3e06ac17b8a550d721aec9044205802e0ecc2b885d1040909be5618ab70c2e2ab2102d7c515862a9455b8aad0e262dda0cecf2f1e9e3d347a4869908f1043e50f8c36802f005c2e8825f2d12005e08781cd002e06361ed825e802f043c0e38016820b2d443fd8b52802f59cc2ea83db021e06740c685950766320400b8105017203a47d9844b08320f9410281ff28d2139413785ff092e0ae414c827107ae0bd2137c09d0aa6532c0d3855f06060a841638b172d0d04160ce801707b60634640859503c60d4c1fa927b04de17fc24b83410c12216c924884714f20f4c1eb896b020a1d7c7fc8f3b204e16d4af890ee820b442c72c900f020a16bc40e90a884df067400b847303c649ec1fa83e507b6063464085d5021e02741d985170746154c1e980b300fa532c22587170abe0c0c15082c71102222cb43826f1db6362c82894e5158e27942738b7284df0634a65847315ee09ec2af81e307ca1c5c18182a1058e2204445895b04c25a1c17c888912d22214496844b0a2e405425683530f5a165410b89e110b622d413782090b5e16d414e845308aa09d41e286af09de146a14ec02f083a36ac12e829d0d621e0c3b08dfd2c7237b2137c21710c216c42d98d7917f214c451b839b29ca42347cd833f21a9005e1ed819d031a32042ea87ad021e02742ca83b32a8a39cc261948d095a134c272865504de01340448fb30a16141420c81ff1af2171408e877917fe0b443df84ff045e08cc36982d9002e0bd47ed90450e7a417a17ac0e30c12216c2bb892505ea191216cc51b05b109be087948d0caa139473984d3095a130caa280f50baa0f6c04e819d031a16541d981e30412013c09e81510b5e16d403e8c3f2d7e1494137827b231e1bf405a83d3080a0b6467c84fd08bd0b66a65855f06060b6482581691ee9101664083b30a3610142f346038ff62e345f68c8919222be458c45e78c12216c49283e50f7e1e0c57e86b1062e15dc32287fb16a22efc4548c908aef399c8898fc1020a42b228dcc81299611e4334855f042e0c0c563885b04ea179c492864089fb012c0228f5688bf3dfc82f8f2120a641bc83b816901b214da1f0c0e301ca43d2138d0d91f3e424419f8aa2821f043c2e8825f2d12043e22f81c3021e117c138819d031a0f8427e8517068239f42ff83d3237633ec6af8c871c1e37646868d7e86830d0472e43e188be225c3e783e084e3043c22f84e3112a161cb3d811187a633ea087c45f033a043cb5385430a7603bc32a820902221744b44825e84df1bfc384852482230f4c8dd410f88be146c137845f03860f4c20c91bb2e2e044408796210a0a08142e2410f88be16540ce818d0a3614341e997170222043c01581c3237649ec1eb96730356082432a947d04e21e0c2bb8d811ac238446d28d0d1bb515dea65855f0606352c6c792691add157e2b18b3f0ff62cf21a7c783069e33ea2abc6f70e12138228dd2cb0f9e0f84286d67b1b35117e110845e88e7195428e85b50411117e0ce81d688971b543df438f88960e3a1d1ca19148e185c512438f9f762c1480741f98c16419a0f1c2070b6608320cec19d03c607e420c426f8ba2097eb398bbc833b0674b449673033a089e2e88bbc833b59cc0ca83db177a06c40dd819d0caa13942ea87ad036e06042ca857124f610641f283a303ea097c113851a84bf145c1378d790356097c22f82c1071e11ba137cf211efe3f6c75c826f12d50e3e109855f10b6) (q (ReplayFast.packedGroup 6 0x89c09f807d094a1ab414d8297001d04fe2da87f5044e225427185af2a1204f4256813f09be12743fa935108a60dbc98b8d1f0d1a0c5c3588b25020a046c454847903da44c209fc89509c61fd42d795090e4e089c2d78f8508a5003e592811b03f206743ac800f226a58a4774412d801a524c09f92e1025904fe0069493025a0f643168571146a1782096c00d2a5a493c07d8bbd09b6026e2ea8344801f418c824836120d1003600781bf027e003404d81f1001e523c3bb81d1029a147c3178543025a01ac5a1414d81361efa09fc00d0dfa16cc04d81f10e0a32aca648177001e18bc3df85e08137003c0df800f001a556437a8671013615c42e8814d0c6a072c1e983d70786318420c815507ca04fa0a6c00f03a2003c00695592a861bd40e5841907ca05340c48705306a550c3bb948f2c462d0a0c4c7050efa1ddc37a85c503a2074cc1a837d16850536007800d2ab21bd4338809b0ae254c463c86fd2a8601f43bf85b303a21fc46b183d70786055409fc66f034e1fec16c8b18801b003c0e5800c81fb11f405f40af88fa2e0a056c6f70e121372006c00f001a02bc056851a81a308641758c00815f00344f980ad831a003600781d3001902660438468801b003c0df8099001a04fc007800d03a2053405785b5009e03442ea85d1094614ec07e82b900fa3c9436a829908ae02b43af88d8815b1d9480c904b1eea41440b480ac829b0264006813f01a20264006800f03a202bc2e8804f0b6a128c29d85d501fa0ae4792807d04f60a640a685710c6a476c6308fa3074d053674281ab0a32053410a885f103614b42978bfc829b146412740af801a16d400785b30b5e02640c481e3015e05440a684ad0c6609dc2c240af813206240f181ab001a16d400781d10b6616bc06882430992133ca7c84ad02a2053409e863304ee146466b850b042a216c45a80af0f063354bb68d6e815f1ac42ca877b062e0e840578be30d2208d41f2811b020a22a415b82cf883e11ec23142b79d9e434c6f389b3211509de1e9827723020f5c1d342778ef60e84057833314f659cc1d34243801e03442e885d5013200342d781d10b6a06240f181ab009e03f403e827b0da61b5414c86131a1612b40a8814d027a18cc12185190a1608544308a37049f32a450342438ebe0f4c12187830f8a339c6de8cbd1c1626cc69a424387ca1ac43bd831707423afc199845314f652ccbf5811b020a0c0c5894235a49e4cc464e41898132003409fc1ff083102be1a69612812708d46ba400d801e06fc04c80d10ba2003c309859503a2074c6bc800d098602bc0c4813f20a23f447578f7509622c148269427012504fe3d6875f04ee3f647be905d160a0a2c049982f027d06262ca8d79015e39f42e8821510b62174423883d0312093c7e38f611fe2090cb7494271fc1093e4b5814102123db2121c2cf1d35062673e8d79042a217441e923d10b6211c2ca80af0e2a17443d683b30ebe0f841218f671f963ff47a98dd72ed6156ca1382b5066a54541b48188848725ac9348f7083131d7c10a886312ae217441e923d10b6214c7b38fcb1ffa356c6eb8d572016040c6cc976b0106156c19b82b70ada06240c3877517be2002006c00f03a235e40e985d50f5a165425680af0992090c0d582090b5616c493d83d307ae0f0c127800d1b1e3f447ba881d13ca2c12006ce8f03563a346bc8307001a0e1c1ee8849109a48f441e92071bd2597c75a847b1d650f764b5814102123daa006c7ad2a2a20740068cfc860f350c7eb8e971fa63f5440e847b0516181c4c3424f842a217491e883d07ba093c183881d1fc23f1c7b096e91fe10f7642d884712d6050426981091d010c1e127881d07ba39fc74c8e952bb23a72127ccf72cbe3322121cd79015e58840778c310a0a139415c827b0532090c1278a55084a0c1c6f544259d1a35e42128dc712d62c14424966908a110967eb84ff1fa9090e21280dd01c637bc7538ecf1da23a6c0818242884b3a3410a885d247a11542128ff309fe3fd222ac85b108e25ac2698dee884b0f7474f84ff1d410f763fb84551f8902be73e80af042a217491e840b0ebe139c7e387f71d3502be73e80af1fb2407424b8f7c815f1d7c0578fd1203210947574099801e06fc04c800f0ba215c431a8c6109650c1645a846284ef1eb43af8fd920ba36ec82140a5a3360f748d9409981a2026435883d307ae0f0c25b8418801b35e40d5800d014a371a04cc00f0c66026423984b28133003c0e980d10daa175404c8c3103561c9c264869103a235e431981bf0d9e12b42ca84b30fa2493c1e983d707861bc41828b23103a16ac2c284e71d365db47e34099801e074c06886d50baa026407e89ad00f9026600781d303a2034431987270daa12b42ea804d00fa39f436786d50b2a12cc92786f107a60f5c13b8a8701322c8c3448a5509ce3f847b0833f1fe10c162d6834d060911ce2d984728a4b1ff469f40d181a214a429d924f001e14943df8631177914a6007862f0a4911ce23987f48a4b03443df851f801e4d442a18c53249e18cc5de451b8c620bea068c7bf001e074c0e881bf0396086417580d08a33059c0b68f968a1b2184933450b9da23e6c0b3976d037e408a27fc04b0a6d13f642e8c1089cf058410a885b09a6211c4b58e8889a7216c42e8847247a511c0a044c38a86) (ReplayFast.packedGroup 6 0x1dfc31a853b0c9a0f7a33cc01f1b1a037c6664663912e145a321c5bb02b118f600f8d9d01ce3632142c63d23460a146d7464185321b6231fcd871b2a33346e98da88c7b468c6f0463980d6150a316c21905d62e4a30fc219145a1ad4519461180de1b6a306c60d1b22058c6a0460d82c205b46a6432186425302305ca1f1ad518265578a888c0f0a2c1429094801b0034004460585f62afa0d1cdf3034600c22ffcbaf2bcd16163cf85848bcf1334b2044db89b628ea00bc0171659171600787c08b7b2b3c10c45ad89ea50622d3c28f156909ce35282728b2315342c8458f96662d1c31e8b528b0b1e6c5e44003808e000a086c10d09d213bc7ab456d81de15b22bbc2bf048911b623685c48adb14142a041498ce205222afc5d500f9156e367868a846f469c11b45538a9a4e3c2de45378912173a299c17529810f5639783d48a63090438e82c88a5f0a943e697528a3b1474986452d8cd21d0468845298f562682292cc230ffa309a28fc45d11e114761f286788a370a941538ad08a33216c407450b841e1b1c10644ff921a173a278c7cd06361e5ca0f44738d9e11cc99344e784aa2b0226fc72f1455133e2a5879d0c72117492b8c63123625043d98976896f1c9c25b44c393f62fa225bc44d2e0512ce06d8a5889471af49e744978ae20da2239d3132a4111a63c8878d170911661fa83c887d71eac18f896e821f0fac087897088ab1fec5f44451889a30fa222c63918691096882900906ce432220ec0d92001103e23a899f1de1102e01a9357164d0f863be917700210f7600884311c850f663bf877d1b0501de03b8540874f2c9c9f289d085670e9c5344021a1c63d1c17790be803b007401080b5056651ca1e3c713272d0b5671e82d5004e5b621d3ca6b076a0eec54b43a197864d7c018438f841a08241fc830c870f0ee4537437d92fa31f21b7c7e306650da610c8c370ffa2d3a1b1c01916990d3e1fa8414866f28d420843338f822e2a196d43d0f850c1e5628ac30ff62afa17ccb8d171e1fec5c442d985f20b641dd925e85f32e345b483b915c10b6658c83b517d9063e906818e856f0b540c742ad81ba2762154c72f1c4647ec27082ad0552320a11bc2370f0509de57883bb16d5097e3c7878d0f222df2127c1a70a2d090e3e68868846b11642d3422781ae3b0a102d52717dd04b63fc812d193d07e61fd922711f2323c1bf41ed867e0afc56b41e387ea082a0d5c011096a12bc67241a7802210c405a8d9a834b454cbc9834a833b1fe4562418d82f6161c2f041458022121c23d8e54825b17245df4111943228b421d8a0c8137321421d8c0e801f15c4088814501361744006864b025a2fa48968c51001e325a0c4c181186505161e1800d157e00342e881450caa195c2b88c99186a31dc62883b3192e273c1eb8978829b0134029851c828b00342e88c51013615c463b8be9192e185c007c78f07a64edc1d9840907ae1fd458a800f193104b6204812c827f2de45a9412d8c9625440d2409b813659cc088c00d157d043e8ac8cc6817f1c744c9409b87860f5c1e985710ba2003405f809b17d22e246288c97162a303c3c8861b11ea2eec55f822124f502fe1e183d707a615c42e8800d0766026c5f48b8918a2325c58a8791063602fcc078c770c2e003e0078786817f003458a87210ba231441d98c35139e31dc8708abe8137003464c40758ae2327a007c3eb16990036006800f0dfa102433f87f302aa1494087400f87b6003a039d65f28762b8a007c00f00e600349278409013501ce006800f025a103c2048073249e12ca039c6550221003e006840900e6003c0068409025a165405f85b300ea04fcbdf81450ba20bea0a2c3d707860f4c204840f0c6a145c0a281b71dfe5b647f6838e828b3fb483d900f22523d64885902d06c6035cae7413f896601d605f85b10b660f0c1eb83d3001a102420785952ce6078c12f819500ea033c0dd81bf0ba2145c09f40bf801a10243fa80cf0966003420487f5177a17441e1840f24de078c0ca820f037e145c0a88b2511d9003e0068409001e01ce039809b878e013404d8bbc80e71f44b398444801f003420480bf0fe604b400787010de606ec0df84de801f003400785ab017e1f441e98409025a0b4cbdf96730fd216c42d98637095a165417d89ad150e1744552834f0f5a103c1eb8a35076622845f98d79028a01cc9548f77067e114481b82f91e29051610988630816255c3ab8801156e2ddc55640bf89660f0c1eb83d3001e16c42d985ab095a0034204840f025a0ecc03a820721c206ec0df8191290622545f98d791d1e0bf42ca8bbd09b6033c3d685d1020a04fca658717054205142968205092a05341af84f106fe0944195832d1d0a1efc139841d0d26062403992a923720a1c7e680bf206d062610e885b10ba22d491e8cc31b6a597c2318f0a829b04145de8c8102362c948f384790d524c1c3c14145820a2fcc6bc81451fb23c7403992a906c62c949ff825116b10516640821310b621741028847247a12540a2965f19c62b1a09fcbf31af23a3c4768b2506be0944742838f0a5a284c66192091fce0a1c7ff40cf98761fec61c400f801a10243fa800f001a103c204820f0965003e006812d001e1024067400f801a10243fa85af2a1205dc02785b507860f4c256840f02a208340dd81bf036e))) (q (ReplayFast.packedGroup 6 0x58421e8d65083e32ac72a412f8cea19cc018801b0dea073405587e5025e38c2068c11d014a006c00685d926a24dbc06580d11cc214f4323866281a3003400884af01a104be62d82d8823b053c00d8e6d001a0e02065c00d0db5029600d800d0ce21ddc1ec866f0c5a053c3bb801b07b2004401c866f1cda36a4732801f090a15940b78c4d142e54fc958824f29964824337867504f608f412c8dc4813701340298bab0036004421884d9001a18447308d1b095e2b4c5044097801a19c4337809718320ea460f401b803601b400680a5013618c42f040a580360034036809b2b26177c2f0862f001a01ac052853d249e16f2052c561001a18440298145009e0154028866f147634cc01190652506212c5ba409b803600343088053009e19bc3388789143a187c416401b80361bd404d87e107b6026e00686fd0fe22e2a00dc01b014a072c37a87e1061e026a052c01b001a0294ac984ba814b006c5fd81330ae604bc0a286850ce219d405295350506032c31f86030239032e2b98bfb2b56473409781450d0a00340de80cb03a504ce00d800d0efe1bd409981c5039607245fd83572b560c3c3f081550ae6032c0f641338dea02943f080a5003607440f89595210a04cc5ed41f18036029462d81d1039e053c3bf835505d20b6408841d1829e2fec8e695ab03a1074e7188da91c2a371469e8d85003e180c143840a83a3003433280cb198236a470a8dc51a7a007c3018d3a814b0f6c00d800d0dfa1024473401b8036071420d81d10037006c37a87e107b6006e00d81d318b61c1c37a81c905ce00343bf866f0ce21b5c052835b1b5a0b6432641d38396006a052c77f0cde19d41ab825c8037006c20d409b801a2e2a00dc09b029e074caaa800d0cde07c4052869b2b0a01e4a4a936f0b661584317860d0a860e0400d41f18dea19e40a2800d002210c4383866f050a0b944e583810c0634f46ff8dc51caa552c678804b057e2dea04dc09b001a1bf437a86710cea1f840a783811716399469e8dff1c621fcc1fd82792b0a07c46d481b30392361467883a71c2907c60088569090a007cafd409b829e026c0e981bf03960f6c1f0800d00220e045c58e651a7a33c46c28da907be15a441c409b8dea0f8400884310e0a07c4c1a809a83db0f7400680111cc233c425893810a49053e0069384823b004401c801f2411006e0088e61003633c2088c3dd001a0044218866f0ce24cfc31e8e31012e3062006c29d023a003400884310e0a1bd43ef81ed09c204440d69075159607b43538111029e04e4ad3866f023a4194383877f001a06b41d78a05053a1bd43ef8e2b19d6370493582c3138d053e14e8705023a004421881ed0dea13840a741118e0a047400884310dea0a740f684e10cde2e8c08841ed83da0034353829d0dea1f7c08e804f0cde07040d78ba320ea24a41d185951c56357c69c8b05066a0d0c8328dc0853b003408e81c50c261c1c3bf866f0dea19fc3f081b303920ebc50295af06ae4194ad395ab13d627744f789bf139a0c7c1f3878d04530ee43c341ed823a550c3de411d83da1a9c62d800d0f8205f408e80f900fa1bd43f287070efe027c3df829906aa0b8c16c86a703da00343e0817d023a027c07c807d0f7e0a5414c801108621bd440181c1035e08a4ad5827b0f5a380c1ac8d2c845338ac6fb8e0f1bb2370469c8d7f057a08a20f6c00d023a1f040be809f001a071435386750efe0d5c33781c92b4e0974ad58c5b0f82047407c86f50fc21efc2a08699249e0b6437a87e10cea19bcad3825d1bca36cc14e8cda823b00343e086b503da54fc3538c5b002210c426c86f50fca0034383877f0cde1efc08e86b106aa0b8c20983e50d6e070419d81ab16de13dc57d433b8e0e1bd4171877f06aa38ac70785111b82478c19d8ae68d6f1c1c37a82e30efe0d54008843109b22e8cad585171c5637dc2888dc1057a2b9a0f6c6a718b600343e081ed0d6b293c3df41ed801a07140e486750e0e1bd4173866f0efe0d5c12e81ed0fc20b620f6c77f06ae569c1ee8011086237946968db319b64cfc0f68e028d4f1f04007800d0cfe070c5d189288cff072c006463d802236cc33e8e30850718f414782831b9118f670a82811bbd0d662b58f94801b19fc006414f802219bc088400d801a106a08ec66f0ce219043df400d8cfe0032046c5412d2a01ac00a400d8f7e0d640088431011a00340e68d9a801b2d5c006408d8f820d640078ba31ff6176c0bb808d002210c46cd81bb08d60472046c7c1001e0d645d18ffb0dea1f7c04683591bee1f040078da3002219c433984751ca211ec025801f0072383c0b68d88801b00343df409b81363142006c63d06b2004421884d90ce219cc3e0800f08ea19bc37a87df2a621b6464385db04f6351c5d1814f039a06ac607800d08dd053e00880391b46383c0b6814e86b307441ac469b802210c43be87770cde19d45b289e286b31efc3e08359001e1a6633786710db231e42a1862f1b4d0d661ac87be81370044337809a8c07059c0b68d2886b30d6433786710c810d6633f877f06b21f04a98800f0bb6074c31887070dea0b9400884310e0a60d420c83c307ca1a64006860302a91a6600884310cde303c9f093628c0719bc33886028d0b4c2c6a3463f85d20044337863e8c9b00443378cdb1b66374471843df8efa) (q (ReplayFast.packedGroup 6 0x4dc2b889f2826f04642738511063e0ff41f281370c9209bc1388ac314de1e3c11441378a22139c1fe82fd266216041c38ac28233144427383fd07ee0f942158119026e4cc417e83d90ae20aca09bc3fd081255cc09b852f049f1f043024137881255cc1fe92b30c09046621593310a660ff41fd87d102324acc2a681cd0fe2093c19386f3236e31d4345834506260c4409b81530bfd04de2e981370aa50d1609c803a823310ac28884e7094e10241fe83e502320c4cab98605256a0d1208cd33105fa0f642b887c100122a045648a7102322b321ecd33104322afc53e8a6f07b22af2215c7ef0a66139c288831f094e10241fe83fb07ee1f4417e83e50b0a15cc2de8a8115662a9c15387470f5616a426786091966229c56482610d5e10ac23844cf95122a9c3a387d10ae22b3432e83b7099e153c4fb82611d7e0d6c56445a98b7a2a0417e865d0b524c8c3df8acd05362f6c53883b913ee2b2498b813915b116f600487c10b53197499186048ae70ff495985728b0b102451a92b507fa55cc30242b38566160653e89f7157914ce1fe8533081247e43024573ad121812299d24f0f8214be0048abe8a4b157c3e041cb839646aa288c3fd07f62a3a27bc6132f990e9e14983a689b3136410c44e787ee0ff454a44d985d609c2253c3f7140a10241fe83fb081a27d452184d90432129c3ff89b4894f01ac03784f7094e139c4ea44f780d601bc52b84e7a77a0c52253c2a704ca1d04253888f23aa26e44db91792a1a26ba26cc9a3054e13643d482650e82129c44791d5253e1a7226cca431361133e8e99285278512ee080856b024d12ae1dd89ec894f105420d83e5252d0fbe30d871f0f1e0c6c1db85fd1a0d07463bd83fb0f7e0fbc0e887c088eb09c417584038ae208621e7c2eb0432100c1e786c525561f848bc8ab715361bcc4b28aba8807100c0c983cf27d50d36110834c88b31fa423a427198a209c45568c5108b259cc24bc0090f81116622c821888eb09c4628445988b22dfa138cc57092e09c222cc2192e3e5ff4b3983db0fc64c046278c2d1886184c2678c4686d334fc978413f8c96195c63e865518760da410c86370f9a15c464f845918ae1e3c2a486172532246c48c891f102648844c68b67163611d45e0831f26f6324c25384e71916199c38c813e894f2e3c1db928d16a511d62b88c9f0f1e2d9c58d83f908d708841eb841488b30da410c8d3f0f8110f601f8b5288171f348e243698816195cb4487ad06d1107e39f8669092a1f3439082a515ba14bca7789830bda2d9a205c7ad0cae2e2a1f0c5550956476a1efc3f726da4e4a1eec19308b10f66132977123ae5dca1d7c3252eb10e9e90b8d30874704ac5714381832a51ea1bad7a32c7611d21adc4710d5d0d66a3c84a727550d4e36787290f750d3e1868356869b0f0c1a7433b8a8e14a219cd2e324290c8607792de801b0034190430f801a4a4211bc00d046d0c160068532803b003400e42e9801a38fa173c00d29b9063e006818e85cb00345ee42c3801a530215ec00d06e90a760068754851300341a64285801a2c2a141c00d0d4509e60068cfa84b30034144424b801a092a129c00d2ea9093e00691a0847b00348f541f1801a0d4a0f6c00d29e9074e006858083a30034b0641cd801a4e1a0e5c00d297d070e0069472835700344b941a7801a469a0d1c00d233d05560069072829f00343864145801a1e0a099c2a725b504be20f846282535d9c29a411d925e59aa088c8fd0fd90346006961e819700343e88f72818f544c0d140aba60e1aa2052c7990b09026e3ca8338812f05bc4fe408d8f1e232a02ac7a70b51010e23f8df480370a1c09440158f2635c2008c2871555003637a8705002210c4006801b002a010c0368b9b0bc22e8c08e81c3035a07043f2907509c22b2a021c01b00aa225c0214055802a2e6c0be801b001a004421886f501f2200c2f081c11745010e00d953f0086047400a8011086219bc33a84d90a2e2e8c09c81c30382569c62d81ab15f609745b782530221010e00a8b9b02fa047400d800d00221bd42f08ba30272070c0e095a70fca316c02184b505b2336a021c01b002210c438286f5001a2e6c00a817d0bc22e8c0e084e10386316c3f281392b4e032c14c936516de2bec1299224802b0034338801500a2014c3088043274228ca021c015001a19bc338861f001a0054308806b003639b404d962d001a18440278d65009a346c0b08051003639b4029814500aa010c00880392d7633c45af9208803f0c1440640158036003400884310cde1bd433a80a5023a00540d3846b176e02345d1801f26de348406596cf0ad636a47638a532a6e2df2046c17b2cb9007e00d80a5023a00343378671174618b400f801b001a00445d1936f0bc2032c0bb8d3d1aca15acb0c40158156053c08e80d1025e006c5d181392a7e1ac40088097096a005462d95a70265005633a867300362e8c09880312a7e023400a81b70a12031c665963719dd053e08e80d1015606ac04b40ab8cea19cc00d811d01a204bc5d18131006204e4a9f86b1039a02ac62d81338cea19bc12e801b0dea1f9416c863d2c0504be006866f0ce218b2068c11d014a006c00886750ce603442b08ba3029e36a400f8131027200c403f812f19e212d40518827247a234442e8133003e0872099c01100ca) (ReplayFast.packedGroup 6 0x28720d5c9fb1475014602884d880a71c6c0d5401d8fa20134a7f801c80a32934026806b0a82493c7fd87c0809b0134027c08d09b5013602880531486013c03786f11466274c02a89f507fa0994026414d84420152029c053066626b2029c9d3140a0f9c521804f00de1bc44fa4051942a015432c814c809b014c028804d060d0ce630d827086670134027822107ea064c10343079e5e430c27590c485eb1ea434f410d821a2ae215ec9f7169909be3cb978884c3193c617424f8c4a19441c041d1816a18bc2268fc2835715242499310833b4d3405a947d2a5a26041ea40ab81c6362202ac055011b0f6c15e4055833a2af41838a7d1586023454a81ab07f62a3c02a8a87007e2afa02ac08d152a0c1c0d583fb151e0c7c08c80ab09b2015456182710f1e26b41e987c108361efc7de89292eba0a6413781c104520b8453741ab860e02ac26c8055033a2af453e8ac3011a2a544d68abf0e2606ac54383d3161106ae1388ac306364f0c00c88b904de5e2c558405594fa067455e87410156136418382711586023454a83e507ce2a3c55f87f30fea1c4c3a6863703a22a941bd8379027a09840d58a87076e2ddc55b86491562151c22e805483570f4c1ac419d860e1d249df83070e9202ac0468a9514fa2b0c3e687f3033a2a1c1db93c3117248844c783fb09b209c45618a8f11322aec5cf826f06762ac20cec307015613644d683d30e921fcc3e081190f7e1b4c7de40ab9586023454a8abf00462a1c0ce8625049e10bc80d8a8f0a9e2b0c17d97cd035600242c58a7d262600fc55e87490155093e0ce862515862afc2178abf07f64f74004824e833b2afc0118a87158602340ce842f05f64accc04419d95862a5455f8a8f085e2adc56183b7157e1c4c3e68a7d1a8a00fc153928d0e763c7c55e82fb117622e499a93311576199c2fb8b790bd614a4329408d833a067c04682f5157e4acc2b88ac307be10ba17acabf05ea18120cec08d033a008c55f419d811a0674be78ac285eb15c4305419d8fae067417a9168833b2a1c53783bb0f220ccc55b87cb011a0f0c9f794af151e29f418c82a1033a086419c8abb04ba199c120901f067a184c2f68351113e23241a587ab023e16345584351910e27fc55f433d84820c641dd87210f2215844d5937d11e624f4850898b13120e0c3178887113a2a6cc16834b086e14fa19cc08d06660f0c5378a7d054252bc9f787210fae2a1c55b89ad096e2a6c78f937d131614b455e8cd105eb0bd455f419d94de29f415093ef151e52bc39087d7150e2adc4d68339157612dc54d8f1f26fa262c2968abd033a334219cc38506320eec3e586670cee090449e84ab04ba226c80f85ed14b906761fb819c866702344d683bc811b09c419983cf0786023455f433389b22b1455f8571066502361998ac5158609c41fb87f314521fd491393eb0e9a47245438637157a067c5528a8f063219a43d4808d156d0cce3fd8ac285eb2b0c1fb842e857b47e423a42ad82264d6214ec68906a20ba40e98426847b3834093419b891205c440c400fa6a2003c8b74197ab920af4af4417fa97a50620b7c5230681059e2be814482c30d9c0b0941c82cb09cc352902a82bb020c42b415582de1234904409982ce026209bd4532cc50246048945e8197140498940a98b5e0512013c2ab079a02d48fe8959052e0594a8980270c5e0c4c20681df026a01f2013c165004e0aac1e694af0326065c397813702aa08f4a898c5901520574330862b0b6e032a0aec165079a52bc0c98137016a08f40ae951323fa10340ef86330fe20c1a054c3cd02ca04dc11e8027055652bc0c981970e5e05540ae951323fa02d405484c102fd02a61e68165026e08f40ae951323fa02d4054817f881a077a054c0a90e5e0f340b294af0326009c8fe96c105562564116850f18b204dc11e819702aa0574a8980b5095a0ad40d984c517e635e41fb86612f8a41f475d90711c3e120c4c340a9879a31640b28137047a009c15594af0326065c397815502ba084405a81df23fa5b042609513095a0ad405483f70cc102a61088bf30fe208446bc97c5043a217491e883d01520fc47528edf1a5e3b8a0aec3cd295e47f41558959049a02d40dc95d12a5a138a09bc701079a0594a57819323fa5b04a8982ab12b208b4126802f016a04dc99794b30c5e114a09bd1fd01f60fdc206854123fa03ec1e682ab12b20a5c05a850700fa04dc7e181df026a114a09bc3cd055625648fe82972556276c0c98c59016a12b415a81b9026e47d419c8b8a826f03ec03e815d02fe04dc41785d5171505968fe83cd18b202d43978197055650b417a829d07b20ccc4ed819303365b048d8803108921374270839b037206cc9a083f708921cbc26e84ad056a1a2ca968c4502ca141c0ae882f23ea04de09b8ee31d963a947488edf067a337209bc137055a3c8a1cdc7812a5a140c1cd4333a3fa065c05a83cd055650b4932916907ee10340ea97170665065e198819725f50f6615583cd016a117ca1643bd8c4a31ba154c62f17b60aa21c3c61b2711097e38f825f0fb90ace3d482b2868b0bc458e4137a92654b425684e5286d0466253813706260c4408c8525068909be27b826e868b0ff455f849702330ff408c42b38e820994ba0413787fa04dc08cc11913e504de09b8119077a1f0209bc11907fa))))) (q (q (q (ReplayFast.packedGroup 6 0x31c40a48234810b35ec9fa8bcc80a72e3c0428c570a9219dc5cb86670f960c6c0298b1f1742297c38e83b5054a11d465b86170fba0a8c479893d045204a44c5898908720a3c4338887113a1ec41b2982d03520d2a029c31b010a0e4462b85490cee2e5c00a84ad0cce1f2c23a8a61193e2c6c52586170136014c433409b854a0904388831b1262220444d929d19ea4f3cc16834b14ce1afc3608123073902169ec8c9f171e326462b871906360edc33b8b970c2e1f744c1916d010a06044c4889d11fe262c49a8015158a02d49ec872f0a920f5c11081d5023e15d41a584310cfa08e4b9a82e1020a137417e873b0a4e1d82042d74d0079014e38887dd131222744c5888724f20c6c12082a5054624f411484a3305a0d2c35f86c10841005662b8c37029600540298b8f0a9218543ca843b013602149ed856e810b0f3415593d90c2a10ec38d84930a920ad435887950cce1f2c48088fb24f223a4b93891527ce4f8c25c86f3293e08e411f809d010603840c082e101424beca578827062e0ca446e886723621aac05280850d661ea45e640858e36124c30a843b0972122c65a96930d99005600a8bee80a7052c0908c24802b052c04d8b8f0f2a178c00a867b00a6260c0428c0327b230ac60483b70fb90216029898311f6239404d80150cfa2e3c11f867b006e0c6c0a582b50f2a19dc249822b18ae152430a93e316c205ac2b784b901c20d0c2468183102e48f4acb80a1010a22fa0c1d3d914cd014e62b8b8f0136052c00a8c150926245433e823b0cf600dc18d82b50f2a19dc33387cb0a9218544a5949f10ce060c0c281870486168c2cc881f00a615bc48088ff11d226249f1822b01c2565c53397868487061c5c7809b0296005460a8915293e06140c1831b0f2a199c3e5854910ce252c30a84930cfa08ec33d8037056a19dc12180530ade122c48088ff11d226249f1822b01c2565c5338827118e201c40f84e90d2a1192121cb8f01360c6c00a867b0cfa305448a894b0f2a199c3e5854910ce061c30a84930cee1ebc12184b911d2262c1364243813612345c78015047e00dc3ca8677048605ac47f898904db08ac64f42438b9e242449286450a560e5a0c3d3d90295005600a82a71662061c00a86ef0dca2e3c18d814b056a026c3ca824318ad097e404959c8487199c3e585490876185459c93e7120e60444338449127216643d788eb120612e40b580e1082614da00ac0150a9209c200acb8f06361e5433387cb030e0054433418782962e3c498818727ce315a115c619076e097a0c3cc0302524f64615412986360edc94e4015971e0c6c0a5916d002a4f6461583b7030e0e6200ac09b0cce1f2c249871b102a315c21d861527ce241cc088015127212342cc88eb097203843a884ed0251061e1f2846b153d052e04d8b8f0f2a199c3e5814b18ae15240c38a11141e2c045eb871d04820c6c1da82a5063a090c95c982d05920a341ce830b0146048c413834b07fe21e444f889b030649e48b688670d06536c219880704560dac176826c84870ed418d82410a921ac43ca8885113a090c1a387b10f7e30a21cec2a5076a0c6c120871d0a921e5440d8827073a100c164888511022274121916d068e536c3d8842186ca06a2136c69704d9100e18580a2873b0a941da831b04821c743ca83ff19d20614051431d8d7e3092185c3b5010612641ce418798ae2e3c58d81873062100a0a5cb8f0cee178c60a8d6b0786117c31a8b1b0482061c62f83bb0295061e49b8c9e8297428412e94af030210da090d3d908dd026e60a8187171e1e5433387cb0926315c2a48d05087618545aa830b23b21b0c4988939122a240ca4f8b610106048404d85970b321084433831b063a292cbe1409b971e061c62b82eb0f9615245aa830b0c2a1b0c3ca84930296038424491d912622454a4f893912062d840b5809b0b9e24444ab8800872f292cb36409b88761c4449b87ff2006565c04d88270b3213fa0c3cc57030e3052151c39726f9061e2a48b8f0f2a199c3e584930876185438d8b5506164764361814b126224e424489151206527c5b0816b0106048452582a3121e216408385992286061a151c0e1006623dc4148535014213b4274881508420a8c404416b8a92185421d8b6102d615ba1cec549054a0c6c1ff839d117622f493c881322a615ac2fd445f8c2a09c20a4c637029220ba228c74b2f5511263c992d30add10de1388c8b16723052209c75d12150fce0d3813a844b59f49e4817512ce0fcc1e18225094a104a0cec177079d007600e819c804f007401343bd803a0ef2154c01d05510f8600e83e0818f0074063442f803a401a215c01d0abd103600e8450874300741d043f1803a22821efc01d1be50f6e00e8f2887b300747de43d5803a137a1e7c01d17390e6e00e8a4e813f007404f4381803a33421bdc01d0ecd092e00e824a86f300746674359803a117a1a8c01d19290cf600e9648867700746374333803a3112183c01d130906ae00e942880fb007460e406f803a2f6a036c01d17b101ae00e8bc480a300745e14031803a00c2027c07d003b00743f4804e809b19a428f88c8803b0144526804d0c72290c03792cb148e007433b81ab0b2a28ec36c80090f7a27ea00ec04d00d618bc2a0874d00da1c9c226801d100501b6036806b00de48ca0d5c1ab1416) (ReplayFast.packedGroup 6 0x7140e78d9301ba3362008c0071c4a32e433586690cce0ddc70080110ac2006c0b981d31c32121422088d5119a233c49588b510ba014471781450a9a03445228e1d08c6165c7168d150402364c68480d713d1006e0088e0106ee001c712835f1a564f0404588ad1292006c70c80511c5e51d41c48db080a319a433387b9051e1234365401b800e0ddc00893c10116236c69580350ac238047128cb90cda19ac33486670862121422088d5119a235c4388845003636c41168e39028a4abc2a78051148a01fc70e804b08c6118404a859709ca040c7168d7303ee1972045cd2b0ac238047128cb90cd6199c41e886b119e006c6d8822d028a01440458d491c31022e2a68d2b1c4a15fc71494131ae60b7404581de80bb19ac33385690881004626c87c1000f32e40bb805d000e00440918dcb1c024f040a4828f050e0a2c08b85af1c5e36c46f191b3045a0a0c2ee86870ab65a82091c01105023802008c011000e1c8a008c12306be19b433480111b9609ac43f88e300ba19ac2ca85b302a216d47168e1d2c72119c71084e509ea3424a19832103a9048e1af866d0cd200446e5826b10fe238c33581230b2a16cc0a885b51c5a3874b1c84671c42139427a92cd1a11048e1af866d0cd200446e5826b10ee012402e8d2b006a19ac16e8d730206201403f808729723422008c05d1a560d7c70093c10246364c0b182dd1ae6040c01a8cb90cda19ac14281e7002234246d88045010e54541488095056a0cf44118d2719b1058e1bb85af197205120afc29300d9052e2da8e1d0096014c09584812c9d048e02e93c11c02001c695817706be05a40a58e1902462fac42d885f116a22bc1c48db10256057a091c177024617720a5c17702d23804003805d1a5600d41af81631e62052c3d6804b2a3a38720a5c16900a6052c90484871c5d05a607280e31c42378c14983ce82c70174695803500a605442da8e1d009611ec90480dd01ae3364acd8d0882970ae42ee80d302471eb4798400780ba34ac1af866d0cd215840918d93000e15ec70093c10292394c19f8db1029609ac0b18dcb02bf51d4717414b90ea4462003ce011c32001c0a4856106be32e4336866902be05dc029866710ee21d446788ab13520e3470e87ad0b6a177a0a4ccb90502052a003c1231b2615840bb80530cd6199c700800704f6019c14584411bc6233c1e7885d25ca3882003c5af022e5c442bc85510f02048c6c9856100ba34ac01a817700a619ac33381490882233c46b8845011e5b9c6b9800703e6205c06b8d0882930d7c3368483090e11ec7108e2f1c3a0ccc20796511bc61a946848dcb0e4a0bbc1338d72824701749e0856100ba34ac1af80530cda199c0a48e2f0736378c0b488d7014a38640918db10c0e380419f82471162462a0b4c1491c5e158402e8d2b0cce211443981691ae605ac70c81231b62006c700416b82260784a5a8e1d05ba16543358669014a11ec37441498292158402e8d2b02c6386405288cd11ae21140b488b51ae604ac16e416980a651420b1c35f197219b4334857b1c020a3c0afc26b0297372c1bb81448293158402e8d2b00a6199c43b887f107a21ac46788e3014a3864700801b1b62048c717812b05ba51446b9412b8cd619a42ca85b51c3a1204231412387365b243b58299005e08bc19e84472bf10296335866708863a4c25696a71c4101761af8cb90cda19ac33486670256048c6c981c51c5201748dd80a5038215842c38dcb19b2386413584b510ee233c221412b9c0205dc65c827b05020a1c6e58db1014a0ba4027857d0b5e45ba091c35f00a632e4336866b0cd2199c02e91bb0ac2161c70c80a51b9609ac43b8875119e216c220812180c2084a052c37704b101760bb8cb905ce04e42d785da80a7014c6c9816d1c01014e029805d00ca353c0af81ad1a5501960f082ac80bb014c02e80650cd635cc700817102d2058c7128d2b1a9e34643b6830d1c5a079c2ca85b51a123874050c4f502fd014e0298e2502e23802029c0531a9e058c700409b810602160e08cd880eb021c031c1ad1ae5014e1af805d00c619b4334805303c207a40f38d731c2e342404380751b9609ac09595f280eb014c0a88cb906ee38040b48d2b04b24534494405380a6042c69581691c01014e1af806500c632e4336866b0cd2540ca5a85950b5e3874173846311c221f41358dcb06ee380412c81691a5500f641292e4802f0684063401581422c6c04d8571007a00545b88cb6802b014c01e801707862c6c5c783bb00a600f400b80a526fa262c44392791312315c479843905460a343588cf3013609043d685490cee2e5c00a84ad0f9601d48508e6f036607140e4901f2fd23e1c76080850246020c06f80a3104e237440d86cd058a275a03ac3bb0a9219dc5cb87cb2366259c04280751925005e00b8bf680eb178c8d9825d04625804a57979b2f8a062201ec0a5171e2c6c38e805318ae15243e585e300ea0eec151937d0d62262c4c48983110e245495c829f0dde0a8401e85f516562d740c086b324222d6c5948529168a4f4c2c7407580ea026a052c09b0ae2315c30b8c9e8143014c00a802717dd026e23a8bbd08ea2e3c0298c570a92005433387cb0bc62fdc65b821916ba009c38c8617163e0a8c150937d0d620ea44c58989195e29944828a5b18822f349e992032f1e)) (q (ReplayFast.packedGroup 6 0x385c7168d09015e0bc402280871c3a0304a8f883101fe042c40280351a5500060088de3000e32e40008e250082364c652806504f635cc0e581e903ce385c68482f101b2021c05d8833118e21b443c807b1b960a4414a8e011b6238bc068812b061a34aa020c0011c4a001c65c81cb0022378c07180011c4a001c0298cb90cda199c0208d2b061a161c2d791bb1c020cd4174828b042a5acc6d840418082387402580111bc6038c0008e2502ee001c0298035042a216c45a887501121584afe8e2d022e055c3638149005a35cc227808319b1045e0bb866b0cd21654095846308ce38bc03384f500f634246e5829518610226029821510ba20f442d88b502ee001c33586692b7e023c07f8d7302ae57fc0f985951c5a342427a84668083000471280071972547c0208117022a4e72012c0e3009611fc6c44001804a02240008054803f19ac334847f003d022601a80331a5633640b980f5009d00060008e2f091a00446f1828d004a02246c980e302963874211811d028e013c0778d09008a055208ec0532ca234240229208800302246c980111bc6001c65c811d0002372c0908e1d0246052c0a8c28b1c01048e65c8035006e048c6958db1029f00bc14e96c88297012c071800700a619ac3349207101a218445a84630b2a0c345f58d2a824700dc0198db11ed23362090c4230d42132c090400184fe000208ec0111bc602246c980e3000e014c65c806708fe387421186a1099604846e5811d00f50486b2386a5046613ec0a7407b8cda19a409140258022378c0448d9301c6014c336866900f201ec13d8025024238bc15c8dcb0436216c43a812384d20bb41778e1703fe3422090c0e300a6380402888dd247d000607180530cda19a40008d0903fe385c1768269023b21ec10d4001809219b433482ef04d221d443c880d1066000405d402580f601e40088de3000e48540a9802502b1031e0438094811300446f1800702ea329403280f9011250149ac80258eda04547008d2b004a19a433380c71c5e0a6415c8db11b960cfc94382ef01923422063c0250b2a32e43358669091a01444a388b508c607c470e4089800e01946b9827b02ea00446f1866d0cd207a40f38e171a12036417895b9106621e446e82691b960ae470080511c5d0046003866d0cd2004407d8e010112364c0ba8ca50666129413d82971c5e372c6d880c71c4a01444a3894910ea21ac13580d106c234ac70b81e90ed9031e65282971b62001c063830d268624a469587ad0ac2210a044c011000e0224108811d061a55140ef411d8992524a044c0111c02031c0448e24818f03ec0bb819d0666129413d82971c5e372c0918db0811300440368595011203cc2468e2f0666051c06340f380a6041a063cd2b0022014c65c806708fe387421186a10996031c6d880d110d62174a6281ed1a11031e21186a10d1257e425f818e8113171c008806d0b2a014c4888909121a21c449588b510be014471781211a560844008866b0cd20224231805f01ba38740688cd908463da46d8406d8b2a03ec02981730666013c2528e011c5e09ec14b8dcb1b62048c712801b8f72123408e80508023380400d806d002216546c98e211c4a122407280899c4a364c0298107121a09d2008c01b1b263884072800700a619b4335830d1a5600d40088d09008a022407f81131ae6021c0794089802234240228007061a34ac01a801b1b2638840368e25091203947008053247e014c65c96c7103638bc14382811b620a0c6e5401182963364003830d1a56006c6c98e2100da389424480e51c0202244f88e1702a2056c0088e1d08464c4c1ba80c71649054601a8007005646c46e5804905023e2a0a5c007061a006c710809d029634240a891f503a905461868dc28297364c003830d1a560bdc27284eb262638720a4c66d0cd6055c07f80f3812a298a036c01b1b2638047108007197205dc0368e2f05363f7c0d58d0901e63364161866b0b2a16cc2da8e2d1c3a2db4a5d963880db05dc072800700a619b4335828f091601b46d88297009e270c0798d0919b20114019949b0102052c04a80ff02ad01b61478007006e052c7f2830d1ae634ac18480d08037380400386690cce006c712839b00da057c71785a7052e372c6d8812326d20c340f481e71a56385c684833f05e64a1a091c0370cd2199c095814b0692238200dc0f702ea38047108053091212940278dcb04f60a6c14b80491c5e36c40288037129e24ac034893f01b633644dd8d088023389471080e5040238b42cb8096801746ec2b08b0e800f00446e580071c4a0d7c33686691c020a041358877119e006c695800b1c32029e242805c801738040088dcb05020d7c336866904d621dc435801b1a5603446d893c1000e389443f894f00a238bc41e923d00a61dac34496c9056a00bc22995f90ac212b405a812719b2002c05340d18cda199c19f82468037001c7128e0106be19b433480111b960a04135887f129e0144717887510b621dc91e8173003638640688d93035a07046b98cd90066048c14d82991bc626f46d8412386be19b433480111b960a04135887d0092001c712804f194a034c0cd8e2081a3014c933821d1bc6034c14d81aa81170a749d5401b86be19b433480111b9609ac43b88cf10ea01240038e2500a619ac3338039090a203422085651c52) (q (ReplayFast.packedGroup 6 0x139405e92490a323802024d6cd005e09ca012c0011a9e19b4334817b057238043b88dca8017002c6c988cd108e00046a780251c4a0144695817b00be05a40248dcb1ae60584700405f8016364c467885d00022f3c6a7405d8cd619a402e40518016364c467885d00a22faa02ec4eb08c101460058d9311ae211446a88710002353c029805f01c603740728de319b2388409284bb1c020cd471480d109a20b546d840258016364c46b88450002353c0128d2b020215a4b73404b8b3e0b3a024c0dd036a3362012c039119a002c6c980251ae6002c6c988cf10ba014c0da91a919b1009642380011a9e011c336866b06820424214859f012a38b470e807f010e020c6848cd90a2a03a4066400b919a00e400580251c4a15a40038d2a804b235443e804111ae00e40008d4f008e014c01280d301ee01a4022c1511bc500960128e2102fa235443e8041119a22d401c80011a9e19ac33480451c3a59bc2308e2d09ca13ac00294031a11011646b88d50002353c02380530cd2199c5d7827b00d2036c0738d091bc63f7c25282971c5e372c70083491b6100960be88d510fa01040058561119a22d449580011a9e19a433380f9009e1784494827b0f5a165436582cf1c5e009470e40418002353c33484850906121c23d8e251c4238bc70e817d01f2009615c8a410023372c700827d1b61002e46b88450002353c005945d1a55002e4668039000f00046a780470cda19ac0e081ad19b235cc0418109012900160008d4f008e19b433581e503de35cc6848109018d0006029866b0cce001c0008e19002234ac085830d0b2a002c70e951f1c4a12140029519088100160088d2b0216001c0058e1d2a3e389400280011c321594009c1c51c51002e0028007002234ac3b681e71a120c342ca800b1c5a01946b980011c3219ac23d80a101aa0212008c007000a01946b980011c3200e4336866b020600440f38d09008a021c04a88cd014e389405285611252000470c866b0072001c00280651ae6040c00881e71a1201143368087012a23340538e250026238c33485950b6a0b3c70e4011800e00140328d730206000470c80530cd250142ca801111b60b3c70e85b51c4a15a4a4380a68023001c00280651ae6040c0008e19007219b433588cf014e38942da80a51c3a15ac0258e29100a020c0e48cd8801700140ba80011c32001c33481eb0c861db4a028a031c3a34ac2ca8e2508fe04bc92d805c800b001c0128d73002234ac186800b0b2a001470e401180aa00946b981f31a12000470c80111c4a12146c9805300ba233c42e94c4804b000470c80111c4a12146c980251a5615a402e947f011d00960008e1900223894242800700a619a41868595004a002e003830d1b26002c07180e51bc601b4710400b800e0c342dc8595000238640088e25090a364c0298cb90cda199c005833505d236c470082872d66086a012c1071c3a242445a812e802305dc00380110d8e35cc6c9830d1a56055c07f802b005a01540008e190072014c0128e1d147e13941138d092ca20314710804f0906039413d9209009247dc6e5402580a6199c11e85610bb5004602a8d930002386433586690cce16542d985b51c5a387423d812f11b6231c4678833124e10fc25680051ae6004468481ff1c2e00943f58644804b387427284e92d2a3882008c0d70b5900160008e1908f619a409788c700aa364c02981f32d163422000c005000e00049ac8115280a32e42ac8144800300446f180531b26143400280011c42001c33588df004a4da450185950b6a38b4b1c8e1c804b001c002876d1a56364c01a80111bc6014c71280411c3a0094700404180023884712848911ee010400380050eda00446f180510b2a4c4c272897480a338946958d73020657349158e290ac2590426a81d48083001c002876d1a5600d40088de300023884073805300ca57248fa8d931c0238942ca828b091203cc488890f10e224ac51b920701a2014470e80491b6238bc6e5822d2c8d00160088de300023884073800700a6001403281f303ea07dc6c98d091c2e38b4178924b018100160088de30002388407380531ae6001471681eb0402080c6c98d091c2e492c67040059ae6000471080051c4a12240088de3000e014c65c80411c3a01c40f481e71c2e342417884ef018212cc41984ad121a59042b085cb0b2a0c12038cd73008238740008e21000a389424480111bc6039c00380531b2601c40ff8d09013213bc0438d2b017a0c34419859512a501c62118e210912378c07380531c2e0f7c10d885f121a041c2ca931306ea2c92020c0011c420014712848900a619acb698597116a242408340058022378c0008e2101ce001c65c80411b2601c46b980051a56042c18685872376547c2d782e91c3a38046d8804b08fa381a038c0011c4200446f180070cd657fc08987431fca07cc716951f1c2e16546848e1d05e258e4a5d8070800b00d40208d9302ee00446f180011c42039c029810300f6001404380831a1233647d9827b241256fc23e8561138a387203dc1030082364c01a81770022378c0008e2101ce001c029866d0cd601ec68492e52b7e216c2b080950096012470e8dcb147e2714062883e80f7000471080111bc6014c04c83451c5a080c70b4041800238840088de3000e19b4335866900ca07a40f581e71ae6) (ReplayFast.packedGroup 6 0x38640098e2500a632e497295bf10b621742b088b5108e20f4ab581250b2a0cd40258e1d00861762025c47d00b9010e989899f2c82546ca1e907f0a26580426b91e905c900f60028d931c42014c0da81b919b238a401e9662808300146c980011a9e35cc71080e5002638940058e190086020c66c8041107a2154025861324d2165468e81d880d338840028d9300a64b9442d88b50cd619a423e807508c1012e0028d930002353c71080e5001638640098e250dd61d8c3b78e290b0613540e796411a563874047804b0ade169447d891522da17d40c58e011e961bb2021c0011a9e0424023866d0cd62014020c85d000a364c710805325c900160058e190026389471080011a9e011c029866d0cd605f40208d730212001466c803301c2020c40280951076208c0348d0901d6013c13d8043102e34ac23e963d28a2391c70e40698002353c0848064808719ac33680011a9e01046b98109000a336401980470106201443b8e2101c2004c712805300f209ec40b8025091638ba002c005038234aa002c00b1c32004c71281c91c520cf407880011a9e01046b98109008e014c336866b006a01a42b0812704be20ec422807f010e248c68480430b2a001471685a50c3a387425693cb016e0b7c0ee400581e200140644069801638640e48e29008201a4b8d845726665a0c307851680d300d40058e19002638940e48e29067a09ec07880411ae605f471080011a9e011c02986690cce135c263806900e201ec49485e1036216c43d687e508f24cbc21786ad2996158c7178de30602555a03dc0011a9e014c71685e912d65a144288d09118a596403ac4e528d101a603880438002570c6a740418082004c712800b1c3201a42c18e290ac200046a781ad1a5604047108053026e010a034c0131c4a01a4038c595125101a60008d4f001638640d68d2b020200d471080470cda19ac4b58849100a06cc0258e1d2a36590439381af19b25cbc04096791a11012e335866901f9010e56a8d08808306bc66c40138026364c71080431a5600046a780410212018a020ce210026364c0218d2b009634240208069035a026c6b940418002353c2cd80411c5901a60008d4f008e19b433584f9109201a4402404b9c42004c6c980431a56012c032806980660212032c0db001638640008d4f008e014c336866b100a017c42484e509d6050470e85952625012e02180751a55010e0058e190002353c02380350202012c71680430b2a167c0208e1d1a124c4c06d84e500be02040438cd9035e35ca02fc66d0cd6250a021c0011a9e1224021404b8002353c08084890b3634943db8e008027388424480011a9e03940098d2b009638b42cd805e8097002c70c80011a9e012c66c805f0b3e387403285610ace590426a8e2880cb0004b0c8d4e80bf00046a7804392d6010c428404b8002353c0808035008e014c336866b042a216c423809512d602040208d088087014c2e64041801638640008d4f0b2a167cade8e1c8027004c71040398cd619a42cf8462802703942448013007209c41758219012e171c0058e190002353c2ca859f065a387201cc0550b8e002c70c80011a9e15842c48b0f0b2a167c1b78e1d0cb24c4a009c0e5091200046a78e2d0b36025a005c66b0cce002c0098e25090a029c21f8d2b00ca004c71286670cd6002c24284410aca38a40538d2b0002353c33481b91ae6042402080391c390106aed8523009500e6020800b002638940538d2b0cd6199c242843f095a11042b28e29038a364c0008d4f037235cc0848039008e014c33683950716342429e8cd904b6021c07d8805012a378c4188817104620ac17f8ae28083002c0098e25014e34ac3358667090a10fc25684410aca38a40e28d930002353c0dc8d73021219a427280431c3a0e542808d091c5a166ca154013801619ac333805f1c4201a46c98013087e12b4b53401380be38840348d9302fa03e4027827b002634ac243847b008238bc70e8877148221ac036ce0101a236c2034ce01002634ac00580011a9e19ac33380691c5215ac22089a9289a570c2438e1d06be0d9c2ca8e2f2312372a034c66b0cce002c0368cd900d212b421f847b1c3a017c71080131a5600046a781011822217421a856d1a1101a606e805f1c4200046a780131a56040401c806908f638741ca8d09086a13f2036c05f291e3882034c0011a9e011c0298d892926378a02fc0131a56002c335866709063a4c21f856b096238a466c8e010392364c072866b0cce002c241843f09623364749856b1c5200046a781bd1ae6590cae783831d0d004e0098e0080a31d6c36440138026364c3358667001601447178487087e05ec01c80011a9e19a4147806d1bc6017c71080fb079e129414b8dcb1b621ed413e86cb129e21fa009c6670cd6002c0288e2f090e10fc0e08cd9096a004a028c17b001600e4335866700a210fc25680691c420ccc6f18e0100da5a9c6c9406d8002353c0238053015501a6333866b0016014402f843e80cb388402fc4b1095e33640e78e2880a305ec336866700ce0184241847b1c4238741998de30092364c02080f910ee29044358db1048a0afc0424049809234240778e01004a21d428c404982f60ccc6f180011a9e012415c8e01083a372a024c66d0cd203d466c80491b960bbc1d18268809303d466c80810092)))) (q (q (ReplayFast.packedGroup 6 0x1e6c04396712ce631ec63584950a960132043c08d05f5021604687ff19122e345f6831b177a39a41c2822307ce2a34041cc91244e0ff417d40818cce1c5c2df88210eb624b49e7407f80de4cf203dc0f9009d01e60c88fa880eb02345c5407181520c32036cf431e020cfc7954069875a068438182b1197e055a006c00d069d002e005920080cf0a841594065827218d2031c70b05620abc1ed406182f60dba02fc19303b501760b3971680b7083402a4059889a1c9c900948d09c1015ea8a835a80a74cd40034051893e10342eb92e68097199c3c8831b0f9a151c43381288093168417a40478f9a0faa022c7e90259010e14482d2806f4de401b402f805e1142020c1f5032d00363bd800c807b053420a40398f96244a01bd407070100d62eb804e8067046c5dd402d88561f02012cc930ff6324200fc2231699006e1ae9047056e095418a4013816a0aa2008cb1b0ff62c62005c539009d001e393844d2a224b3c24d862f09c2483c07a86dd009e175cc00400585321a24b4c946280070dfc5924001800e0014000801300063424008800b1c320b34b4a40018026000c684801b1c3a004466c800b1c3200140008d4f00a6582cb3c92cd099235cc0f78e2902ba38b2009c0050006342400d8e1d0002353c0038d2b0cd619a427285091c5a169423388e310a225aa001c66b0cda00046a780071a5604040018047002233640408805109220c404a801b1c3a014c009896b2b422b8c22d835f080a098c6e59217006e36c2009c0011a9e001c69581010006011c008801319b1006e0088cd90002353c0038d2b0202000c0058e19008e19b43358423003611c42ca801f1a12020491a401f804a002c70c842300223364002801b08e21654077853d095a007a012c01119b2001400d80dd1772364a00fc0071a5600046a7805312d6134c4248b91247a364cb1e96791ae5006e0008d4f000e34ac0808003000a011c27285051a12004e06a808100bd0046002800b2a8a3862003c00b1c3200143368667003605ec2c3801f000e336426680f50026113c22b804f1b6200b4af79717056a251412294450049001e0058e190036161c0bd80050002353c0298667000e378c07d83cf094a0a5c0088e011b9636c443b887d06ce21ac42795c50bb60cd42ca813b01fe050a003c03300c2002c70c801b0b0e000c0008d4f006a38bc2408e1d2c8212b401c8823247a001c42e8b911b2500e600280a32cbe020c68480911ae500d600f801b02f619b43338035106e00e40278025053221dc6d8886b0aed00d60198061003e006c00280011a9e21f401280f91b2600d442d8bce8073006c0198061003e001407c8d93009238740778d090016386465c962715c613d417882ef1c5a385c6e58d1d031a16ac0a28373012500d6002800b1c32007c00d887d004a03bc68480810b0e000c0008d4f008e32e4336866b2492025457180ff05de5c5c6e5808b15dd00ce00f801b0006002c70c80050002353c02380530cd619a401988b510ea00446f180df103224ac01a8e2f004a03e46c980491c3a01742314035803e19a433380508023006c0bd80050002353c33480fb079e129414b80108067007c00d8003001638640008d4f008e014c3348667128e203406e80df1b26378c1cd818d1c5e1eb4365401f803605ec002827b079e011200dce25003e006c66c401f806a00cc002800b1c3200046a785e7038206d470e8d931ae611fc0b78038803700d400f8db10016386465c8e01003638bc0a79462803700cc029801a803f007c01bc2871c01007e0198053003e38bc00d8e00803f000c00280011a9e011c336866b0cd2380400f8d9301f205e40d682b91ae6372c0848083101609f200fc033000600140058e190002353c02380531972037400f8cc31c3a0d7c1b381211b9500d60198005001638640008d4f00a632e43348561006e336401e8d9301ba00d45878cc3042a3874246835f10b6134c2118e2f024221d425695f9002100f601b8cd900c600cc00180011a9e011c336866b0212020c402884909f100de2b080330002353c0da8d73006e07046c940338b2a00ca01bd26900c2030a01ac47f2a4a00e2019c0050016386400080411a9d000e002800b1c3200046a78035006e00cc02c805b00ae34ac6d88cd90026389401e856100061654020c59b0b3e38b40658e1c807b002c70c8005006a34ac01b8db1006633640098e25099a19a451780011a9e179c9998457284e38742e08e2f0b3e3804a7087b91441004e07a817b0b0e2e640274005801638640008d4f00a632e433486671c42004c71280051b26039401e8035006e00cc02c8d2b1b6233640bd8587036a35cc93492e50b2a217c2ee88dd0f5a10b4717829d04f100f671080051b2603940058e190002353c029866b007a38b40208d2b020256fc10a856110b6217443088b5108e21ac47b83a52ad638742ca8042808338840028d9300963364020800b1c32004c71280011a9e06e47148b0d00bb165468e403d807a01040fd8054809738840028d930082002c70c803d036a34ac0008d4f0202039402992e52b7e216c42e88610ac2211c43588f72ad616540348e1d0087108c989964109ca12b493a977f00ce38bca31806c807b010471080011a9e342401e8d2b020201940408cd90002353c08080051b26342471080e50016) (q (ReplayFast.packedGroup 6 0x33c6b381df0f1e151c0c081950c265ce408597370ff631f2007c009023210240078075014e1f0403793c0801f015408c83f506be011408480bb054e0c7c3e68313062200241f282fd0182032c3d2802304e200b406187c1001e10ac2a38084805b0acc54886b1128a0342007c0cb00124c5c02f80d10f7e028c33387930e221ac411c88c924f21a02004c11907ca0bf402a83f507f20024022800f06220c4c05380bb005a00e401a87c0814b0acc012c025191900e622c80c6805b00e401680848073032c08482a70f9a038418c873b00724c5c012826504de482a01cc0d10e76151c3d580e10f2e042415387cd0632199c548871112da024c27894ef004a22344ca88b9091e5a1c09980b9030202943d58595054e00e466380d3019218dc3a585212fa618a42a1400f823201541fa83f900120bf407080a70212026405d8075251a0a9c4fb88bb110e026c95c800f0185011602280c0801301541fa811901c200241db810880130464070879100aa01d41fc83f508120bf400080090ff6041c05d8033251a0a9c3d2889313ee48840878545191a263c31b9317190a2e7c30985e501e90026204800107ca046402a83f507f2002418880e10f2201d45a98bef2786488464c8bc1131e1c4c39d803f0fba102c0128613091e4c5c645806101b631f405a8adf002a4ad41e74061832a535c0308d368013038403a8099000200245a98bef278622ec64c8b1b1782221c01f89ff004a4c5c64540098f225fe43fd8107017600cc15d8b150a36224c11480090a8a1794309863701eb521463b40bb81be2d32052cbef076e0302051c4092fc901be0bd806e81130a5c71340858202319a02dc05b007901b63178058800700f4001808480b7000c20c4053819a029412080a0808700645a9400fa62e0342004c7fb1472086408789c90f4a1e8404494088007002403a83d30786003c0218be907ae2c5400480030c6e0bf41d980e100a6321498b8c8d0f42043c5a64053854a032c95c888122da27245a640438b8a0f0c004800307660f4c07087fb017618dc05b87a3021e037a007c0550012000c0a683b301820f0c5f7813f07ae2c6c1e982a5171e1e4418d800f253e03f2007cb1b18da326406087130c6e0bf498b8c930f4e010c60a800f0e4e09c4370978b18fa22143278629058e54b404e9794808703043e38c990c6e4a844aa8c7d0c9e033a007c05100a6196a004c0552ce60f5c20492270fa2000c0a682fd0766016c3f986f30f7e0a6c36c83151a021f04004800f07860f4c021806d1776323415e8be88087160c2bc80430d2101b6b3981f905b607dc10f869080b70f0c001865107ae5ff4204922707660f4c00f82190146323461a80cb162a31dc5c4879b0f0a0c6c20f400388121fd420080550006016c0768074800701b402a83d307ae0f0c2008409029a083c1d8837f041606540c080e1057600cc08580110006109406f80f50409000e0a6820f0762000a085cc6718ee32645f483e90dcd04265f7810788aa02ea082c0bb01820fa4047406d8b8a01d202dc14d0812016c0dd811302160f5c1e981bf032206540db810900da36dc51a80750f82176c3df809f020e0a6c0b28a3c80db01b4128814d020901b60a680e100da12b4a49870e821710243fa406d80da197c81d965f104a085a084c1f70b8a10243fa8074820f1b1c0838e4b24fa1efc195833305360f4451e4107a3fe1c92082ca350a15011602282188207116462e40a781ba029a080cc6d0ff602da07fd3f11332331a07ecb1b191614745f740938cce024a07dc55b26264c9a07cc74b122d03de1f4855d238503d6152850b007a02e41d99819250a4a3202fc42f0f7d00a61fa80170052544c0d0819307ba017c0ec83ad02764cf47838587074103ce19783ad07561c0c1588331065232fa078c3290755018e03183ac81a7034c06040eb982a0ce406040e998ee111463340e780222c52051c4c30145039608680cf819e30d2071c65106dd02363e3938c804b02340124065811a0192008c08d002100ce046803281c3023417c40cf811a033a022c08d0089037e046810481bb023408d40db811a498a06cc08d0a2d035e04692ac81ab023464040d3811a170a068c08d191103360468cac8197023464b40c9811a31ea063c08d18bd03160468b8c8187023464840c1811a327a05ec08d17a102ee0468bec816f023463540af811a304a055c08d16a102a60468cb4814f02345e540a5811a2c82051c08d17e902860468ba48137023458c4099811a0b6204bc2410f2a189a04ac1a72c260512049c5470f26011a048c3792fba067c300830680a31884028408981124c32047c08d177d022e0ca96348113090438e8795054a0ed418d88bb117249e4443889d22a64ae4c1689ed0696121c14581a880af456cba78056810f0904496889d034900761eb801c803f007c10c40838f8e124448e838681030a94040401f811a071c011808d003e2ef401e8119009b053420d401f811a1ffc5de8083011a088c3ff83d7177a0ecc0268bed003e1a4c9208e6906da0fec379808523821a3414b82da810b053420c404d811a0f0c042401f8ffe02345c68c89009a007c04687ff0d7a02141d983c116822c62042cbbd07ee00f2026c08d0ffe32243888b8d0f162ef45f687cd06360214c1e836d0c6e1d343a48c391922) (ReplayFast.packedGroup 6 0xe40158007008a1fec645404587a60112015c02b01a100de1e183f5032600da015c039000e030402f802b00c30534018405f807202ac00383030006014c00f808f262e030c94f80668007000c1fc805480bb45b4094405b812622e2029c0091649013e959803c80175fec9a696f7016a127c31487d3032a606c1308427001601dc1a8804e804301540108c15015e00d63fd800680630f5c01a402b8ff6026a004c2250786001c1f2814d2a26016c8b483c900125b642084009806200241f295130056016c8b483c900820eb438186fb0d1a36e48d886ab00ba02f405480a1019a014c3ca893280bb0fb40474031829a016c1f291690792015420b8029aa260eb415883ab066200c437d8a3505363f7c680820703aa01a48dd98510db100261f295130056053402d91690792015402083ad0e061bec3ea8db9236228d4b6c805d00be5aa47ef829b0052081c1068d01058607542dd91bb0b12002202fc6ab0d1a11a43fd8c93171e2f048d28c8a80bb2bb41f68b1a80b7064c02a4059866e0b0a009c14d0c5e02d416081350262004a02bc0c1171e2c6c4798c8a80a3008c003404f87e6075a00ed80f00390106003802b01bd00f600f8006806f03c401b4019879a0242003c0070032015201ac0410079004e1eb8012803300640659673078a4acc081400780aa032c0038c0f18ce008464c8221006a1e44070801b87a6010400d4035819600d430c854b0c764a4c409899b0f4621bc1d985f91776013c9e887ec809f0fb45a64007804200641388007190a319c110834d17d2013c5dd83f900b5013e64c87a3006a18ec065878d0cce152c0238997198e2d3201ac05518ee016401a82190196093c9ba403580aa0d3402a80190042040c01a805118ed00d663b8021006a015ca1781091932017402783e918ce038406785ef162900d6110802118ee00641eb8103032a0f2c31294eb2c6a038ca6b81db00f21be438584a90bae04c4058807f05c600c4124803480bb31dc02a899d00ae016431297cc80b30064138404f809e015202bc019020501461e986250272535a027cbbb07f2000a026c19507c1011601e87c1089600141ec4041800a106a01cc05500430ff40014019800600641fe8054803332640128be90042032c3c7802d17120edc18d8039177623d41f487a5162a25fc2a2854918ee01045a684070032606c1e340418a9231dc1eb802517d2032c1db8021223618a41e38362807300945f4802d17120c6c01080cb0f1e00e41eb8b15045200ee1f28002807317e402a402d87a6006c002804c804b0d3402a40218196185c63b861b181e0084b7080548043000c002802107a60132010c6130196185c63b833b17d232643ed80030c36303c24f805523ca098403083f918ce30d41eb851b01ee00ca00dc3d30079003e367868d2e321bcc354400b97722b7a003c00b000e18bc8ad824d07aa4e0a003d2cf000e00b48ad95150c460a6412b800b0d621134007801b0e02127c317859323c200d405984e317721cac0eb81810042064c39297ff191a02ec0198c65021100861e18efe8037001c036400f800e003c016844d0e4e156c01c4007801600b48ad92cf05321134393849b0c5e001c00d920109c24e0c3a58bb50ef2070a005c0210936456c96782990c5e04d40054021804a003c010802d22b64b3c14c86dd007301d43a480568043003c02880e900420096098915b049a0092015c3f700050086010915b259e0a6401682570056188c3ea805d0f81008601680cb004209dc1db83b915cd00868ad92cf053200b4a8a8051001e1134256862f026a016402787010166138c03d833301de008432d97ff0cb9008601081b7071e0152010cf471dc60084039402d8c5e1672007c00f0faa00b419181cc805b003c3ea854d259e456c97883590ba24784311939c801f1534007402580d6006e31781d100b1003e393915b259e113431792f1053216442e98139009e02cc2708557094212741258094801b1b3c993971d08e64c4ca8a868e8013064c0d08062800b002408c840907ca053417e800f00ea01541fa83f9021228d405d8033074e1f34153801b0b8e003408f9325256600143df809f07e203b4b7183550d621dec3c083250566009498b91ed005a0f840ed80650c2600e410485b50d5e1ccca59843104e20f8c48088fb112245b4a08803b0082033c58d8c8b09e64552020c0d70ff60e4c58a403b9322607448a8271019e49fc63e40398c26171c08489f90d5e1ccca5984310c6e09c409f83e30f4a0442016c04103fa0644236400d8232015405d83f502120a9c1fc803300ea003c00483e505fa00ec3df93170019006e3e08074801b1ac40524005801a046403a800f00aa28d414b83cf1386022405d83f502120a9c204800907f20e9c01983e5029a0bf495987c10f7e001435882b3004a4c5c8f6803b0332094c00d86ff015a1abc03280d9178e39ac68b8e5d19da58ac724401b84a647b40d1830f04121abc0dc94b301b20392006c11900aa0fe401983f502120c7c2048009074e02ec0078a3500ea0f9409e800d0f8216d43df86b11152009498b86af0076066437f8070801f046403a87c1023201d4007800908120ebc189831107ca05342158035010a01bc1ae93c106ae1efc1df801b05ae0b2c12a80330ef60c5c1938641080e04243d5807d04e2))) (q (ReplayFast.packedGroup 5 0x1e543d283e9063e001406a8667000e1c4439b80ab054e367c07f94ef117617c41cf400d8006172410c8051018a0fa400080bf0135002e01c8003063e001406a80010cce1e4c2a4800b0f4a23244b788b9132e00340558745054e331c4a685f30bee001a006c035001700e402a82210002158400d8014800700e40018032800b00e4001803300720004005800f04820034002801904e2007463680b700ba0e4a00ec039003209c4000800b001e090400282a500c20e4419a80990f2a199c3d585470096224c06040198072001400782a500c20e44005833501320c6c00087950006153c3128087110a22e44c485312696536c04e8181020a05340eb914b173e047c01084b5012d003e01c806101cd002e0168039001609c40018061001a00140008b63171e2e040628ae100b60e4a005c05100150036002855500aa606c01097d90c2606548ed848f133a09c4000843b009a001c00682210061003601c80010cee015c39b800b0ff60e4404c87cd0002020404d400b80720382002c02500720422000c003007a00ac022805f000e1fec01c800d07ae2f045c78791000a31b40058c7d0a96009c5f783b70002011c45c805327862d4a005c039000a31b45c7800d07ae001c005800f08e630ec29d82d11926117400c8bef076e11dc8904019807200643a78810801f00e45e08b8f001a001c5a980f9192600fc02a834d17dd002e006800b00a90016006800f003a00e4007800d0e52001c0028019077a5edc40883530e9d001601c85550fa62e3c5e083d717de0edc01b861301d65f64323858d1b7e14ec1688237000a445a01bc0390e26354a007c039171e003400387130f5a018c007804f007231f40108bc104e20d4c64986690f520fbc5f78027a2ce0152007c039171e009c5f780530085003601c80070e261eb40068037006a2e3c58d83bb009200241e18b5300021cec150806518fa018c9be898b110e224468882c52ee6008411c8c9306d2003a032c039078600041bd819f077a45740108271010630ea024c039006a2e3c58d803706321e4400687ad17de0124114861300c65f6402a4063807231f406d861706d209c2024c039164900de01c8032801b00e400380dd000e1fec01c8b8f16361e4418c800d00921b3cb009515001e596c45b803700c6022c02a406380722fbc06d8b25045100de01b8054809300e463687ab171e0c6458d80071926018c5f7800916a65dcc132888f114a4754046804906e1018e01c8007192610f45c7400d807231b40038c3b00ca1bcc006806280cb00e40038c3b18da03ec031cc930072014c5a9977323ae12f202fc0070072322c3fd802a808b) (q (ReplayFast.packedGroup 3 0xf0c02a804107ea064c1d6829f000a0034181800b17822a44649400b8ff6002a006c03900aa459c0084005807201541fa83c3002e064c8b38221044a1f5400280f3005e196c02c81e2801701541fa83c303260eb438183dd000219dc8b3979b0462544c02082210012089404780c501361e54120830312664224061802923621aaa001c039000a000c1be80c88007002c138800f002600e4000800d01821c64001800501b63554005805104e1003e01c800d163600e400680c107720a94000800b04e2000c18f803b073245b400380390046007c5d980e0801b00d401c800b04e2000c00680130042124c0008051018a) (ReplayFast.packedGroup 0 0x1c01c8003021200e400082250012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38152 : (runProg 6 (evenMask 217) (s38152,get4 s38152 0) p38152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [39] [48, 60] 0 1 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h92 h96 h100 h112 h120 h122 h123
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R (R Z3287 u32 32) u48 48) 64),(R Z7246 u92 92),(R u1 Z4 1)⟩,⟨Z749,(R (R Z4393 u48 48) u112 112),Z749,Z749⟩,⟨Z1592,(R (R Z5665 u48 48) u112 112),Z1592,Z1592⟩,⟨Z2323,(R Z6493 u92 92),Z2323,Z2323⟩⟩,⟨⟨(R u1 Z176 1),Z3527,Z7483,(R u1 Z176 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4933 u15 15) u87 87) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z5837,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2582,Z6732,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z389 1),Z3712,(R Z7699 u92 92),(R u1 Z389 1)⟩,⟨Z1185,Z5137,Z1185,Z1185⟩,⟨Z2008,Z6050,Z2008,Z2008⟩,⟨(R u117 Z2744 117),Z6898,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,⟨(R Z1393 u123 123),(R (R Z5383 u48 48) u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2171,Z6280,Z2171,Z2171⟩,⟨(R u121 Z2944 121),Z7079,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3359,(R Z7332 u92 92),(R u65 Z26 65)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4609,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1680,Z5699,Z1680,Z1680⟩,⟨Z2379,Z6545,Z2379,Z2379⟩⟩,⟨⟨(R Z249 u14 14),Z3570,Z7527,(R Z249 u14 14)⟩,⟨(R u53 Z1027 53),(R Z5002 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z5854,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2645,Z6757,Z2645,Z2645⟩⟩,⟨⟨Z450,Z3743,Z7748,Z450⟩,⟨(R u121 Z1265 121),Z5192,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2027,Z6110,Z2027,Z2027⟩,⟨(R u53 Z2762 53),Z6942,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z637,(R Z4052 u15 15),Z637,Z637⟩,⟨Z1474,(R Z5414 u120 120),Z1474,Z1474⟩,⟨Z2204,Z6333,Z2204,Z2204⟩,⟨(R u57 Z3010 57),Z7115,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3417,Z7415,(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,(R (R Z4663 u48 48) u112 112),Z882,Z882⟩,⟨Z1736,(R Z5749 u120 120),Z1736,Z1736⟩,⟨(R (R Z2423 u15 15) u48 48),Z6602,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨(R Z306 u15 15),Z3603,Z7595,(R Z306 u15 15)⟩,⟨Z1090,(R (R (R Z5039 u15 15) u48 48) u112 112),Z1090,Z1090⟩,⟨Z1952,Z5947,Z1952,Z1952⟩,⟨Z2679,Z6796,Z2679,Z2679⟩⟩,⟨⟨(R Z515 u15 15),Z3789,Z7827,(R Z515 u15 15)⟩,⟨Z1304,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1304,Z1304⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6174,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2819 53),(R Z6988 u92 92),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4162 u48 48) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1528 96),(R (R Z5493 u48 48) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2239 u123 123),Z6386,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z7167,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3472,(R Z7441 u92 92),(R u4 Z154 4)⟩,⟨Z917,Z4726,Z917,Z917⟩,⟨Z1788,(R (R Z5789 u48 48) u112 112),Z1788,Z1788⟩,⟨(R Z2451 u112 112),Z6666,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3649,Z7648,(R u4 Z347 4)⟩,⟨Z1123,(R (R Z5081 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1975,Z6002,Z1975,Z1975⟩,⟨(R u53 Z2722 53),Z6842,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3827,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1346,(R Z5312 u87 87),Z1346,Z1346⟩,⟨Z2136,Z6220,Z2136,Z2136⟩,⟨Z2882,Z7041,Z2882,Z2882⟩⟩,⟨⟨Z732,(R (R Z4285 u48 48) u112 112),Z732,Z732⟩,⟨(R u78 Z1545 78),(R (R Z5559 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z6450 u92 92),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7203,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,Z7262,(R u1 Z11 1)⟩,⟨Z753,Z4472,Z753,Z753⟩,⟨(R u96 Z1634 96),Z5686,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2342,(R Z6510 u92 92),Z2342,Z2342⟩⟩,⟨⟨(R u65 Z202 65),Z3534,Z7503,(R u65 Z202 65)⟩,⟨(R u4 Z986 4),(R (R Z4948 u15 15) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R (R Z5841 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2602,Z6736,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z398 1),Z3725,(R Z7708 u92 92),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),Z5148,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2012,Z6061,Z2012,Z2012⟩,⟨(R u117 Z2749 117),Z6905,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3876,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1415 u32 32),(R (R (R Z5399 u48 48) u112 112) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2180,Z6298,Z2180,Z2180⟩,⟨(R u57 Z2949 57),Z7087,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,Z7340,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R (R Z4649 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5706,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2383 78),Z6553,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R Z254 u14 14),Z3579,Z7553,(R Z254 u14 14)⟩,⟨(R u117 Z1056 117),(R Z5010 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z5860,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2660 u123 123),Z6773,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z464,Z3754,Z7783,Z464⟩,⟨(R u121 Z1274 121),(R Z5221 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2033,(R Z6126 u92 92),Z2033,Z2033⟩,⟨(R u117 Z2786 117),Z6953,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z645,(R (R (R Z4094 u15 15) u48 48) u112 112),Z645,Z645⟩,⟨Z1495,(R (R Z5447 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2215,Z6342,Z2215,Z2215⟩,⟨(R u57 Z3014 57),(R Z7123 u92 92),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3424,Z7421,(R u4 (R u1 Z91 1) 4)⟩,⟨Z891,(R (R Z4670 u48 48) u112 112),Z891,Z891⟩,⟨Z1744,Z5762,Z1744,Z1744⟩,⟨Z2439,Z6616,Z2439,Z2439⟩⟩,⟨⟨(R Z328 u87 87),Z3621,Z7602,(R Z328 u87 87)⟩,⟨Z1101,(R (R Z5047 u15 15) u120 120),Z1101,Z1101⟩,⟨Z1961,Z5964,Z1961,Z1961⟩,⟨Z2689,Z6806,Z2689,Z2689⟩⟩,⟨⟨Z529,Z3794,Z529,Z529⟩,⟨Z1311,(R Z5290 u87 87),Z1311,Z1311⟩,⟨(R u57 Z2089 57),Z6186,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2843 117),Z7002,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z693 78),Z4186,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1532 78),Z5502,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2245,(R Z6406 u92 92),Z2245,Z2245⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7177 u92 92),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3488,Z7459,(R u4 Z158 4)⟩,⟨Z940,(R Z4905 u15 15),Z940,Z940⟩,⟨Z1802,(R (R Z5799 u48 48) u112 112),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6690,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3675,Z7663,(R u68 Z361 68)⟩,⟨Z1127,Z5086,Z1127,Z1127⟩,⟨Z1982,Z6010,Z1982,Z1982⟩,⟨(R u53 Z2729 53),Z6854,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3832,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1358,(R (R Z5333 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2151,Z6238,Z2151,Z2151⟩,⟨(R u57 Z2920 57),Z7051,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z737,Z4290,Z737,Z737⟩,⟨Z1566,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1566,Z1566⟩,⟨Z2299,Z6462,Z2299,Z2299⟩,⟨Z3211,Z7219,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3335,Z7281,(R u1 Z15 1)⟩,⟨Z758,Z4511,Z758,Z758⟩,⟨(R u96 (R Z1653 u92 92) 96),(R (R Z5690 u48 48) u112 112),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2347,(R Z6520 u92 92),Z2347,Z2347⟩⟩,⟨⟨(R u65 Z212 65),Z3540,Z7508,(R u65 Z212 65)⟩,⟨(R u68 Z999 68),(R Z4960 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),(R (R Z5845 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2611 u122 122),Z6745,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z3730,(R Z7723 u92 92),(R u65 Z422 65)⟩,⟨(R u96 Z1219 96),(R (R Z5172 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2018,Z6078,Z2018,Z2018⟩,⟨(R u53 Z2754 53),Z6920,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z627 78),Z3880,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨(R Z2187 u122 122),(R Z6306 u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2953 57),Z7098,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,Z7398,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R Z4654 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R (R Z5725 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u78 Z2393 78),Z6562,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u78 Z268 78),Z3585,Z7572,(R u78 Z268 78)⟩,⟨(R u117 Z1069 117),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨Z2666,(R Z6782 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u78 Z473 78),Z3775,Z7791,(R u78 Z473 78)⟩,⟨(R u121 Z1280 121),(R Z5257 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2052 u48 48),Z6142,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2805 u120 120),Z6964,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4104 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1499,(R (R Z5474 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2220,Z6361,Z2220,Z2220⟩,⟨Z3061,Z7139,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3430,Z7428,(R u68 (R u65 Z117 65) 68)⟩,⟨Z903,Z4686,Z903,Z903⟩,⟨(R Z1761 u100 100),(R (R (R Z5770 u48 48) u112 112) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2443,Z6638,Z2443,Z2443⟩⟩,⟨⟨(R Z333 u87 87),Z3635,Z7621,(R Z333 u87 87)⟩,⟨Z1110,(R (R Z5069 u87 87) u120 120),Z1110,Z1110⟩,⟨Z1965,Z5978,Z1965,Z1965⟩,⟨Z2696,Z6822,Z2696,Z2696⟩⟩,⟨⟨Z538,Z3800,Z538,Z538⟩,⟨Z1322,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1322,Z1322⟩,⟨(R u121 Z2117 121),Z6194,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2865,Z7009,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z697 78),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1537 96),Z5508,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2271,Z6418,Z2271,Z2271⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7190,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3495,Z7465,(R u68 Z164 68)⟩,⟨(R Z964 u87 87),(R (R Z4917 u15 15) u120 120),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1813 u100 100),(R Z5813 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6713,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z3684,Z7670,(R u68 Z371 68)⟩,⟨Z1137,(R Z5111 u120 120),Z1137,Z1137⟩,⟨Z1990,Z6022,Z1990,Z1990⟩,⟨(R u53 Z2736 53),Z6872,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3839,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,Z5362,Z1367,Z1367⟩,⟨Z2158,(R Z6250 u92 92),Z2158,Z2158⟩,⟨(R u57 Z2927 57),Z7062,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z741,Z4310,Z741,Z741⟩,⟨(R (R Z1578 u15 15) u32 32),Z5572,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2308,Z6470,Z2308,Z2308⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z7227 u92 92),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7295,(R u65 Z22 65)⟩,⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z4564 u48 48) u112 112),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5694 u120 120),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2356,Z6537,Z2356,Z2356⟩⟩,⟨⟨(R u65 Z219 65),Z3550,(R Z7516 u92 92),(R u65 Z219 65)⟩,⟨(R u68 Z1012 68),(R Z4978 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2623,Z6750,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z430 65),Z3737,Z7736,(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5176 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2023,Z6090,Z2023,Z2023⟩,⟨(R u53 Z2758 53),Z6934,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3884,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1469,(R Z5408 u120 120),Z1469,Z1469⟩,⟨Z2195,Z6318,Z2195,Z2195⟩,⟨(R u57 Z3000 57),Z7110,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3390,Z7405,(R u4 (R u1 Z39 1) 4)⟩,⟨Z864,(R (R (R Z4659 u48 48) u112 112) u120 120),Z864,Z864⟩,⟨Z1726,(R (R Z5736 u48 48) u112 112),Z1726,Z1726⟩,⟨Z2412,Z6578,Z2412,Z2412⟩⟩,⟨⟨Z281,Z3593,(R Z7586 u92 92),Z281⟩,⟨Z1082,(R Z5035 u15 15),Z1082,Z1082⟩,⟨Z1945,Z5914,Z1945,Z1945⟩,⟨Z2672,Z6789,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z485 78),Z3782,Z7800,(R u78 Z485 78)⟩,⟨Z1294,(R Z5267 u87 87),Z1294,Z1294⟩,⟨Z2060,Z6154,Z2060,Z2060⟩,⟨(R u53 Z2809 53),Z6976,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4116 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1509,(R (R Z5489 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨Z3072,Z7149,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3446,(R Z7436 u92 92),(R u4 Z150 4)⟩,⟨Z913,Z4706,Z913,Z913⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨Z2447,Z6657,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z340 4),Z3642,(R Z7639 u92 92),(R u4 Z340 4)⟩,⟨Z1116,Z5077,Z1116,Z1116⟩,⟨Z1971,Z5989,Z1971,Z1971⟩,⟨(R (R Z2715 u100 100) u120 120),Z6827,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨Z544,Z3806,Z544,Z544⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5305 u87 87),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u121 Z2125 121),Z6210,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2876 64),Z7023,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4252 u87 87),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 Z1541 96),(R (R Z5535 u48 48) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6434,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u64 Z3170 64),Z7196,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3501,Z7471,(R u68 Z169 68)⟩,⟨(R Z969 u87 87),(R (R Z4926 u15 15) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1817,(R (R Z5820 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2572,(R Z6720 u92 92),Z2572,Z2572⟩⟩,⟨⟨(R u68 Z378 68),Z3696,Z7676,(R u68 Z378 68)⟩,⟨Z1154,Z5129,Z1154,Z1154⟩,⟨Z2001,Z6038,Z2001,Z2001⟩,⟨(R u117 Z2740 117),Z6889,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3859,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1389 u92 92) u123 123),Z5374,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2163,Z6262,Z2163,Z2163⟩,⟨(R u121 Z2940 121),Z7074,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z745,Z4350,Z745,Z745⟩,⟨(R u96 Z1585 96),Z5585,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2319,Z6480,Z2319,Z2319⟩,⟨(R u64 Z3265 64),Z7234,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7253,(R u1 Z5 1)⟩,⟨Z750,(R (R Z4394 u48 48) u112 112),Z750,Z750⟩,⟨Z1595,Z5671,Z1595,Z1595⟩,⟨Z2325,(R Z6494 u92 92),Z2325,Z2325⟩⟩,⟨⟨(R u1 Z180 1),Z3528,Z7484,(R u1 Z180 1)⟩,⟨(R u4 Z980 4),(R (R Z4936 u15 15) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R (R Z5838 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2585,Z6733,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z392 1),Z3713,(R Z7701 u92 92),(R u1 Z392 1)⟩,⟨Z1186,(R (R Z5141 u48 48) u112 112),Z1186,Z1186⟩,⟨Z2009,Z6053,Z2009,Z2009⟩,⟨(R u117 Z2745 117),Z6901,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨Z1396,(R (R Z5390 u48 48) u112 112),Z1396,Z1396⟩,⟨Z2173,Z6282,Z2173,Z2173⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7080,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3372,Z7336,(R u65 Z27 65)⟩,⟨(R u96 (R u78 Z796 78) 96),(R (R Z4622 u48 48) u112 112),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1689 65),(R Z5703 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2380,Z6546,Z2380,Z2380⟩⟩,⟨⟨(R Z250 u14 14),Z3574,Z7533,(R Z250 u14 14)⟩,⟨(R u53 Z1030 53),(R Z5003 u15 15),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1909 117),Z5855,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2646,Z6758,Z2646,Z2646⟩⟩,⟨⟨Z456,Z3749,Z7750,Z456⟩,⟨(R u121 Z1268 121),(R Z5207 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2028,Z6114,Z2028,Z2028⟩,⟨(R u53 Z2763 53),Z6943,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z639,(R (R Z4056 u15 15) u87 87),Z639,Z639⟩,⟨Z1476,Z5415,Z1476,Z1476⟩,⟨Z2206,Z6334,Z2206,Z2206⟩,⟨(R u57 Z3011 57),Z7116,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨Z88,Z3418,Z7417,Z88⟩,⟨Z885,(R (R Z4664 u48 48) u112 112),Z885,Z885⟩,⟨Z1737,(R (R Z5754 u48 48) u112 112),Z1737,Z1737⟩,⟨(R (R Z2425 u15 15) u48 48),Z6606,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩⟩,⟨⟨(R Z307 u15 15),Z3606,Z7598,(R Z307 u15 15)⟩,⟨Z1093,(R (R (R Z5040 u15 15) u48 48) u112 112),Z1093,Z1093⟩,⟨Z1954,Z5954,Z1954,Z1954⟩,⟨Z2680,Z6800,Z2680,Z2680⟩⟩,⟨⟨Z517,Z3791,Z7837,Z517⟩,⟨Z1305,(R Z5283 u87 87),Z1305,Z1305⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6176,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2820 53),(R Z6989 u92 92),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4164 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5494,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2240 u123 123),Z6390,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R (R Z3102 u92 92) u122 122) u123 123),Z7173,(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3473,(R Z7442 u92 92),(R u4 Z155 4)⟩,⟨Z922,Z4728,Z922,Z922⟩,⟨Z1789,(R (R Z5796 u48 48) u112 112),Z1789,Z1789⟩,⟨(R Z2452 u112 112),Z6674,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3651,Z7649,(R u4 Z351 4)⟩,⟨Z1124,Z5082,Z1124,Z1124⟩,⟨Z1976,Z6005,Z1976,Z1976⟩,⟨(R u53 Z2724 53),Z6845,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3828,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1347,(R (R Z5320 u48 48) u112 112),Z1347,Z1347⟩,⟨Z2143,Z6222,Z2143,Z2143⟩,⟨(R u57 Z2916 57),(R Z7042 u92 92),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z733,(R (R Z4286 u48 48) u112 112),Z733,Z733⟩,⟨(R u78 Z1546 78),Z5564,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2295,Z6453,Z2295,Z2295⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7204 u92 92),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,Z7266,(R u1 Z12 1)⟩,⟨Z754,(R (R Z4486 u48 48) u112 112),Z754,Z754⟩,⟨(R u96 Z1635 96),(R (R Z5687 u48 48) u112 112),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2344,(R Z6512 u92 92),Z2344,Z2344⟩⟩,⟨⟨(R u65 Z206 65),Z3536,Z7504,(R u65 Z206 65)⟩,⟨(R u4 Z987 4),(R Z4950 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R (R Z5842 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2607 u122 122),(R Z6737 u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z3726,(R Z7719 u92 92),(R u65 Z415 65)⟩,⟨Z1205,(R (R Z5150 u48 48) u112 112),Z1205,Z1205⟩,⟨Z2013,Z6062,Z2013,Z2013⟩,⟨(R u117 Z2751 117),Z6910,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3877,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1418,(R (R Z5400 u48 48) u112 112),Z1418,Z1418⟩,⟨(R Z2183 u122 122),Z6301,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2950 57),Z7089,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,Z7341,(R u65 Z31 65)⟩,⟨Z833,(R (R Z4650 u48 48) u112 112),Z833,Z833⟩,⟨(R u65 Z1700 65),Z5707,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2384 78),Z6554,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u78 Z262 78),Z3581,Z7554,(R u78 Z262 78)⟩,⟨(R u117 Z1058 117),(R Z5011 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),Z5861,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2661 u123 123),Z6779,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z465 u14 14),Z3756,Z7785,(R Z465 u14 14)⟩,⟨(R u121 Z1276 121),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2034,Z6129,Z2034,Z2034⟩,⟨(R u117 Z2787 117),Z6956,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z651,(R (R (R Z4095 u15 15) u48 48) u112 112),Z651,Z651⟩,⟨Z1496,Z5449,Z1496,Z1496⟩,⟨Z2216,Z6350,Z2216,Z2216⟩,⟨(R u57 Z3015 57),(R Z7124 u92 92),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3425,(R Z7423 u92 92),(R u4 (R u1 Z92 1) 4)⟩,⟨Z895,(R (R Z4671 u48 48) u112 112),Z895,Z895⟩,⟨Z1746,(R Z5764 u120 120),Z1746,Z1746⟩,⟨Z2440,Z6618,Z2440,Z2440⟩⟩,⟨⟨Z329,Z3629,Z7612,Z329⟩,⟨Z1103,(R Z5049 u15 15),Z1103,Z1103⟩,⟨Z1962,Z5966,Z1962,Z1962⟩,⟨Z2690,Z6815,Z2690,Z2690⟩⟩,⟨⟨Z531,Z3795,Z531,Z531⟩,⟨Z1313,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1313,Z1313⟩,⟨(R u57 Z2095 57),Z6188,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2844 117),Z7003,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z694 78),Z4188,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1533,(R Z5504 u120 120),Z1533,Z1533⟩,⟨(R Z2264 u48 48),Z6409,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7182,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3489,Z7461,(R u68 Z160 68)⟩,⟨Z941,(R Z4907 u15 15),Z941,Z941⟩,⟨Z1803,(R (R Z5800 u48 48) u112 112),Z1803,Z1803⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6692,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z3677,Z7664,(R u68 Z365 68)⟩,⟨Z1128,Z5087,Z1128,Z1128⟩,⟨Z1984,Z6014,Z1984,Z1984⟩,⟨(R u53 Z2731 53),Z6859,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3833,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1359,(R Z5336 u120 120),Z1359,Z1359⟩,⟨Z2154,Z6242,Z2154,Z2154⟩,⟨(R u57 Z2921 57),Z7053,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z738,Z4292,Z738,Z738⟩,⟨Z1568,(R (R Z5569 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2300,Z6466,Z2300,Z2300⟩,⟨(R u64 Z3221 64),Z7220,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,Z7288,(R u1 Z18 1)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4526 u48 48) u112 112),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z5691 u48 48) u112 112),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨Z2348,(R Z6522 u92 92),Z2348,Z2348⟩⟩,⟨⟨(R u65 Z213 65),Z3542,Z7510,(R u65 Z213 65)⟩,⟨(R u68 Z1002 68),(R Z4968 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),(R (R Z5846 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2613,Z6746,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z424 65),Z3732,(R Z7727 u92 92),(R u65 Z424 65)⟩,⟨(R u96 Z1222 96),(R (R Z5173 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2020,Z6082,Z2020,Z2020⟩,⟨(R u53 Z2755 53),Z6926,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3881,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1448,(R Z5404 u120 120),Z1448,Z1448⟩,⟨(R Z2188 u122 122),Z6309,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2954 57),Z7101,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3385,Z7399,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z849 65),(R (R Z4656 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,(R (R Z5732 u48 48) u112 112),Z1720,Z1720⟩,⟨(R u78 Z2394 78),Z6570,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u78 Z269 78),Z3586,Z7574,(R u78 Z269 78)⟩,⟨(R Z1070 u87 87),(R (R Z5025 u15 15) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1939,Z5867,Z1939,Z1939⟩,⟨Z2667,Z6785,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z478 78),Z3776,Z7792,(R u78 Z478 78)⟩,⟨Z1282,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1282,Z1282⟩,⟨Z2053,Z6146,Z2053,Z2053⟩,⟨Z2806,Z6967,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4106 u15 15) u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1500,Z5479,Z1500,Z1500⟩,⟨Z2222,Z6362,Z2222,Z2222⟩,⟨(R u64 Z3069 64),Z7141,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3441,Z7430,(R u68 (R u65 Z118 65) 68)⟩,⟨Z905,Z4690,Z905,Z905⟩,⟨(R Z1762 u100 100),(R (R Z5771 u48 48) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2444,Z6642,Z2444,Z2444⟩⟩,⟨⟨Z334,Z3637,(R Z7635 u92 92),Z334⟩,⟨Z1113,(R Z5072 u87 87),Z1113,Z1113⟩,⟨Z1966,Z5982,Z1966,Z1966⟩,⟨Z2701,Z6823,Z2701,Z2701⟩⟩,⟨⟨Z540,Z3801,Z540,Z540⟩,⟨Z1331,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1331,Z1331⟩,⟨(R u121 Z2119 121),Z6202,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z2868 64),Z7010,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4228 u48 48) u87 87) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5525 u48 48) u112 112),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2272,Z6422,Z2272,Z2272⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7191 u92 92),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3496,Z7466,(R u68 Z165 68)⟩,⟨(R Z966 u87 87),(R Z4919 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1814 u100 100),(R (R Z5817 u48 48) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6714,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3689,Z7671,(R u68 Z372 68)⟩,⟨Z1146,Z5114,Z1146,Z1146⟩,⟨Z1992,Z6030,Z1992,Z1992⟩,⟨(R u117 Z2737 117),Z6878,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3840,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1378,(R (R Z5366 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2160,Z6253,Z2160,Z2160⟩,⟨(R u57 Z2928 57),Z7069,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z742,(R (R Z4342 u48 48) u112 112),Z742,Z742⟩,⟨(R u96 Z1580 96),Z5576,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2310,Z6471,Z2310,Z2310⟩,⟨(R (R Z3259 u123 123) u128 128),Z7230,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R Z7296 u92 92),(R u65 Z23 65)⟩,⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z4594 u48 48) u112 112),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z5695,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2365,Z6538,Z2365,Z2365⟩⟩,⟨⟨Z225,Z3563,Z7522,Z225⟩,⟨(R u68 Z1015 68),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R (R Z5850 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2634,Z6752,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z431 65),Z3738,Z7737,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5177 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,Z6094,Z2024,Z2024⟩,⟨(R u53 Z2759 53),(R Z6935 u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3885,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1471,Z5409,Z1471,Z1471⟩,⟨Z2196,Z6322,Z2196,Z2196⟩,⟨(R u57 Z3001 57),Z7111,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3412,Z7408,(R u68 (R u65 Z62 65) 68)⟩,⟨Z873,(R (R (R Z4660 u48 48) u112 112) u120 120),Z873,Z873⟩,⟨Z1729,(R (R Z5737 u48 48) u112 112),Z1729,Z1729⟩,⟨Z2413,Z6579,Z2413,Z2413⟩⟩,⟨⟨(R Z302 u15 15),Z3594,Z7588,(R Z302 u15 15)⟩,⟨Z1084,(R (R (R Z5036 u15 15) u48 48) u112 112),Z1084,Z1084⟩,⟨Z1948,Z5923,Z1948,Z1948⟩,⟨Z2673,Z6790,Z2673,Z2673⟩⟩,⟨⟨Z490,Z3784,Z7805,Z490⟩,⟨Z1299,(R (R (R Z5270 u48 48) u87 87) u112 112),Z1299,Z1299⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6158,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2810 53),Z6978,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z686 78),Z4126,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1518,(R (R (R Z5490 u48 48) u112 112) u120 120),Z1518,Z1518⟩,⟨Z2233,Z6378,Z2233,Z2233⟩,⟨Z3076,Z7159,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3469,(R Z7437 u92 92),(R u4 Z151 4)⟩,⟨Z914,Z4708,Z914,Z914⟩,⟨Z1770,Z5782,Z1770,Z1770⟩,⟨(R Z2448 u112 112),Z6658,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3644,(R Z7640 u92 92),(R u4 Z341 4)⟩,⟨Z1118,Z5078,Z1118,Z1118⟩,⟨Z1972,Z5990,Z1972,Z1972⟩,⟨(R Z2716 u100 100),(R Z6833 u92 92),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨Z545,Z3808,Z545,Z545⟩,⟨(R Z1339 u122 122),(R Z5306 u87 87),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2126 121),Z6211,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z2877 64),Z7025,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4254,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5536,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6436,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨(R u64 Z3174 64),Z7198,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3503,Z7475,(R u68 Z171 68)⟩,⟨Z970,(R (R Z4928 u15 15) u87 87),Z970,Z970⟩,⟨(R u4 Z1822 4),(R (R Z5821 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2573,Z6721,Z2573,Z2573⟩⟩,⟨⟨(R u68 Z379 68),Z3707,Z7682,(R u68 Z379 68)⟩,⟨Z1155,(R (R Z5131 u48 48) u112 112),Z1155,Z1155⟩,⟨Z2004,Z6042,Z2004,Z2004⟩,⟨(R u117 Z2741 117),Z6893,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3861,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z5375 u48 48) u112 112),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2164,Z6266,Z2164,Z2164⟩,⟨(R u121 Z2941 121),Z7075,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z746,Z4352,Z746,Z746⟩,⟨(R u96 Z1586 96),Z5586,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2320,Z6482,Z2320,Z2320⟩,⟨(R u64 Z3266 64),Z7236,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z7255,(R u1 Z8 1)⟩,⟨Z751,(R (R Z4396 u48 48) u112 112),Z751,Z751⟩,⟨Z1598,(R (R Z5673 u48 48) u112 112),Z1598,Z1598⟩,⟨Z2334,(R Z6502 u92 92),Z2334,Z2334⟩⟩,⟨⟨(R u1 Z181 1),Z3530,Z7492,(R u1 Z181 1)⟩,⟨(R u4 Z982 4),(R Z4938 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2598,Z6734,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z395 1),Z3719,(R Z7702 u92 92),(R u1 Z395 1)⟩,⟨Z1189,Z5142,Z1189,Z1189⟩,⟨Z2010,Z6054,Z2010,Z2010⟩,⟨(R u117 Z2747 117),Z6902,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z619,Z3874,Z619,Z619⟩,⟨Z1398,(R (R Z5397 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2175,Z6286,Z2175,Z2175⟩,⟨(R u57 Z2947 57),(R Z7084 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z7337,(R u65 Z28 65)⟩,⟨(R u96 (R u78 Z798 78) 96),(R (R Z4624 u48 48) u112 112),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1692 65),(R Z5704 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2381 78),Z6549,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z251,Z3575,Z7535,Z251⟩,⟨(R u53 Z1032 53),(R (R (R Z5005 u15 15) u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),Z5856,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2649,Z6761,Z2649,Z2649⟩⟩,⟨⟨(R Z461 u14 14),Z3750,Z7763,(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),(R (R (R Z5215 u48 48) u87 87) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2029,Z6118,Z2029,Z2029⟩,⟨(R u117 Z2784 117),Z6944,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z641,(R Z4060 u15 15),Z641,Z641⟩,⟨Z1485,Z5417,Z1485,Z1485⟩,⟨Z2207,Z6336,Z2207,Z2207⟩,⟨(R u57 Z3012 57),(R Z7120 u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3420,Z7419,(R u4 (R u1 Z89 1) 4)⟩,⟨Z887,(R (R Z4666 u48 48) u112 112),Z887,Z887⟩,⟨Z1738,Z5755,Z1738,Z1738⟩,⟨(R (R Z2426 u15 15) u48 48),Z6610,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨Z316,Z3613,Z7599,Z316⟩,⟨Z1098,(R (R (R Z5041 u15 15) u48 48) u112 112),Z1098,Z1098⟩,⟨Z1955,Z5958,Z1955,Z1955⟩,⟨Z2681,Z6802,Z2681,Z2681⟩⟩,⟨⟨(R Z518 u15 15),Z3792,Z7838,(R Z518 u15 15)⟩,⟨Z1308,(R Z5284 u87 87),Z1308,Z1308⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R u53 Z2821 53),Z6997,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z691 78),Z4182,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1530 96),Z5496,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2241 u123 123),Z6394,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3105,Z7174,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3475,Z7454,(R u4 Z156 4)⟩,⟨Z935,Z4730,Z935,Z935⟩,⟨Z1790,(R (R Z5797 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2507,Z6682,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z352 4),Z3671,Z7656,(R u4 Z352 4)⟩,⟨Z1125,Z5083,Z1125,Z1125⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R u53 Z2725 53),Z6850,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3829,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1348,Z5329,Z1348,Z1348⟩,⟨Z2147,Z6226,Z2147,Z2147⟩,⟨(R u57 Z2917 57),Z7046,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z735,(R (R Z4287 u48 48) u112 112),Z735,Z735⟩,⟨Z1553,(R (R Z5566 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2296,Z6454,Z2296,Z2296⟩,⟨(R Z3208 u128 128),Z7209,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3327,Z7272,(R u1 Z13 1)⟩,⟨Z755,(R (R Z4488 u48 48) u112 112),Z755,Z755⟩,⟨(R u96 Z1640 96),(R (R Z5688 u48 48) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2345,(R Z6514 u92 92),Z2345,Z2345⟩⟩,⟨⟨(R u65 Z207 65),Z3538,Z7505,(R u65 Z207 65)⟩,⟨(R u4 Z989 4),(R Z4951 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2608 u122 122),Z6740,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z3727,(R Z7720 u92 92),(R u65 Z418 65)⟩,⟨(R Z1207 u32 32),(R (R Z5158 u48 48) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2014,Z6070,Z2014,Z2014⟩,⟨(R u117 Z2752 117),Z6911,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3878,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1419 u32 32),(R (R Z5401 u48 48) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2185 u122 122),Z6302,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2951 57),Z7091,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,Z7384,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z4652 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5710 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2391,Z6557,Z2391,Z2391⟩⟩,⟨⟨(R u78 Z263 78),Z3582,Z7561,(R u78 Z263 78)⟩,⟨(R u117 Z1059 117),(R (R (R Z5014 u15 15) u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z5862,Z1924,Z1924⟩,⟨(R Z2663 u123 123),Z6780,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z466 u14 14),Z3757,Z7787,(R Z466 u14 14)⟩,⟨(R u121 Z1277 121),(R Z5234 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2036,Z6130,Z2036,Z2036⟩,⟨(R u117 Z2788 117),Z6959,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4096 u15 15) u48 48) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1497,Z5468,Z1497,Z1497⟩,⟨Z2217,Z6354,Z2217,Z2217⟩,⟨Z3052,(R Z7126 u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3427,Z7426,(R u68 (R u65 Z115 65) 68)⟩,⟨Z897,(R (R Z4672 u48 48) u112 112),Z897,Z897⟩,⟨Z1755,(R (R Z5768 u48 48) u112 112),Z1755,Z1755⟩,⟨Z2441,Z6622,Z2441,Z2441⟩⟩,⟨⟨(R Z330 u87 87),Z3632,Z7619,(R Z330 u87 87)⟩,⟨Z1105,(R (R Z5052 u15 15) u120 120),Z1105,Z1105⟩,⟨Z1963,Z5970,Z1963,Z1963⟩,⟨Z2691,(R Z6818 u92 92),Z2691,Z2691⟩⟩,⟨⟨Z532,Z3797,Z532,Z532⟩,⟨Z1319,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z1319,Z1319⟩,⟨(R u121 Z2112 121),(R Z6190 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2846 117),Z7005,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4192 u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1534 78),(R Z5505 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2266,Z6410,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7188,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3491,Z7462,(R u68 Z161 68)⟩,⟨Z942,(R Z4911 u15 15),Z942,Z942⟩,⟨Z1805,(R (R Z5801 u48 48) u112 112),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6694,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3682,Z7667,(R u68 Z366 68)⟩,⟨Z1134,(R (R Z5095 u48 48) u112 112),Z1134,Z1134⟩,⟨Z1985,Z6016,Z1985,Z1985⟩,⟨(R u53 Z2732 53),Z6865,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3835,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,Z5339,Z1363,Z1363⟩,⟨Z2156,Z6246,Z2156,Z2156⟩,⟨(R u57 Z2922 57),Z7056,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z739,Z4294,Z739,Z739⟩,⟨Z1571,(R (R Z5570 u48 48) u112 112),Z1571,Z1571⟩,⟨Z2302,Z6468,Z2302,Z2302⟩,⟨Z3237,Z7221,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,Z7293,(R u65 Z20 65)⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4528 u48 48) u112 112),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R Z5692 u48 48) u112 112),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2353,(R Z6526 u92 92),Z2353,Z2353⟩⟩,⟨⟨(R u65 Z214 65),Z3546,(R Z7512 u92 92),(R u65 Z214 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2621,Z6748,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z427 65),Z3733,(R Z7728 u92 92),(R u65 Z427 65)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R (R Z5174 u48 48) u112 112) u120 120),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2021,Z6086,Z2021,Z2021⟩,⟨(R u53 Z2756 53),Z6932,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3882,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1450,Z5405,Z1450,Z1450⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z7105,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3386,(R Z7400 u92 92),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z851 65),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1723,Z1723⟩,⟨(R Z2395 u112 112),Z6574,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3589,Z7576,(R u78 Z274 78)⟩,⟨Z1076,(R Z5028 u15 15),Z1076,Z1076⟩,⟨Z1942,Z5868,Z1942,Z1942⟩,⟨Z2668,Z6786,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z479 78),Z3778,Z7794,(R u78 Z479 78)⟩,⟨Z1288,(R Z5263 u87 87),Z1288,Z1288⟩,⟨(R Z2055 u48 48),Z6148,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2807 53),(R Z6971 u92 92),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4108 u15 15) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1505,(R (R Z5481 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨(R u64 Z3070 64),Z7145,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3443,Z7431,(R u4 Z144 4)⟩,⟨Z908,(R Z4694 u120 120),Z908,Z908⟩,⟨Z1763,(R (R Z5772 u48 48) u112 112),Z1763,Z1763⟩,⟨Z2445,Z6646,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z335 4),Z3639,(R Z7636 u92 92),(R u4 Z335 4)⟩,⟨Z1114,Z5073,Z1114,Z1114⟩,⟨Z1968,Z5984,Z1968,Z1968⟩,⟨Z2707,Z6825,Z2707,Z2707⟩⟩,⟨⟨Z541,Z3803,Z541,Z541⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5298 u87 87),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u121 Z2121 121),Z6206,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2872,Z7013,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z699 78),(R Z4248 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 Z1539 96),Z5530,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2278,Z6426,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7194,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3498,Z7468,(R u68 Z166 68)⟩,⟨Z967,(R (R Z4923 u15 15) u87 87),Z967,Z967⟩,⟨(R Z1815 u100 100),(R (R Z5818 u48 48) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6716,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3690,Z7674,(R u68 Z373 68)⟩,⟨Z1151,Z5127,Z1151,Z1151⟩,⟨Z1995,Z6034,Z1995,Z1995⟩,⟨(R u117 Z2738 117),Z6885,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3841,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1379,Z5368,Z1379,Z1379⟩,⟨Z2161,Z6254,Z2161,Z2161⟩,⟨(R u57 Z2929 57),Z7070,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z743,(R (R Z4344 u48 48) u112 112),Z743,Z743⟩,⟨(R u96 Z1582 96),(R Z5582 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2316,Z6474,Z2316,Z2316⟩,⟨(R (R Z3260 u123 123) u128 128),Z7231,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,Z7301,(R u65 Z24 65)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4596 u48 48) u112 112),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨(R (R Z2370 u14 14) u48 48),Z6541,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨Z228,Z3566,Z7523,Z228⟩,⟨(R Z1018 u92 92),(R Z5000 u15 15),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u117 Z1903 117),(R (R Z5851 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,(R Z6753 u92 92),Z2635,Z2635⟩⟩,⟨⟨Z436,Z3739,Z7744,Z436⟩,⟨(R u57 Z1244 57),Z5186,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2025,Z6102,Z2025,Z2025⟩,⟨(R u53 Z2760 53),Z6937,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3886,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1472,Z5411,Z1472,Z1472⟩,⟨Z2197,Z6326,Z2197,Z2197⟩,⟨(R u57 Z3002 57),Z7112,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3413,Z7411,(R u68 (R u65 Z63 65) 68)⟩,⟨Z877,(R (R Z4661 u48 48) u112 112),Z877,Z877⟩,⟨Z1734,Z5741,Z1734,Z1734⟩,⟨Z2415,Z6581,Z2415,Z2415⟩⟩,⟨⟨(R Z303 u15 15),Z3595,Z7593,(R Z303 u15 15)⟩,⟨Z1087,(R (R (R Z5037 u15 15) u48 48) u112 112),Z1087,Z1087⟩,⟨Z1949,Z5930,Z1949,Z1949⟩,⟨Z2677,Z6791,Z2677,Z2677⟩⟩,⟨⟨Z493,Z3786,Z7819,Z493⟩,⟨Z1300,(R Z5275 u87 87),Z1300,Z1300⟩,⟨(R (R Z2078 u100 100) u112 112),Z6162,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u53 Z2817 53),Z6980,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z687 78),Z4127,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5491 u48 48) u112 112),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2236 u123 123),Z6380,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7160,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3470,(R Z7438 u92 92),(R u4 Z152 4)⟩,⟨Z915,(R Z4714 u120 120),Z915,Z915⟩,⟨Z1782,(R Z5785 u120 120),Z1782,Z1782⟩,⟨(R Z2449 u112 112),Z6660,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3645,(R Z7641 u92 92),(R u4 Z345 4)⟩,⟨Z1119,Z5079,Z1119,Z1119⟩,⟨Z1973,Z5994,Z1973,Z1973⟩,⟨(R (R Z2717 u100 100) u120 120),(R Z6835 u92 92),(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨Z546,Z3823,Z546,Z546⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5309 u87 87) u120 120),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u121 Z2128 121),Z6214,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2878,Z7031,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z703 78),Z4256,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1543 78),(R (R Z5544 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2292 u100 100),Z6438,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3183,Z7199,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3505,Z7476,(R (R u68 Z174 68) u100 100)⟩,⟨(R u4 Z973 4),(R (R (R (R Z4930 u15 15) u48 48) u87 87) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R (R Z5822 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2576,Z6725,Z2576,Z2576⟩⟩,⟨⟨Z384,Z3708,Z7683,Z384⟩,⟨Z1182,Z5133,Z1182,Z1182⟩,⟨Z2005,Z6044,Z2005,Z2005⟩,⟨(R u117 Z2742 117),Z6894,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3862,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5376,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2166,Z6270,Z2166,Z2166⟩,⟨(R u121 Z2942 121),Z7076,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z747,(R Z4354 u120 120),Z747,Z747⟩,⟨(R u96 Z1589 96),(R (R Z5656 u48 48) u112 112),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2321,Z6484,Z2321,Z2321⟩,⟨(R u64 Z3269 64),(R Z7242 u92 92),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,Z7259,(R u1 Z9 1)⟩,⟨Z752,(R Z4406 u120 120),Z752,Z752⟩,⟨(R Z1605 u87 87),(R (R Z5680 u48 48) u112 112),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2336,(R Z6506 u92 92),Z2336,Z2336⟩⟩,⟨⟨(R u1 Z186 1),Z3531,Z7502,(R u1 Z186 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4945 u15 15) u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R (R Z5840 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2599,Z6735,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z396 1),Z3721,(R Z7707 u92 92),(R u1 Z396 1)⟩,⟨Z1198,Z5143,Z1198,Z1198⟩,⟨Z2011,(R Z6058 u92 92),Z2011,Z2011⟩,⟨(R u117 Z2748 117),Z6904,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3875,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1410,(R (R Z5398 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2177,Z6294,Z2177,Z2177⟩,⟨(R u57 Z2948 57),Z7085,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,Z7339,(R u65 Z29 65)⟩,⟨Z811,(R Z4634 u120 120),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5705,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2382,Z6550,Z2382,Z2382⟩⟩,⟨⟨(R Z253 u14 14),Z3577,Z7536,(R Z253 u14 14)⟩,⟨(R u53 Z1038 53),(R (R Z5008 u15 15) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R Z5859 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2658,Z6767,Z2658,Z2658⟩⟩,⟨⟨(R Z462 u14 14),Z3753,Z7778,(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5217 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R u117 Z2785 117),Z6947,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z644,(R Z4064 u15 15),Z644,Z644⟩,⟨Z1487,(R (R Z5424 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2210,Z6338,Z2210,Z2210⟩,⟨(R u57 Z3013 57),(R Z7122 u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3422,Z7420,(R u4 (R u1 Z90 1) 4)⟩,⟨Z888,(R (R Z4668 u48 48) u112 112),Z888,Z888⟩,⟨Z1743,(R (R Z5761 u48 48) u112 112),Z1743,Z1743⟩,⟨Z2438,Z6614,Z2438,Z2438⟩⟩,⟨⟨Z322,Z3620,Z7601,Z322⟩,⟨Z1100,(R Z5042 u15 15),Z1100,Z1100⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨Z2683,Z6803,Z2683,Z2683⟩⟩,⟨⟨Z526,Z3793,Z526,Z526⟩,⟨Z1310,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1310,Z1310⟩,⟨(R u57 Z2086 57),Z6182,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2822 53),Z6998,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z692 78),Z4184,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1531,Z5500,Z1531,Z1531⟩,⟨Z2242,Z6402,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7176,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3477,Z7455,(R u4 Z157 4)⟩,⟨Z938,Z4731,Z938,Z938⟩,⟨Z1791,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1791,Z1791⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6689,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3674,Z7661,(R u4 Z353 4)⟩,⟨Z1126,(R Z5084 u120 120),Z1126,Z1126⟩,⟨Z1981,Z6008,Z1981,Z1981⟩,⟨(R u53 Z2728 53),Z6852,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3830,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1349,Z5330,Z1349,Z1349⟩,⟨Z2149,Z6234,Z2149,Z2149⟩,⟨(R u57 Z2918 57),Z7047,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z736,(R (R Z4288 u48 48) u112 112),Z736,Z736⟩,⟨Z1564,(R (R Z5567 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2297,Z6461,Z2297,Z2297⟩,⟨(R Z3209 u122 122),Z7211,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3331,Z7279,(R u1 Z14 1)⟩,⟨Z756,Z4509,Z756,Z756⟩,⟨(R u96 Z1646 96),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2346,(R Z6518 u92 92),Z2346,Z2346⟩⟩,⟨⟨(R u65 Z208 65),Z3539,Z7506,(R u65 Z208 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4959 u15 15) u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,(R (R Z5844 u48 48) u112 112),Z1871,Z1871⟩,⟨(R Z2610 u122 122),Z6742,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z3729,(R Z7721 u92 92),(R u65 Z421 65)⟩,⟨(R Z1208 u32 32),(R (R Z5165 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2016,Z6074,Z2016,Z2016⟩,⟨Z2753,Z6917,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z626 78),Z3879,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1420 u32 32),(R (R Z5402 u48 48) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2186 u122 122),Z6304,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2952 57),Z7095,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,Z7386,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R (R Z4653 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R (R Z5718 u48 48) u112 112),Z1706,Z1706⟩,⟨(R u78 Z2392 78),Z6561,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z264,Z3583,(R Z7567 u92 92),Z264⟩,⟨(R u117 Z1067 117),(R Z5015 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,(R Z5865 u120 120),Z1935,Z1935⟩,⟨(R Z2665 u123 123),Z6781,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u78 Z472 78),Z3763,Z7789,(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2042,Z6138,Z2042,Z2042⟩,⟨(R u117 Z2789 117),Z6962,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4100 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1498,Z5472,Z1498,Z1498⟩,⟨Z2219,(R Z6358 u92 92),Z2219,Z2219⟩,⟨Z3060,Z7131,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3428,Z7427,(R u68 (R u65 Z116 65) 68)⟩,⟨Z901,Z4674,Z901,Z901⟩,⟨(R Z1760 u100 100),(R (R Z5769 u48 48) u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2442,Z6630,Z2442,Z2442⟩⟩,⟨⟨(R Z332 u87 87),Z3633,Z7620,(R Z332 u87 87)⟩,⟨Z1108,(R (R (R Z5066 u48 48) u87 87) u112 112),Z1108,Z1108⟩,⟨Z1964,Z5974,Z1964,Z1964⟩,⟨Z2694,Z6821,Z2694,Z2694⟩⟩,⟨⟨Z535,Z3799,Z535,Z535⟩,⟨Z1320,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1320,Z1320⟩,⟨(R u121 Z2115 121),Z6193,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2857 u87 87) u120 120),Z7007,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4196 u87 87),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1536 78),Z5507,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2267 u48 48),Z6414,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7189,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3493,Z7464,(R u68 Z162 68)⟩,⟨Z958,(R (R (R Z4914 u15 15) u48 48) u112 112),Z958,Z958⟩,⟨Z1808,Z5802,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6702,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z3683,Z7669,(R u68 Z367 68)⟩,⟨Z1135,(R (R Z5108 u48 48) u112 112),Z1135,Z1135⟩,⟨Z1986,Z6018,Z1986,Z1986⟩,⟨(R u53 Z2735 53),Z6870,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3837,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R (R Z5356 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2157,Z6248,Z2157,Z2157⟩,⟨(R u57 Z2926 57),Z7061,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z740,Z4308,Z740,Z740⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5571 u48 48) u112 112),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2304,Z6469,Z2304,Z2304⟩,⟨Z3257,Z7222,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7294,(R u65 Z21 65)⟩,⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4563 u48 48) u112 112),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5693,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2354,Z6533,Z2354,Z2354⟩⟩,⟨⟨(R u65 Z218 65),Z3548,(R Z7514 u92 92),(R u65 Z218 65)⟩,⟨(R u68 Z1008 68),(R Z4977 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1887 53),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2622,Z6749,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z428 65),Z3735,Z7735,(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5175 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2022,Z6088,Z2022,Z2022⟩,⟨(R u53 Z2757 53),Z6933,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3883,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1453,Z5407,Z1453,Z1453⟩,⟨Z2194,Z6314,Z2194,Z2194⟩,⟨(R u57 Z2956 57),(R Z7107 u92 92),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3388,Z7404,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z854 65),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R (R Z5735 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2401,Z6577,Z2401,Z2401⟩⟩,⟨⟨Z277,Z3591,(R Z7582 u92 92),Z277⟩,⟨Z1079,(R (R (R Z5029 u15 15) u48 48) u112 112),Z1079,Z1079⟩,⟨Z1943,(R Z5871 u120 120),Z1943,Z1943⟩,⟨Z2671,Z6787,Z2671,Z2671⟩⟩,⟨⟨Z482,Z3780,Z7797,Z482⟩,⟨Z1291,(R Z5266 u87 87),Z1291,Z1291⟩,⟨(R Z2056 u48 48),Z6150,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2808 53),Z6975,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4112 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1507,(R (R Z5488 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2228,Z6370,Z2228,Z2228⟩,⟨(R u64 Z3071 64),Z7148,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3445,Z7432,(R u4 Z148 4)⟩,⟨Z911,Z4704,Z911,Z911⟩,⟨(R Z1764 u100 100),(R (R Z5773 u48 48) u112 112),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2446,Z6654,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z339 4),Z3641,(R Z7637 u92 92),(R u4 Z339 4)⟩,⟨Z1115,Z5076,Z1115,Z1115⟩,⟨Z1969,(R Z5986 u92 92),Z1969,Z1969⟩,⟨(R (R Z2713 u100 100) u120 120),Z6826,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z543,Z3805,Z543,Z543⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5302 u87 87),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u121 Z2123 121),Z6209,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2873 64),Z7018,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4251 u87 87),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5531,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2284,Z6430,Z2284,Z2284⟩,⟨Z3158,Z7195,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3500,Z7470,(R u68 Z168 68)⟩,⟨(R Z968 u87 87),(R (R Z4925 u15 15) u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1816 u100 100),(R (R (R Z5819 u48 48) u112 112) u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2560,Z6719,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z377 68),Z3692,Z7675,(R u68 Z377 68)⟩,⟨Z1153,Z5128,Z1153,Z1153⟩,⟨Z1998,Z6036,Z1998,Z1998⟩,⟨(R u117 Z2739 117),Z6886,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3854,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1381,Z5371,Z1381,Z1381⟩,⟨Z2162,Z6258,Z2162,Z2162⟩,⟨(R u121 Z2939 121),(R Z7071 u92 92),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z744,Z4346,Z744,Z744⟩,⟨(R u96 Z1583 96),(R Z5583 u120 120),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2318,Z6478,Z2318,Z2318⟩,⟨(R Z3263 u123 123),Z7232,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,Z7310,(R u65 Z25 65)⟩,⟨(R u78 Z786 78),(R Z4606 u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u1 Z1663 1),(R Z5698 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6542,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨Z244,Z3568,Z7525,Z244⟩,⟨Z1023,(R Z5001 u15 15),Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R (R Z5852 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2639,Z6756,Z2639,Z2639⟩⟩,⟨⟨Z440,Z3741,Z7746,Z440⟩,⟨(R u57 Z1248 57),(R Z5189 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2026,Z6106,Z2026,Z2026⟩,⟨(R u53 Z2761 53),Z6940,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3891,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1473,(R Z5412 u120 120),Z1473,Z1473⟩,⟨Z2198,Z6330,Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z7114,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3415,(R Z7412 u92 92),(R u68 (R u65 Z64 65) 68)⟩,⟨Z879,(R (R Z4662 u48 48) u112 112),Z879,Z879⟩,⟨Z1735,Z5745,Z1735,Z1735⟩,⟨Z2418,Z6594,Z2418,Z2418⟩⟩,⟨⟨Z304,Z3596,Z7594,Z304⟩,⟨Z1088,(R (R (R (R Z5038 u15 15) u48 48) u112 112) u120 120),Z1088,Z1088⟩,⟨Z1951,Z5931,Z1951,Z1951⟩,⟨Z2678,Z6794,Z2678,Z2678⟩⟩,⟨⟨(R Z514 u15 15),Z3787,Z7821,(R Z514 u15 15)⟩,⟨Z1302,(R Z5276 u87 87),Z1302,Z1302⟩,⟨(R (R Z2079 u100 100) u120 120),Z6170,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u53 Z2818 53),(R Z6986 u92 92),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z688 78),Z4128,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1527 96),(R (R Z5492 u48 48) u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2238 u123 123),Z6382,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z7161,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3471,(R Z7440 u92 92),(R u4 Z153 4)⟩,⟨Z916,(R Z4719 u120 120),Z916,Z916⟩,⟨Z1787,Z5788,Z1787,Z1787⟩,⟨(R Z2450 u112 112),Z6662,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3647,Z7646,(R u4 Z346 4)⟩,⟨Z1121,Z5080,Z1121,Z1121⟩,⟨Z1974,Z5998,Z1974,Z1974⟩,⟨(R (R Z2718 u100 100) u120 120),(R Z6836 u92 92),(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3826,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1341,(R Z5311 u87 87),Z1341,Z1341⟩,⟨Z2131,Z6218,Z2131,Z2131⟩,⟨(R u64 Z2879 64),Z7038,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4276,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1544,(R (R Z5552 u48 48) u112 112),Z1544,Z1544⟩,⟨(R (R Z2293 u100 100) u112 112),Z6442,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7200,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3506,Z7477,Z175⟩,⟨(R u4 Z976 4),(R (R Z4932 u15 15) u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z5823,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2581,Z6731,Z2581,Z2581⟩⟩,⟨⟨Z387,Z3710,(R Z7691 u92 92),Z387⟩,⟨Z1183,Z5136,Z1183,Z1183⟩,⟨Z2007,Z6046,Z2007,Z2007⟩,⟨(R u117 Z2743 117),Z6895,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z595 u92 92),Z3866,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1392 u92 92) u123 123),Z5380,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2167,Z6278,Z2167,Z2167⟩,⟨(R u121 Z2943 121),Z7078,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z748,Z4368,Z748,Z748⟩,⟨Z1591,Z5663,Z1591,Z1591⟩,⟨Z2322,Z6486,Z2322,Z2322⟩,⟨(R u64 Z3275 64),(R Z7244 u92 92),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38152 ok38152)
