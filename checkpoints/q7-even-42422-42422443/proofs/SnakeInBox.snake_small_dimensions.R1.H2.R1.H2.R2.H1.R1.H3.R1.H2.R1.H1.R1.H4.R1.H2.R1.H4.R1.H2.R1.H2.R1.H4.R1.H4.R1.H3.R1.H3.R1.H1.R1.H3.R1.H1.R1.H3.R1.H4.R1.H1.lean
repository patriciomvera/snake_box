import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s39752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 7010510433512864399392) (lf 90117)) (node (lf 3288670247) (lf 14362001436) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 9150566958536455831630) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 6789077436038792790028) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 3457381) (lf 7969840207837843128358) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 119858310889516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 1022407284762116108) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 990873291411587086) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 138547391594524) (lf 972885277557784644) (lf 10403094675)) (node (lf 134153036562580) (lf 8855464071760653877294) (lf 134153036562580) (lf 134153036562580)) (node (lf 14832853147) (lf 1022424877887946778) (lf 14832853147) (lf 14832853147)) (node (lf 141303956185273) (lf 720657309608706068) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537319477269) (lf 963883579015348302) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325179) (lf 125358687682646) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 1044959920468590648) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211529) (lf 891795194960723990) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3162439) (lf 7305757417884556427296) (lf 1138823)) (node (lf 12416589993) (lf 1144026463994478620) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 1135026961187029076) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 7010483400919983849484) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 3441009) (lf 8560136023695180660784) (lf 1155085)) (node (lf 97318524477583) (lf 1144008871808499756) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788950) (lf 1022401787338113038) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131093) (lf 7969714093854136991758) (lf 8121131093) (lf 8121131093))) (node (node (lf 1252047977019793414) (lf 1026916379263352839) (lf 140753058463824) (lf 1252047977019793414)) (node (lf 1515577) (lf 138550948364346) (lf 1515577) (lf 1515577)) (node (lf 1794255) (lf 1022425977802244128) (lf 1794255) (lf 1794255)) (node (lf 2056379) (lf 846758099175309332) (lf 2056379) (lf 2056379))) (node (node (lf 12819062927) (lf 1026938371710943318) (lf 12819062927) (lf 12819062927)) (node (lf 8338874188302428700867) (lf 16643981408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751488355205487591464) (lf 124809335308356) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195157) (lf 738675006653104154) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1613957) (lf 3342673) (lf 990900780410650656) (lf 1613957)) (node (lf 12550758539) (lf 117654187327516) (lf 12550758539) (lf 12550758539)) (node (lf 990904631520952460) (lf 1080981565830070358) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 7969786150348663422988) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593089371192508422) (lf 3391869) (lf 1153049059767681072) (lf 9961593089371192508422)) (node (lf 62125695688749) (lf 9297996778346138517550) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577650839) (lf 1022407285298987028) (lf 16577650839) (lf 16577650839)) (node (lf 7986798679) (lf 8560136005003482988558) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 14362386518) (lf 5972959257) (lf 5972959257)) (node (lf 33539064422427) (lf 113263388508236) (lf 33539064422427) (lf 33539064422427)) (node (lf 1859779) (lf 124809335046180) (lf 1859779) (lf 1859779)) (node (lf 9445872513900345000124) (lf 1153040261795479572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1335331) (lf 1035953267547095140) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 139654620758136) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052578913616040) (lf 124809335472216) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211553) (lf 990893083426488346) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 1153018272636338212) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 1117018059967332380) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 1080990361923141728) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347121) (lf 990896381021896716) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5435957261) (lf 112155286536199) (lf 990900782289698876) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 9150512897748741242926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103972048137830297449857048) (lf 1022413882503069718) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496543863466033208) (lf 7969669061156398088212) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10404368996933625331722) (lf 16107044871) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 68723570860061) (lf 126457662455886) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074083391570215076) (lf 1130506872374657072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304359002361) (lf 990882088041611286) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8412490009117514285188) (lf 927837185984806940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093574) (lf 1135019264605683788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 639588118269378572) (lf 1958115) (lf 1958115)) (node (lf 3440941) (lf 7969885237237047148570) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155655) (lf 3277117) (lf 6936768493214165762080) (lf 155655)) (node (lf 3825541157) (lf 15435874332) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 9150611994532729618510) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 6493947545257412608012) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812062219) (lf 3424615) (lf 140748629082150) (lf 1812062219)) (node (lf 34637904994343) (lf 131952938975276) (lf 34637904994343) (lf 34637904994343)) (node (lf 981902380672499858) (lf 1022420478901846028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056437) (lf 1153003977508569102) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 94566926155820) (lf 8560262135479863541828) (lf 14161240211)) (node (lf 12819308695) (lf 9298239972726016966702) (lf 12819308695) (lf 12819308695)) (node (lf 9224362949183415074970) (lf 124809334964250) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445854497302812360888) (lf 1153009475469443092) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805797015) (lf 117653516222471) (lf 10805797015) (lf 10805797015)) (node (lf 1564847) (lf 138552827412566) (lf 1564847) (lf 1564847)) (node (lf 62129454243913) (lf 124807186874428) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326217) (lf 120956346040342) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3375437) (lf 8560136014899087638560) (lf 1597579)) (node (lf 3154485291) (lf 1026933971449659420) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 138546787385428) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 8560009903114404757516) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 882802289357127728) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 8855419034664868462636) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441748119) (lf 1022420479036063758) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980582645) (lf 7969741115451901263886) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237139) (lf 12482723847) (lf 140753059414120) (lf 1237139)) (node (lf 1405189058262794264) (lf 8855355991966666555450) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2089175) (lf 138003474546720) (lf 2089175) (lf 2089175)) (node (lf 1711436586065756220) (lf 1153024868632461332) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1237135) (lf 1035947769988956250) (lf 1237135) (lf 1237135)) (node (lf 55531042086981) (lf 131956697071716) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803303) (lf 124807857963078) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326229) (lf 747682205907861530) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3473749) (lf 1044923081460154400) (lf 581639)) (node (lf 26941055131661) (lf 1144031961552699420) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097415308) (lf 9150666042126304673878) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762097385646) (lf 7010591487311040937996) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13892722831) (lf 3506557) (lf 120958627741752) (lf 13892722831)) (node (lf 91882494582086001678942224) (lf 117659421818926) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 1022420479438716948) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040055) (lf 1153025967741452302) (lf 2040055) (lf 2040055))) (node (node (lf 12416393367) (lf 786437) (lf 12416393367) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 13690994764) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 64328208785445) (lf 1022413883576811558) (lf 64328208785445) (lf 64328208785445)) (node (lf 1720444884832141422) (lf 7010456384819777716246) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11476983971) (lf 1135032459349426276) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 963882476215369804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 127558584336488) (lf 909411) (lf 909411)) (node (lf 3326241) (lf 846761397710192666) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384583) (lf 3490139) (lf 1153024869706203172) (lf 1384583)) (node (lf 130304007577765) (lf 1117024657037197340) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 1144046255204073568) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587504) (lf 990900779068473356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9731956877) (lf 5637373959) (lf 1044938474622943292) (lf 9731956877)) (node (lf 3959840803) (lf 1035923578652622894) (lf 3959840803) (lf 3959840803)) (node (lf 119311374549144) (lf 1022425977131155478) (lf 119311374549144) (lf 119311374549144)) (node (lf 141303956299993) (lf 6789095454835348815892) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12550627467) (lf 16912523388) (lf 12550627467) (lf 12550627467)) (node (lf 12685107373) (lf 139651802185806) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 124809335144496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1157564759124410608) (lf 6936768487716607623190) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 88859811084653856798556166) (lf 1026916379263352860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 9150621000632472748108) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 5903624713299868942348) (lf 1859787) (lf 1859787)) (node (lf 3211569) (lf 140747823775770) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 990888685782564896) (lf 548875)) (node (lf 7046897705) (lf 17046683676) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 9298276019115222040654) (lf 6107521091) (lf 6107521091)) (node (lf 16175177901) (lf 693631313797922828) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 3359083) (lf 990893084902883376) (lf 11476770955)) (node (lf 34637770711055) (lf 7896125292435443646508) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544182333624451366932) (lf 1022435872064864268) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023635) (lf 693632413309550606) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 1080958476085460999) (lf 990910678565584966) (lf 10182728842672787832836)) (node (lf 16577405079) (lf 12482936890) (lf 16577405079) (lf 16577405079)) (node (lf 16913244378) (lf 140754333941786) (lf 16913244378) (lf 16913244378)) (node (lf 9445854496202495295672) (lf 792714903646765076) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12819112087) (lf 126452763508820) (lf 12819112087) (lf 12819112087)) (node (lf 4765294659) (lf 126458467762266) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 1044959920737026108) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326221) (lf 6493974574551758274586) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 990896382364074016) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 1144027563506122780) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386380) (lf 1117018059967332436) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735087) (lf 990882087370522636) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835723) (lf 3408249) (lf 1153030368069730352) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 9298276000423524368428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804250415303) (lf 1022435872199081998) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072821) (lf 792711605111881742) (lf 2072821) (lf 2072821))) (node (node (lf 1677910037) (lf 13825064965) (lf 1677910037) (lf 1677910037)) (node (lf 16711622825) (lf 9298086856935755857978) (lf 16711622825) (lf 16711622825)) (node (lf 193520556769360) (lf 1022408385884373028) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304224719037) (lf 990899680093700116) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 125353386082400) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 131956831289446) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 1044959921408114758) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277079) (lf 792718202181648410) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3424599) (lf 1153040262600785952) (lf 1630343)) (node (lf 33538124849165) (lf 125351037239324) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758551566) (lf 1026940568519573594) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 1153022669072302092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 1044956072177893432) (lf 7600842263877932630150)) (node (lf 97318524526761) (lf 126455514972206) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769431) (lf 1022435872601735188) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 140747018469390) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 15301640197) (lf 14563877013) (lf 14563877013)) (node (lf 1126004373065261226) (lf 136353133035596) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 107598678076771388835266596) (lf 1022425978204897318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 14093884496544902529086) (lf 990876590483390486) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274378863047984037892) (lf 1135039056419192944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 1117004865827668044) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 5460875833932270125068) (lf 811051) (lf 811051)) (node (lf 3260709) (lf 1153024869035114522) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384581) (lf 3408225) (lf 1044956070835716132) (lf 1384581)) (node (lf 103915460010125) (lf 8412499018511429255212) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 9372026979807314968678) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974965) (lf 990910674673270796) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 125353386082332) (lf 1044956072446328892) (lf 11879456909)) (node (lf 16443220153) (lf 8855401021365870575662) (lf 16443220153) (lf 16443220153)) (node (lf 136354006106264) (lf 138003474464790) (lf 136354006106264) (lf 136354006106264)) (node (lf 136905775325369) (lf 990876590349172756) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 981886983751221386) (lf 17046683655) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138551150198956) (lf 15301640276) (lf 138551150198956) (lf 138551150198956)) (node (lf 135805324288167) (lf 140754334122032) (lf 135805324288167) (lf 135805324288167)) (node (lf 141304291852528) (lf 990893083158052886) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 15503532199) (lf 12482723868) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 113256140800078) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 6789068428839538032652) (lf 1663147) (lf 1663147)) (node (lf 3211577) (lf 1044956070164627482) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 990893083829141536) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1026932871938015260) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 1035945568885194836) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 6125039685380314759180) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 3539307) (lf 7305757426680649449520) (lf 13624270987)) (node (lf 97318524510375) (lf 9150512896649229615148) (lf 97318524510375) (lf 97318524510375)) (node (lf 12544308436063486509076) (lf 140752723214348) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1126035163149254866) (lf 6493974567954688507918) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 83572884127876) (lf 11678031918) (lf 1044953867785797712) (lf 83572884127876)) (node (lf 135252682408102) (lf 125356808634426) (lf 135252682408102) (lf 135252682408102)) (node (lf 14698602703) (lf 1022418281220735008) (lf 14698602703) (lf 14698602703)) (node (lf 1007675) (lf 6936804515414115024916) (lf 1007675) (lf 1007675))) (node (node (lf 1564833) (lf 136347495596039) (lf 1564833) (lf 1564833)) (node (lf 14161584323) (lf 139652607492186) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642313) (lf 124807321092158) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260687) (lf 7969714100451206758426) (lf 3260687) (lf 3260687)))) (node (node (node (lf 565253) (lf 3178833) (lf 990899680899006496) (lf 565253)) (node (lf 11745452195) (lf 126450682986524) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 1117024657037197396) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 990883186882166796) (lf 16175194319) (lf 16175194319))) (node (node (lf 918828891447050372) (lf 3506553) (lf 990910677089189936) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 7896044228741662457902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134423) (lf 140754333843470) (lf 14430134423) (lf 14430134423)) (node (lf 8121147495) (lf 990893082621181966) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797333) (lf 1089620) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 9150548933142830039098) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 1022424878559035428) (lf 827491) (lf 827491)) (node (lf 139104664395965) (lf 120956211822612) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625756950164750401552) (lf 131948912312327) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026930679425286276) (lf 136355548954736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063144) (lf 15235514448) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244315) (lf 6936804518712649908250) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335889) (lf 3211609) (lf 8560036937906308562980) (lf 335889)) (node (lf 97318390292645) (lf 138546787385372) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893165199) (lf 9298194960918998990938) (lf 13893165199) (lf 13893165199)) (node (lf 141303419363561) (lf 990895281510252556) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473615) (lf 229381) (lf 990896384243122236) (lf 3288473615)) (node (lf 132503030833321) (lf 139649654702126) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769369) (lf 140752723279892) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528440164409) (lf 1153049057485979662) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1269787) (lf 15435874309) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 117661569302606) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074085041039229124) (lf 1044959919260631078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358887615) (lf 7305631311597431685142) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15369281699) (lf 94564442800156) (lf 15369281699) (lf 15369281699)) (node (lf 127008023109831) (lf 8855401037858544992332) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 6493893502061884063756) (lf 1941731) (lf 1941731)) (node (lf 3227943) (lf 1153025968546758682) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646737) (lf 3514795) (lf 990888686185218086) (lf 1646737)) (node (lf 6936768500368374268044) (lf 112161729380396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 1022395190134030348) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 140752253452300) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 131950455947292) (lf 120959030394942) (lf 1543675923)) (node (lf 12684927125) (lf 8486484154289517969454) (lf 12684927125) (lf 12684927125)) (node (lf 1558312547386998810) (lf 1022408385213284378) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 136905641238745) (lf 6493974571253223391252) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15944730714125) (lf 1035940073407561804) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432213954964701230) (lf 16912449620) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 9076870068535266394310) (lf 124806918438968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3416479) (lf 990895282181341206) (lf 3416479) (lf 3416479))) (node (node (lf 15503581351) (lf 1144016568389681180) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 8486466157483194499150) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 7969660049559096819724) (lf 8389533805) (lf 8389533805)) (node (lf 3326265) (lf 7969732118148251156512) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 747685504442744864) (lf 155653)) (node (lf 3825541159) (lf 14630469660) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 1026933971449806926) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 7010438364923710062604) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 3506533) (lf 1153024869840420902) (lf 1138699)) (node (lf 8707709976289488437388) (lf 11543511084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 1022408384273760268) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 1153002877996924942) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 139646903238684) (lf 120959433048132) (lf 14161191059)) (node (lf 134152767963284) (lf 9150611976940543574062) (lf 134152767963284) (lf 134152767963284)) (node (lf 14698569931) (lf 1022425977399590938) (lf 14698569931) (lf 14698569931)) (node (lf 141303956054201) (lf 7969714097152671875092) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537319477261) (lf 1026933973664432206) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325103) (lf 126458199326806) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 140752723574840) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227913) (lf 7969885235038023893014) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3211591) (lf 846764696245076000) (lf 1204359)) (node (lf 15637815465) (lf 113255335444508) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 125351037239380) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 720652911562194956) (lf 8523751535) (lf 8523751535))) (node (node (lf 24740957888523) (lf 3457393) (lf 1153024870511509552) (lf 24740957888523)) (node (lf 131403519221927) (lf 9150548925446248644652) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511405016791359471638) (lf 1022405085873045518) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566565) (lf 990879888481452046) (lf 8389566565) (lf 8389566565))) (node (node (lf 1252047976952643590) (lf 1116988373152940039) (lf 1044956074325377112) (lf 1252047976952643590)) (node (lf 171527639466008) (lf 139650460008506) (lf 171527639466008) (lf 171527639466008)) (node (lf 2089179) (lf 124805307826208) (lf 2089179) (lf 2089179)) (node (lf 2072701) (lf 7969840197942238478356) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 1035945570965700694) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 16912449632) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 138003474841668) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227925) (lf 7969732114849716273178) (lf 3227925) (lf 3227925)))) (node (node (node (lf 122887) (lf 3375445) (lf 1153030366995988512) (lf 122887)) (node (lf 6862972516324592599178) (lf 1026938369496236060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 1135024762163822678) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718415) (lf 990888684440387596) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593105863934074886) (lf 3416479) (lf 846777890384609336) (lf 9961593105863934074886)) (node (lf 62125695672361) (lf 112161863598126) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804116066455) (lf 1022408384810631188) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114800375) (lf 1153024868229808142) (lf 17114800375) (lf 17114800375))) (node (node (lf 5973155865) (lf 14630469637) (lf 5973155865) (lf 5973155865)) (node (lf 34638576115755) (lf 13690896460) (lf 34638576115755) (lf 34638576115755)) (node (lf 1859747) (lf 138003474579492) (lf 1859747) (lf 1859747)) (node (lf 9445872513899808129212) (lf 1044956069761974292) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2617548835) (lf 1117018059967332357) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 139654889193596) (lf 56630687899719) (lf 56630687899719)) (node (lf 909421) (lf 138003475005528) (lf 909421) (lf 909421)) (node (lf 3244321) (lf 1153022670011826202) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1106053) (lf 3391835) (lf 990893084097576996) (lf 1106053)) (node (lf 103915460059277) (lf 1144039658134208540) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192783) (lf 1117019159478976608) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314353) (lf 1153025967607234572) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288604689) (lf 113258757996572) (lf 1153030368875036732) (lf 3288604689)) (node (lf 1080961229026328720) (lf 9298086850338686091310) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762043081) (lf 1022418280549646358) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643491687329514818043960) (lf 990874391325884436) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10404369013426299748362) (lf 16107233392) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 68723570745373) (lf 131955220676686) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 1022424879364341808) (lf 1892455) (lf 1892455)) (node (lf 141304359002353) (lf 1153011674626949142) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1368103) (lf 963865983540641820) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 8486529206778466173004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056431) (lf 7969633027961332547596) (lf 2056431) (lf 2056431)) (node (lf 3457325) (lf 990900780007997466) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3309885) (lf 7010555469509138186272) (lf 548871)) (node (lf 7046766629) (lf 16107044892) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 9150621001731984375886) (lf 5302231115) (lf 5302231115)) (node (lf 16175177957) (lf 6789095450437302304780) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033385995) (lf 3457383) (lf 990910676418101286) (lf 5033385995)) (node (lf 26941189316623) (lf 136350985551916) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972369477) (lf 1022424876948422668) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007267) (lf 6493947546356924235790) (lf 2007267) (lf 2007267))) (node (node (lf 945840594210685075) (lf 94563637493767) (lf 1153040265016705092) (lf 945840594210685075)) (node (lf 16577454265) (lf 9298276001523035996206) (lf 16577454265) (lf 16577454265)) (node (lf 139103053766861) (lf 138003474497562) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445854497302812229816) (lf 7231862348601457147924) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819112091) (lf 6443139077) (lf 12819112091) (lf 12819112091)) (node (lf 17114325167) (lf 139652339056726) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 1022435875286089788) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195149) (lf 140747555340310) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3391821) (lf 1153024869437767712) (lf 1335443)) (node (lf 3959791659) (lf 1035941170838618140) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 139646433230932) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 1153009474932572172) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 7969876242132420296752) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 1135001672419639340) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564384967) (lf 1022424877082640398) (lf 14564384967) (lf 14564384967)) (node (lf 16712114405) (lf 990883187016384526) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 12483354682) (lf 14429642899) (lf 14429642899)) (node (lf 1515689) (lf 927843784262795322) (lf 1515689) (lf 1515689)) (node (lf 2089167) (lf 1044959918857977888) (lf 2089167) (lf 2089167)) (node (lf 1711436586065690684) (lf 7969849205141493235732) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1564823) (lf 1135026961791287386) (lf 1564823) (lf 1564823)) (node (lf 97926090784102505085681668) (lf 136354743648356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404873) (lf 1022435875957178438) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162391) (lf 7969741122048971030554) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1171591) (lf 3490133) (lf 140748226428960) (lf 1171591)) (node (lf 33538393350181) (lf 1026940568519524380) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 9298239994716249522262) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 828739302619283468) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3359103) (lf 140749837041720) (lf 11745222795)) (node (lf 11216124826914795126800) (lf 119858445107246) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882133) (lf 1022424877485293588) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 1153029266276384782) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 1089632) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 125358016593996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280644) (lf 1022418281623388198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14093884496544902529086) (lf 7305604289999667413014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1017906985415508131) (lf 1080990361923141637) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 98531217821732469624815622) (lf 112156629172300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 17181728988) (lf 909387) (lf 909387)) (node (lf 3178789) (lf 7969840201240773361690) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646727) (lf 3539291) (lf 882795692287361060) (lf 1646727)) (node (lf 103915728511117) (lf 1144046255204073500) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192721) (lf 9371981942711529554020) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837104) (lf 972854491232206860) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715087) (lf 117656804573212) (lf 140750105477180) (lf 10805715087)) (node (lf 3959840787) (lf 1080959575597416494) (lf 3959840787) (lf 3959840787)) (node (lf 136354006220952) (lf 124804636737558) (lf 136354006220952) (lf 136354006220952)) (node (lf 141303956299961) (lf 6936669407425293664276) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14698373275) (lf 16912539772) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 14362001492) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563297027211302) (lf 138003474677808) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 1157564759124410608) (lf 1153018271696814102) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 10847144904496058220550) (lf 1035923578652311580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 9371981929517390020684) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 6051198665889813790732) (lf 1859755) (lf 1859755)) (node (lf 3244337) (lf 990910675612794906) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 1153018272367902752) (lf 286739)) (node (lf 11342766245) (lf 927853678659469340) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 981902372551442516) (lf 6107521035) (lf 6107521035)) (node (lf 16980484325) (lf 7969687071156861091852) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3391851) (lf 1153022671488221232) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 9150503889449974857772) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308436063486623764) (lf 124809334849548) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 7969687072256372719630) (lf 2056419) (lf 2056419))) (node (node (lf 83418980732527781374738436) (lf 1116987274514333740) (lf 140752253927494) (lf 83418980732527781374738436)) (node (lf 16577454247) (lf 117660227125306) (lf 16577454247) (lf 16577454247)) (node (lf 138553297944780) (lf 1022407286104293408) (lf 138553297944780) (lf 138553297944780)) (node (lf 1024123) (lf 7969786154746709934100) (lf 1024123) (lf 1024123))) (node (node (lf 1319063) (lf 126450682986503) (lf 1319063) (lf 1319063)) (node (lf 5570601027) (lf 131956025983066) (lf 5570601027) (lf 5570601027)) (node (lf 62129454227497) (lf 140752723607612) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162383) (lf 6789122479731647971354) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106501) (lf 3408207) (lf 8560145022098342395936) (lf 106501)) (node (lf 11611234467) (lf 117653516222492) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 1080990361923141716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449731119) (lf 1153011673955860492) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552868493) (lf 3424633) (lf 120958090870832) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 102266258800686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 124809334865934) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 7969786151448175050766) (lf 2007269) (lf 2007269))) (node (node (lf 2214797335) (lf 13825515598) (lf 2214797335) (lf 2214797335)) (node (lf 16711622809) (lf 102261024522298) (lf 16711622809) (lf 16711622809)) (node (lf 193520556769312) (lf 1022413883442593828) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304224653533) (lf 1153029266679037972) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53328528777241) (lf 126450683084807) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840344261) (lf 136354877866086) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803273) (lf 140752723689542) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293463) (lf 7969786158045244817434) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204807) (lf 3473751) (lf 1044956070567280672) (lf 204807)) (node (lf 90673421238059478307651620) (lf 126450683084828) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 1135026961187078234) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510992464) (lf 7010609501709550452748) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 3473791) (lf 140752253812792) (lf 1187857)) (node (lf 97318524526737) (lf 131953073193006) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332287348761) (lf 124809334915092) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023655) (lf 990910674807488526) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 15301910628) (lf 12416458905) (lf 12416458905)) (node (lf 1126004373065261210) (lf 138552156323916) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 130307766132901) (lf 124805710479398) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249067255) (lf 6789122477532624715798) (lf 17249067255) (lf 17249067255))) (node (node (lf 10773348921001831055364) (lf 1135043453861691397) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393151171) (lf 8043744298613848326220) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 5534662810227242549260) (lf 614443) (lf 614443)) (node (lf 3326245) (lf 855768596964950042) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1646725) (lf 3440993) (lf 140752253648932) (lf 1646725)) (node (lf 130304812884133) (lf 102266124582956) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553901350691461164236816) (lf 9298276032309361573990) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958563) (lf 8560262104693537964044) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 126452763508764) (lf 140752253845564) (lf 11879587985)) (node (lf 12416491669) (lf 9150548926545760272430) (lf 12416491669) (lf 12416491669)) (node (lf 1794139) (lf 1044959918186889238) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 8559982885914686996500) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143888236565) (lf 17046757502) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 15435874388) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 1022420481854636088) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304157634800) (lf 8560117995003019984918) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 11745419427) (lf 927843783054671900) (lf 11745419427) (lf 11745419427)) (node (lf 7047028805) (lf 1080977167783460942) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 6936642381429482881036) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3227961) (lf 140752253567002) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1153022670414479392) (lf 1138821)) (node (lf 11879653541) (lf 1035940071326973980) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1080981565829988436) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 6493974566855176880140) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 3285391) (lf 846773492338098224) (lf 11476885643)) (node (lf 105015240155307) (lf 9371873825534146887724) (lf 105015240155307) (lf 105015240155307)) (node (lf 1761367) (lf 140754333827084) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 6936696425724523053070) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 11677319175) (lf 140751984590928) (lf 1237015)) (node (lf 135252682408086) (lf 126456320278586) (lf 135252682408086) (lf 135252682408086)) (node (lf 17114554583) (lf 1022420480244023328) (lf 17114554583) (lf 17114554583)) (node (lf 2072827) (lf 990893083023835156) (lf 2072827) (lf 2072827))) (node (node (lf 10403111055) (lf 138547391594580) (lf 10403111055) (lf 10403111055)) (node (lf 13624729795) (lf 15301640288) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 1022425980218163268) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293455) (lf 990879889286758426) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155205) (lf 3211601) (lf 1153029267484344352) (lf 1155205)) (node (lf 12550791339) (lf 131948912214044) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 1144046255204073556) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 6789194529629104635916) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828891648401540) (lf 3187075) (lf 1153040263674527792) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 8412553062806469427246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 1022399588717477908) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 1153022669206519822) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410069) (lf 688135) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399019) (lf 9298122885732774887482) (lf 34638710399019) (lf 34638710399019)) (node (lf 843875) (lf 1022425978070679588) (lf 843875) (lf 843875)) (node (lf 139104127525053) (lf 140747421122580) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1297089471455625232) (lf 136347495694343) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878448541828) (lf 138554572243056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855486620552901755048) (lf 16846127184) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277083) (lf 7010591495007622332442) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335897) (lf 3227993) (lf 6936768495413189017636) (lf 335897)) (node (lf 103915728511147) (lf 139646433230876) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714383) (lf 9298239996915272777818) (lf 16040714383) (lf 16040714383)) (node (lf 132507192074417) (lf 1153024868095590412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957263) (lf 1089564) (lf 1153025970828460092) (lf 5435957263)) (node (lf 132503030833297) (lf 8412634127599762243630) (lf 132503030833297) (lf 132503030833297)) (node (lf 103971162662587912732344344) (lf 1022401787874983958) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66527500640313) (lf 5903633724897170210836) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738724379) (lf 15436128358) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 119860592590926) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229092) (lf 140752723427366) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249067199) (lf 7969714098252183502870) (lf 17249067199) (lf 17249067199))) (node (node (lf 11611218085) (lf 1080958476085461020) (lf 11611218085) (lf 11611218085)) (node (lf 7896134315035445444742) (lf 9150548943038434689100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056429) (lf 6789041407241773760524) (lf 2056429) (lf 2056429)) (node (lf 3260711) (lf 7969876230037792391194) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384601) (lf 3375461) (lf 1153018272770555942) (lf 1384601)) (node (lf 8707709976289488486564) (lf 113261241024556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 1022398488668962828) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1153049057351761932) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 136348368306204) (lf 990910678028714046) (lf 1812111379)) (node (lf 16443023509) (lf 1035923578652721198) (lf 16443023509) (lf 16443023509)) (node (lf 12765696388194831515674) (lf 1022413882771505178) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905641238713) (lf 6936696429023057936404) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025429) (lf 1135019265209892940) (lf 33537051025429) (lf 33537051025429)) (node (lf 174830805049390) (lf 17046683732) (lf 174830805049390) (lf 174830805049390)) (node (lf 9076870068535266394278) (lf 1022435875017654328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 1153024868766679062) (lf 3514795) (lf 3514795))) (node (node (lf 8486285992611741450374) (lf 13690830876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 8855401038958056620110) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 990873291277369356) (lf 7584194637) (lf 7584194637)) (node (lf 3359035) (lf 990882088712699936) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3195197) (lf 7969741125347505913888) (lf 548869)) (node (lf 7046766631) (lf 786460) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 1080977167783559246) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 990874390789013516) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 3359079) (lf 990896382766727206) (lf 1006739467)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1022413881831981068) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 5682272792713718054926) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 11543814188) (lf 1044942872669454404) (lf 10403111059)) (node (lf 134153036398740) (lf 9150620984139798331438) (lf 134153036398740) (lf 134153036398740)) (node (lf 14698569883) (lf 124804905173018) (lf 14698569883) (lf 14698569883)) (node (lf 136904835801273) (lf 990879888884105236) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537050976269) (lf 1035941172919189582) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551866543) (lf 131955757547606) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273498665) (lf 1022424880169648188) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260681) (lf 990900779739562006) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3260743) (lf 7969840204539308245024) (lf 1204363)) (node (lf 15637881001) (lf 963883575726948380) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 126450683084884) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 7969714092754625363980) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217805837) (lf 3482023) (lf 990896383437815856) (lf 42334217805837)) (node (lf 105015240155279) (lf 9298122878036193493036) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419007622332438) (lf 1022407284896333838) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 1153009475066789902) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 12482723845) (lf 140752254074968) (lf 10268893331)) (node (lf 1405189058262794264) (lf 7600977394952135344186) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17114521807) (lf 1022435873407041568) (lf 17114521807) (lf 17114521807)) (node (lf 1711436586065756268) (lf 990895282047123476) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1564827) (lf 1135024762768031830) (lf 1564827) (lf 1564827)) (node (lf 55531042021443) (lf 17046683744) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789404901) (lf 1044959921273897028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277077) (lf 990882088310046746) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3391829) (lf 972865486348484640) (lf 188423)) (node (lf 1417261) (lf 1035945568885194780) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 9150611998930776129622) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 1153018271025725452) (lf 17114718383) (lf 17114718383))) (node (node (lf 96216999387275) (lf 3441021) (lf 7969840217733447778360) (lf 96216999387275)) (node (lf 62125695672337) (lf 113261375242286) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076770979996205891734) (lf 1022413882368851988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 7969849201842958352398) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 14630821978) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 117661435084876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 1044959919126413348) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 140752253517844) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532131) (lf 1117018060839911524) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 7896134317226884448332) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 1044959922616074328) (lf 893003) (lf 893003)) (node (lf 3277089) (lf 7010609509406131847194) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3440987) (lf 7969840206738331500580) (lf 1187975)) (node (lf 103915728511141) (lf 1080990361923141660) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192781) (lf 1135033558256894048) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837160) (lf 990899679556829196) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5436088337) (lf 5637373957) (lf 972880879511273532) (lf 5436088337)) (node (lf 1080961229026295952) (lf 963865983540953134) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136903762043033) (lf 1022420479572934678) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496542763149099064) (lf 5903651739295679725588) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550627475) (lf 16644087928) (lf 12550627475) (lf 12550627475)) (node (lf 1423171021246398492) (lf 136353267253326) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 57731273252903) (lf 124806381568048) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304358969585) (lf 7305658333195195957270) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 56628003282983) (lf 981880382318559260) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 8855464088253328293964) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 990869992742436876) (lf 1958091) (lf 1958091)) (node (lf 3457327) (lf 972862187813601306) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3162431) (lf 792721500716531744) (lf 155659)) (node (lf 3825606697) (lf 16643981340) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 9298239990318203011150) (lf 6107537483) (lf 6107537483)) (node (lf 16980517101) (lf 6936669403027247153164) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 3309929) (lf 140752253665318) (lf 9597722763)) (node (lf 34637904994319) (lf 138550008840236) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972254741) (lf 1022425976460066828) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 6789095451536813932558) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 981879285692973100) (lf 140752253911108) (lf 1220629)) (node (lf 12416508055) (lf 112162668904506) (lf 12416508055) (lf 12416508055)) (node (lf 138553297944780) (lf 1044959918455324698) (lf 138553297944780) (lf 138553297944780)) (node (lf 9187586568371679461560) (lf 6936723450620822208532) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1319067) (lf 6443139079) (lf 1319067) (lf 1319067)) (node (lf 2089151) (lf 14630518874) (lf 2089151) (lf 2089151)) (node (lf 66527500754985) (lf 124809335242812) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244301) (lf 1153040261929697302) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3457357) (lf 7305766425083811184672) (lf 1597587)) (node (lf 3959808043) (lf 1080977167783411740) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386436) (lf 1035953265466703956) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927727) (lf 7305649320498383061004) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 8560172052492199690288) (lf 81000834017453136398098436)) (node (lf 105015105872015) (lf 8855464070661142249516) (lf 105015105872015) (lf 105015105872015)) (node (lf 16577667287) (lf 1022425976594284558) (lf 16577667287) (lf 16577667287)) (node (lf 2040053) (lf 1153012773601722382) (lf 2040053) (lf 2040053))) (node (node (lf 1761431) (lf 927843783054671877) (lf 1761431) (lf 1761431)) (node (lf 1515673) (lf 8855364999165921312826) (lf 1515673) (lf 1515673)) (node (lf 139652608213198) (lf 140752723378208) (lf 139652608213198) (lf 139652608213198)) (node (lf 14020088513050675347516) (lf 990896381558767636) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1564815) (lf 1144034161046044762) (lf 1564815) (lf 1564815)) (node (lf 97926681079912863791333380) (lf 138553766936676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803301) (lf 124809335324742) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211543) (lf 6936768489915630878746) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3359063) (lf 990910676015448096) (lf 1237127)) (node (lf 26941055082509) (lf 1080983764853276700) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 9372026971011221946454) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856716849) (lf 7969822179145682452492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13892706443) (lf 3383707) (lf 990910677626060856) (lf 13892706443)) (node (lf 11216124826914795094032) (lf 11677728814) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106603545) (lf 1022425976996937748) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 1153030365788028942) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780629) (lf 786439) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559963) (lf 126457528238156) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280612) (lf 1022420480646676518) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1720444884832141374) (lf 693636811356061718) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1351717) (lf 1080990363332509798) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1026932871938080844) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909355) (lf 17181925596) (lf 909355) (lf 909355)) (node (lf 3195173) (lf 990895282449776666) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187973) (lf 3318163) (lf 7969876235535350530084) (lf 1187973)) (node (lf 130304812916909) (lf 1144050653250650140) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553310987325458780586000) (lf 9372063007504822370404) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153054011731804336) (lf 120955674951692) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11879456911) (lf 119855693643804) (lf 990910677894496316) (lf 11879456911)) (node (lf 12685090981) (lf 1116988373153251374) (lf 12685090981) (lf 12685090981)) (node (lf 1117012018962432152) (lf 1022435872735952918) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775456473) (lf 693635711844433940) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100906021037) (lf 14630469716) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777063) (lf 1044959919931719728) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304291885304) (lf 828744800177422358) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10847144907794660253702) (lf 1080959575597105180) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028807) (lf 9372026965513663807564) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 6124985642184786214924) (lf 2056395) (lf 2056395)) (node (lf 3309873) (lf 8560262112390119358490) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 6936804522011184791584) (lf 548883)) (node (lf 11879653543) (lf 112155823800348) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 117654187327572) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 990876589812301836) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 3457387) (lf 7010609521500759752752) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 7896134299634698403884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974708232082422267924) (lf 138003474382860) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056403) (lf 990876589946519566) (lf 2056403) (lf 2056403))) (node (node (lf 10182981044251920580612) (lf 1135001673023848492) (lf 1153049061244076102) (lf 10182981044251920580612)) (node (lf 16577257623) (lf 119859250413626) (lf 16577257623) (lf 16577257623)) (node (lf 138553297944780) (lf 1022408385615937568) (lf 138553297944780) (lf 138553297944780)) (node (lf 1040507) (lf 990888684977258516) (lf 1040507) (lf 1040507))) (node (node (lf 12819112079) (lf 131950321729620) (lf 12819112079) (lf 12819112079)) (node (lf 13356277955) (lf 136354072559706) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 140754334220348) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211535) (lf 6936696432321592819738) (lf 3211535) (lf 3211535)))) (node (node (node (lf 172037) (lf 3440975) (lf 882793493264105504) (lf 172037)) (node (lf 12550774955) (lf 6443139100) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1117019159478976596) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 6936723446222775697420) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 3449251) (lf 1044931877553176624) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 7600896323561772761134) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 1044959917650018318) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 990888684574605326) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 13825064967) (lf 3825410071) (lf 3825410071)) (node (lf 16711622825) (lf 963872581281824826) (lf 16711622825) (lf 16711622825)) (node (lf 193520556703776) (lf 1022418281489170468) (lf 193520556703776) (lf 193520556703776)) (node (lf 141304224653501) (lf 990900779605344276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53328528777233) (lf 126452897726560) (lf 53328528777233) (lf 53328528777233)) (node (lf 918844288368394372) (lf 138553901154406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136905372803241) (lf 124809065988176) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326231) (lf 990888685379911706) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204805) (lf 3490135) (lf 140752253616160) (lf 204805)) (node (lf 90673421238059478307651596) (lf 131948912312348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197967) (lf 8486529214475047567450) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992432) (lf 846753701128798220) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 3506559) (lf 855787288662622268) (lf 1140973581)) (node (lf 132503030849709) (lf 136351119769646) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 138003474448404) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023639) (lf 1153040261392826382) (lf 2023639) (lf 2023639))) (node (node (lf 14563942553) (lf 15301640199) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 139651667968076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705812644037) (lf 1022435873809694758) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304358953151) (lf 6936696430122569564182) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11611185315) (lf 1135043454465704056) (lf 11611185315) (lf 11611185315)) (node (lf 127007486173379) (lf 8412679180088710447180) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 5682236762817187397644) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162407) (lf 7969849208440028119066) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253521) (lf 3473761) (lf 1153049058962374692) (lf 1253521)) (node (lf 130303739076749) (lf 837764095133827116) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 9372063008604333998182) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 1153040261258608652) (lf 958547) (lf 958547))) (node (node (lf 792721505079378060) (lf 126450682527751) (lf 1153049060572987452) (lf 792721505079378060)) (node (lf 16443187365) (lf 9298122879135705120814) (lf 16443187365) (lf 16443187365)) (node (lf 1558312547387064394) (lf 1022405086678351898) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 141303956283609) (lf 1153006176934510612) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 18143888236557) (lf 963882479369502796) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705583) (lf 16107044948) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 1022424879901212728) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195139) (lf 846759198686937110) (lf 3195139) (lf 3195139))) (node (node (lf 127005338427555) (lf 102260219002908) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 1117005965339295822) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 7010429357724455305228) (lf 1941613) (lf 1941613)) (node (lf 3277113) (lf 1153049058291286042) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 7010609512704666730528) (lf 1204357)) (node (lf 12416524453) (lf 1080976068271767580) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 1117010363385823316) (lf 13893198019) (lf 13893198019)) (node (lf 15906480301) (lf 6789122472035066576908) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624369291) (lf 3375473) (lf 7969840213335401267248) (lf 13624369291)) (node (lf 97318524510351) (lf 963864884029325356) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 1022398488803180558) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 7010483402019495477262) (lf 8389599349) (lf 8389599349))) (node (node (lf 1252013892092182534) (lf 11678048302) (lf 127558113624144) (lf 1252013892092182534)) (node (lf 135252279607446) (lf 131953878499386) (lf 135252279607446) (lf 135252279607446)) (node (lf 1794263) (lf 1022421579755667488) (lf 1794263) (lf 1794263)) (node (lf 2089211) (lf 1153022669609173012) (lf 2089211) (lf 2089211))) (node (node (lf 12819062935) (lf 117654187327495) (lf 12819062935) (lf 12819062935)) (node (lf 14161600707) (lf 15435874400) (lf 14161600707) (lf 14161600707)) (node (lf 108807456308923179341512744) (lf 124807723745348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326223) (lf 8560009910810986151962) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1220741) (lf 3244369) (lf 891800692518862880) (lf 1220741)) (node (lf 11745452171) (lf 136347495596060) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 1026938369496318038) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 6936768482219049484300) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 3219847) (lf 1044956071641022512) (lf 1171471)) (node (lf 1450033) (lf 8855274920576303972398) (lf 1450033) (lf 1450033)) (node (lf 16577650887) (lf 1022401787740766228) (lf 16577650887) (lf 16577650887)) (node (lf 8523800679) (lf 846754800640425998) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 1106004) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 1080966172667281466) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876195) (lf 124805576261668) (lf 1876195) (lf 1876195)) (node (lf 9445872513900345131228) (lf 990910675210141716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10625756950164750401552) (lf 138546787385349) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026932878649892996) (lf 139654083887216) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150634525732254580904) (lf 127558583386192) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522845) (lf 828746999200677914) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598041) (lf 3277145) (lf 7969786163542802956324) (lf 598041)) (node (lf 97318390292621) (lf 1035953265466703900) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071970524325265550) (lf 1035953265466703968) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419363505) (lf 855760900383555596) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214731789) (lf 229383) (lf 990899682778054716) (lf 2214731789)) (node (lf 797232803100295312) (lf 9150503890549486485550) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103972048106303450790821912) (lf 1022405086409916438) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164312) (lf 7010438369321756573716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707987) (lf 16107044869) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064438813) (lf 13825212494) (lf 33539064438813) (lf 33539064438813)) (node (lf 8707908163813707907236) (lf 1022418282294476848) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 17114783983) (lf 990879889018322966) (lf 17114783983) (lf 17114783983))) (node (node (lf 15369314469) (lf 11677319196) (lf 15369314469) (lf 15369314469)) (node (lf 8486430125394151096454) (lf 9371909871923351961676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 6936615359831718608908) (lf 1941707) (lf 1941707)) (node (lf 3309863) (lf 990899680496353306) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646745) (lf 3391845) (lf 1153022670817132582) (lf 1646745)) (node (lf 8707655931444491223180) (lf 11543412780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586627) (lf 1022401787203895308) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 5903624714399380570126) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 136347495137287) (lf 140752253861950) (lf 1812127763)) (node (lf 103366442385556) (lf 1080959575597514798) (lf 103366442385556) (lf 103366442385556)) (node (lf 14832853203) (lf 1022418280818081818) (lf 14832853203) (lf 14832853203)) (node (lf 136905641107641) (lf 7010483405318030360596) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025421) (lf 113255335444485) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 119861129461846) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 124809335210040) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 990896381692985366) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 13825064988) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 9150548944137946316878) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 1153002877862707212) (lf 7584194605) (lf 7584194605)) (node (lf 3391803) (lf 1153011675298037792) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3244349) (lf 1153012774809681952) (lf 90119)) (node (lf 3288670245) (lf 15301640220) (lf 3288670245) (lf 3288670245)) (node (lf 1044953874296258756) (lf 1135020364117311566) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8389500973) (lf 5903651734897633214476) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812045835) (lf 3408231) (lf 1153025969352065062) (lf 1812045835)) (node (lf 26941189349391) (lf 126455380754476) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569875) (lf 1022418279878557708) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 7305586271203111387150) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 11543830572) (lf 990910678431367236) (lf 14161207443)) (node (lf 12819308711) (lf 9298194936729743179822) (lf 12819308711) (lf 12819308711)) (node (lf 14698504347) (lf 1022435873004388378) (lf 14698504347) (lf 14698504347)) (node (lf 9445854497302812360920) (lf 8560009907512451268628) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10478020865789331144716) (lf 117653516222469) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325179) (lf 136353804124246) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642343) (lf 1022425979681292348) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293449) (lf 1153030366324899862) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3342663) (lf 990895282852429856) (lf 1335435)) (node (lf 1400875) (lf 113256140750876) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 131948912312404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 990879888347234316) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 1153025970023153712) (lf 80999653353768227677749252)) (node (lf 131404458762415) (lf 981879283209945132) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564384979) (lf 1022408384407977998) (lf 14564384979) (lf 14564384979)) (node (lf 7852564565) (lf 1153011674090078222) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253527) (lf 12483338298) (lf 1153049062452035672) (lf 1253527)) (node (lf 1405189058262794264) (lf 918836585008037946) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1761487) (lf 124809335013408) (lf 1761487) (lf 1761487)) (node (lf 14020088513050675347516) (lf 8560136008302017871892) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819030159) (lf 119855827910746) (lf 12819030159) (lf 12819030159)) (node (lf 55531042054213) (lf 126459138850916) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835916005) (lf 140752723673156) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293461) (lf 1153011674895384602) (lf 3293461) (lf 3293461)))) (node (node (node (lf 319495) (lf 3424597) (lf 120957017128992) (lf 319495)) (node (lf 26941055131685) (lf 1117010363385823260) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 9150621006130030886998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 6936804511016068513804) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 3473789) (lf 1153024871048380472) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 11677630510) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1022418280415428628) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 990896381156114446) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780631) (lf 14630469639) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 119860458373196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 57731139018789) (lf 140752723410980) (lf 57731139018789) (lf 57731139018789)) (node (lf 2089087) (lf 1153049057888632852) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 1117018059967332359) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 8412643151291691417676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 140752723837016) (lf 892971) (lf 892971)) (node (lf 3293473) (lf 7231970438291049119770) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1253511) (lf 3473755) (lf 990895283120865316) (lf 1253511)) (node (lf 97318390243469) (lf 1117019159478976540) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395921) (lf 1135039055815114848) (lf 53331750395921) (lf 53331750395921)) (node (lf 9445818464107210014896) (lf 1153029266142167052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5436219409) (lf 8926167068) (lf 120958896177212) (lf 5436219409)) (node (lf 1080961228892078224) (lf 95663954755630) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 136354006221000) (lf 1022424877619511318) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956300009) (lf 6493947549655459119124) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14698111123) (lf 16912449541) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656064000028) (lf 138552290541646) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 108203214782563847118798918) (lf 1022435874480783408) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304224751857) (lf 6789194535126662774806) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10846892702916925472774) (lf 95663954444316) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 9150611993433217990732) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 5682263784414951669772) (lf 1958059) (lf 1958059)) (node (lf 3178801) (lf 120956614475802) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3309887) (lf 7969786161343779700768) (lf 286731)) (node (lf 7046832169) (lf 16912449564) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 9372026966613175435342) (lf 6107553867) (lf 6107553867)) (node (lf 16175177933) (lf 7010456379322219577356) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403029131) (lf 3342697) (lf 6936804530807277813808) (lf 10403029131)) (node (lf 34637770743823) (lf 139649520484396) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544308436063486623812) (lf 124803965648908) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023651) (lf 6936669404126758780942) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 1026915281966759980) (lf 140750776565830) (lf 46731190542357)) (node (lf 16577405095) (lf 113262180548666) (lf 16577405095) (lf 16577405095)) (node (lf 14832845004) (lf 140752723329050) (lf 14832845004) (lf 14832845004)) (node (lf 9445854497302006923448) (lf 6936768486617095995412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10805764239) (lf 125353251864660) (lf 10805764239) (lf 10805764239)) (node (lf 17114325167) (lf 125358956118106) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642341) (lf 138003474776124) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260685) (lf 140752253534230) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3490125) (lf 7969849211738563002400) (lf 1597603)) (node (lf 3959775243) (lf 1117005965339246620) (lf 3959775243) (lf 3959775243)) (node (lf 100344827885064449117683724) (lf 1080989262411497556) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 7969732107153134878732) (lf 8523735119) (lf 8523735119))) (node (node (lf 95117487743115) (lf 3375481) (lf 1153029268558086192) (lf 95117487743115)) (node (lf 131403384938639) (lf 8855473077860397006892) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384919) (lf 124804099866638) (lf 14564384919) (lf 14564384919)) (node (lf 16980549861) (lf 6936768483318561112078) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 13691297868) (lf 1253401) (lf 1253401)) (node (lf 2039993) (lf 9150512904345811009594) (lf 2039993) (lf 2039993)) (node (lf 53332287299617) (lf 140754333990944) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224719069) (lf 1153025968144105492) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 855771900466610318) (lf 125351037239303) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926681115943860034904068) (lf 139653278580836) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132506789388489) (lf 138003474858054) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227927) (lf 7010555466210603302938) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3408215) (lf 8560262115688654241824) (lf 1368199)) (node (lf 33538393350157) (lf 1144034160575987740) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920481182758551622) (lf 9298276023513268551766) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129722695761) (lf 990893082486964236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892968591) (lf 3408255) (lf 1153040264211398712) (lf 13892968591)) (node (lf 11216124826914660876304) (lf 125356003328046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287348809) (lf 124804502519828) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089207) (lf 120955809169422) (lf 2089207) (lf 2089207))) (node (node (lf 12416393365) (lf 1106016) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 131955086458956) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678058756990325784612) (lf 1022424878693253158) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 1720444884832075838) (lf 7969687076654419230742) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10773096719422698307588) (lf 1135033558861054054) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 118211393167559) (lf 1035940071327039564) (lf 118211393167559) (lf 118211393167559)) (node (lf 811083) (lf 140753059471464) (lf 811083) (lf 811083)) (node (lf 3227941) (lf 8560136011600552755226) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253509) (lf 3375457) (lf 990910676283883556) (lf 1253509)) (node (lf 130304007577741) (lf 95669054717996) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 9298240003512342544486) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153054011597586608) (lf 140746884251660) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10805715085) (lf 125351036682247) (lf 1153040264479834172) (lf 10805715085)) (node (lf 12685090965) (lf 963865984212058158) (lf 12685090965) (lf 12685090965)) (node (lf 1117012018962432152) (lf 124809334931478) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775456441) (lf 7969687075554907602964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073868939) (lf 17046741118) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091053) (lf 786516) (lf 16980091053) (lf 16980091053)) (node (lf 135805324288199) (lf 140752723509296) (lf 135805324288199) (lf 135805324288199)) (node (lf 141304291885296) (lf 7969822184643240591382) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11745435815) (lf 1116988373152940060) (lf 11745435815) (lf 11745435815)) (node (lf 5436416069) (lf 963883575726997582) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 6493920523659648335884) (lf 2056363) (lf 2056363)) (node (lf 3178809) (lf 1153040262198132762) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 7969822190140798730272) (lf 548899)) (node (lf 12416524455) (lf 112156629106716) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 1026938369496236116) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 1153006176397639692) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 3506539) (lf 7231970450385677025328) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 8043708252224643252268) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308434414017740820) (lf 1044959917515800588) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 1153006176531857422) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046451145187332) (lf 11677319173) (lf 120960775290960) (lf 10182981046451145187332)) (node (lf 104465954029718) (lf 12483035194) (lf 104465954029718) (lf 104465954029718)) (node (lf 16913244364) (lf 1022413883174158368) (lf 16913244364) (lf 16913244364)) (node (lf 1007707) (lf 1153018271562596372) (lf 1007707) (lf 1007707))) (node (node (lf 1319055) (lf 136348368306260) (lf 1319055) (lf 1319055)) (node (lf 13624713411) (lf 138553095848026) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 1022424880303865918) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244303) (lf 720660608143589402) (lf 3244303) (lf 3244303)))) (node (node (node (lf 303109) (lf 3457359) (lf 7969876233336327274528) (lf 303109)) (node (lf 11611234443) (lf 125351037141020) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 1135033558256894036) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734831) (lf 7010510422517748121612) (lf 17114734831) (lf 17114734831))) (node (node (lf 918813498284261508) (lf 3473785) (lf 140749300170800) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 837765193840148526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134471) (lf 140752723230734) (lf 14430134471) (lf 14430134471)) (node (lf 8523817079) (lf 1153018271159943182) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893719) (lf 688133) (lf 5972893719) (lf 5972893719)) (node (lf 16711622809) (lf 8855401027962940342330) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 1022420480512458788) (lf 1859683) (lf 1859683)) (node (lf 141304224522429) (lf 972858889278717972) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1297054836503805968) (lf 131948912312325) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8412634141899923931268) (lf 139653412798566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 14764761168) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162395) (lf 1153018271965249562) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204817) (lf 3178841) (lf 1153049058693939232) (lf 204817)) (node (lf 90673421238057828838834188) (lf 136347495694364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714439) (lf 8855464095949909688410) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510795824) (lf 7969840193544191967244) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 3539327) (lf 7969849227131725791292) (lf 2214731791)) (node (lf 132503030849681) (lf 138550143057966) (lf 132503030849681) (lf 132503030849681)) (node (lf 66526963769417) (lf 1044959918052671508) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 140752253468686) (lf 2039929) (lf 2039929))) (node (node (lf 14564139161) (lf 15301927012) (lf 14564139161) (lf 14564139161)) (node (lf 1126003273486385306) (lf 13825114190) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 128108474179749) (lf 124809335062566) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249067247) (lf 7010483406417541988374) (lf 17249067247) (lf 17249067247))) (node (node (lf 125905692565667) (lf 11543085084) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 8486466156383682871372) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 5903597691702104670220) (lf 1958125) (lf 1958125)) (node (lf 3211559) (lf 990896381961420826) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384593) (lf 3490145) (lf 6936768496512700645414) (lf 1384593)) (node (lf 130304812884109) (lf 9371783753541599313964) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 9372081028500401651824) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 1044956069225103372) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 126452897726492) (lf 990900782423916606) (lf 1204243)) (node (lf 16443187349) (lf 8412697177994545545262) (lf 16443187349) (lf 16443187349)) (node (lf 1558312547387064346) (lf 1022407285701640218) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 141303956283577) (lf 6125039689778361270292) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537319477275) (lf 1026932874152804428) (lf 33537319477275) (lf 33537319477275)) (node (lf 174826577149998) (lf 16643981396) (lf 174826577149998) (lf 174826577149998)) (node (lf 135805189808295) (lf 1022425979412856888) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293443) (lf 7969840199041750106134) (lf 3293443) (lf 3293443))) (node (node (lf 15503515811) (lf 102261024309276) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 8412679181188222074958) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 666609716033650700) (lf 7584194661) (lf 7584194661)) (node (lf 3309881) (lf 7231862355198526914592) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 7231970441589584003104) (lf 1597573)) (node (lf 15637749925) (lf 1117004865827602460) (lf 15637749925) (lf 15637749925)) (node (lf 14698537163) (lf 119853210615892) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 6936696424625011425292) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 990895283926171696) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 1116987273641623596) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713788998) (lf 1022399588314824718) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131109) (lf 720654011073822734) (lf 8121131109) (lf 8121131109))) (node (node (lf 10256777027746147745798) (lf 95666572099630) (lf 17181671504) (lf 10256777027746147745798)) (node (lf 135252682260630) (lf 136351925076026) (lf 135252682260630) (lf 135252682260630)) (node (lf 17114554575) (lf 1022424878290599968) (lf 17114554575) (lf 17114554575)) (node (lf 2056411) (lf 7010609506107596963860) (lf 2056411) (lf 2056411))) (node (node (lf 1269911) (lf 117656804655190) (lf 1269911) (lf 1269911)) (node (lf 14161633475) (lf 16107044960) (lf 14161633475) (lf 14161633475)) (node (lf 108807751456828358694338600) (lf 1022435875822960708) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178773) (lf 1153009475872096282) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3260753) (lf 7969885240535582031904) (lf 1351813)) (node (lf 12550758563) (lf 139646433132572) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472097464516) (lf 1035945568885276758) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911055) (lf 7010555458514021908492) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961448974183116652550) (lf 3375485) (lf 140752253747248) (lf 9961448974183116652550)) (node (lf 26941189365801) (lf 9150422825756193669166) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430036119) (lf 1022405086275698708) (lf 14430036119) (lf 14430036119)) (node (lf 8523800663) (lf 7969840194643703595022) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 14362001413) (lf 3825475609) (lf 3825475609)) (node (lf 33539064487963) (lf 1135009369001033786) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892579) (lf 1022435873675477028) (lf 1892579) (lf 1892579)) (node (lf 9445872513900345131196) (lf 8560262109091584475156) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805772432) (lf 138546787385351) (lf 10805772432) (lf 10805772432)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 17181728848) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178785) (lf 7969822186842263846938) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598057) (lf 3342681) (lf 990888686051000356) (lf 598057)) (node (lf 103915460059301) (lf 1080989262411497500) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412365) (lf 1080989262411497568) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419347177) (lf 7969849200743446724620) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3288473613) (lf 1105948) (lf 1153029269363392572) (lf 3288473613)) (node (lf 1080961229026328744) (lf 8855364992568851546158) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103972048137830297584074776) (lf 1022407285433204758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164280) (lf 7305586274501646270484) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10404224881745549475850) (lf 16107217008) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 68723570860077) (lf 125358150811726) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 1022420481317765168) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 9445881521099734106302) (lf 1153009475603660822) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15369347237) (lf 918829986595848220) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 1026932871938179148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 7010402336126691033100) (lf 1941675) (lf 1941675)) (node (lf 3375405) (lf 1153029267081691162) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646761) (lf 3424613) (lf 846767994779959334) (lf 1646761)) (node (lf 8707709976289488486540) (lf 117659287601196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 1022405085738827788) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 6936642382528994508814) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 136348502523932) (lf 7969885260326791331908) (lf 10134659219)) (node (lf 134153036562596) (lf 1135002771931267118) (lf 134153036562596) (lf 134153036562596)) (node (lf 14832853195) (lf 1022420479841370138) (lf 14832853195) (lf 14832853195)) (node (lf 141303956185305) (lf 7231844334202947633172) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143888187405) (lf 113255335444487) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 14362083414) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 138003474743352) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 1153029266813255702) (lf 3178761) (lf 3178761))) (node (node (lf 2751782949) (lf 688156) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 9298122896727891165262) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 6051207673089068548108) (lf 8389501029) (lf 8389501029)) (node (lf 3473723) (lf 6936723457217891975200) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p39752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2606226849d13014a6e0dc9289a5121eba270c4e10226216642c87a1917a1e82270c3f109c14a669428780a52f1f0c0de5295827e46c2949c7ed10da1e6a948c0f9023d4a3e1668327234f1fcc3f5478ba34e1e2a946c04d009e0c7a455c8b511561a12945c7bf0f2722ec3c9485b8372216c944c8ad0f854a1e197870aa3871b0424f91c30acd20ee41d9285917a1e2a941c1ab06394a06096831ca4ff055493ec0f3010149ee026804f063949e61978708a4ef373493ac71f0a2149ce1d1848ea4e301840e8926f8f9a1e023c2c0610f0a2172936c783115a20f2935c2db010149a62158b4aa4cf1c841b8526580960aea3e7c8ad0f9d21a60ab80808ea31afc23d84f710d221e440088d5068e17343a85263975a181c542526185aa497e31d82b6a4bb44d435285c50e49496e92285090be6121c2428237046600c2903c71d0c8a481a92cc803102621aa92bc71d0d9618f43af5165a2ca2182428c8b510a145ce38c815b22e54956409880291172294445525387b215e2465c8cb0ff61d2e38a874b0cfa0d12928c8710a65493e32a82bd0565493623d84f4a49701fc173482b9056492646188709063233441851c58a764712923c6bd0c521d22922c5e90d2e1422911c3c50acd21de43b9222a48718240529160a483100c040523f8afe199291ec72122620d5a91dc60d0ee11ede45d87b6a4731e1403051318e4217c411f824122611fce45687f28fef21b43fb523788f6128291ac5730b7948ce30786648efb1df43a452318c461d228dec63b0cd5225644a85d48843184420f84208ef31de4460486388c2195a3bec7171196233c3be8779117e218c8de85c50e5548be0ac920aa3b71c5c206860523b548b611d85f2a45747bc2f9522990ee23248fd9222a44f08d41a85225919a2182911c71709f213dc2e591e88e9f1c543a7416f8e4209040b78356a44321c429a521f87b244ba90ec62f0e9d21de38988cb119e1df43bc88bf10c648723bdc77b10ed44f6390913ca43b13e427b85c50cea1c9290dc24102d248661bf835886a31c841a8521789921282905c72106fe0d4a275c60724161d22273c4e700fa13aa171c22305b90b7e171807705bd485636a812d063d484e36a831e884318e42f9441d8842107401852118e2a1c948e5920f8e2a1af4314874a8ad714ec2b5520d882a4772905d1cb0e5548263b1875ea40f0e143af520587161d7a901c2190426156a900c53f0a8607ea448c77d11221752396c72d23ff175445f88cd112147f6308919904f60b540fd51fb8ef621a28fcc60523ef1c548f9872523eb22fc3be88611196453a8f9c40f0c5e1c5433886750e92458c27a51f19186218a8f7c41b082e00c28f6c74922c7458c43151eba39223428f4c67b0e91479e2a0854300610d663908358a3cb1afc3a451e3918e20b6452882ca3c3195446088c3113d477e899889ca3bb18748c951db919e1de443188cb0efa22fc392867509e9476631191d78e2a1d2a8eac53d0d5e184c2ad51d3819e08ec1c182b6a3a308ec15b51cf8a7a185c8c951cd8daa04b418d51cba36a232a8e4c8b51111471e11482c10525224e44985d4a38b0f142b551c39116229442951c181e20b928d9c75123660a4a8dfc5d510ce229444a435186fe0d428add15b0ea146f638b84f50cea1ca22e3c5c70ba6195c1438450a37711dc24f47498e2a1d228dcc861119a20a28dbc861236b233445f47e5914a1f9214bc715045a0dd414b875123671f9445288d2a3630c9c03087f50f0b226c3c251af8d32041c18d51ad872a0f72151c04f0ada0a8c0fd51ab81e606fa05ac03b04d602d28d4c7a1234f22f43e051a581ba06da8d1c1030d31468631d80bb016a183c049823d0be544be369912e894f129c2568698a09f40f481f83e920894126824904f07ee4112824c3f907ea412281ec3eb07ea40f28cfc03d029e02022bac53f0aea17ca8cec1c503c1466e0278231046607ea8ccc215042609ea8cbc6150c1e16ea229c45307360f6a896d12d232a0f7c1ca843ea32b0fec21f512d88a644b28c9c721046a17ca8c8c157080a462a8c7c63f231b10542f9518b809e085c0405189841a0c8a8c3c5070be54616118861d083217ca8bbc207001e000412581cf22ee0b1a25ec4bd096e1a628c1c05107fe02028c0d0570ca2412a8bfc26b05cd45f6138917b807602d28bcc00f00020b240e791778fd21f3645e87cc9c7703bc0798e3a800f0044003800100c20f1c3bf8821917620828bac77d117e1cb28b9c3490d0613ea8b8c71b0c261abc39f516f80ea13a28b6c82f0baa1dec44b516b88ee132424f5169919a1fea8b3d1490a614596466886ea2c71de4467516188be457e2058430a2bb117c29a42578c12095a8add13f068d45662648530a2af14f42ac51558f5e22b43cb51538daa1a628a8c71f083214228a7c7150c5e103c3a4867b09e9453638d861908321d143468508a29710043835149a26621ba8a3c3b1006145160ed8080a2871c841a851418e6e1dba89fc8cf0ffb230c3fe4257814a095a89ec23b06a144ee22f8530a273100c2df51378e2a2184431877d0ef222fc46787250b861d22449c8c3112544d638b847909e944ce46688caa26314242428487006144be29f864103f215f2896c39b07c544ae20583c5089d16e603a807b05cd16de2db807f0b71) (ReplayFast.packedGroup 6 0x4c5e34e93158c0a4c24989d1b70e494c4641b8866a61f186439f530d89aa14c2985c77b0a614c2623d92ed881a13d2396c713045a0d8439652e18d521c22960c2230b754ad620784f4a54b123c4238864a53f1a8426a86dca5231e043f682cea4bb03ac040525b8752152a926c4d10db9488e116834aa413088c2df4835906a214424f5205872a0f7a8fec4cb0db9471e2069134a38700cc95a51b38e264a7a8d0c71f24b5171e31985c6a2ff1c548d951798a76470a275c71309d545ce20691728ea31c643a8512d8e264972895c04f23f9383601d91a0919b081c8bc45598a7a1562461c6c124450a5e3188296917b014489648bb8c5644aa45ac53b25d912a634884a891671c7490248ad83023832454c0452521229629d92a4853f013c14f48a3844222a244dc7152581226636392e0912f1c5c92648958c4e471a442c71d241121f6078917e868f1c641a3454b8a72152a088c0350221159e29d856683a300dc0e841d3806e074a0e7c037039d0eb601c83ac875700e41d540ab806602aa053c033014d02a601980a8815b00cc056411f808a047a091c045024504860228120823b011408e4115806a045205fc043017d030602180c08187010c06141e9808e07a20f5c04703d5079e02381e6822f00d408b43af80720eba0f6c04703d9044e01a8112879301241e443cb80920f2a1e3c049078d0f3602483cc8e9b1c543a645698a7615a2422c8c3108921e6461887c909b2334442483f919a213240dc89b10351f6e44d87da8fa3226c3e8478f91361e3a3ccc89b0f31209644d883e9033226c4124813915a20623ecc8ad0fb11ebe45687ae8f4722b43d147bd90261ef242ac87910a9212e43c884a905f21e4417488f914a2252446c8a5114521fe45a88b2908f22d4423481f916a21fa408c811103d21b6408888e90bf204442f484190222102413c811104d205e436888c901f21b4407480b90da202a3f6c86d0fd91f7643687dc8eeb22f43ba480d917a205a402c8bd10091f5645d880c8f1322ec3ea45d5913217523c3c8970ba901863c480608f031e1c030477f8f0201823bbc77f00c100663bb80188eeb1dd400c515b86ea18c438a815b045a456a401c8031026235c8eb521d8e2a48721a2c71906890d2e38c834a86931c641a447258e261c92395c7130e5513e638b84f889eb1c5c27a44f78e2e13da27dc71709f5153629c854c8a9f14e42a745518a721542969c71d25a54ac638e92b0a55b14fc95653078c1e4b7293bc71b24ed498611892608547085415140b581e202d2901c53d240546b602891aca3a7191c8e953058c5e4792229c05108a54676109919ca607023c8be41fb809e07ea1efc05107bd0f8e02883e287bb01441ee43db80a20f6a1f0c05107c11d7e38e875e83c300fc0f045098e3e14228a6c50b22991d0638d8740817300ec05c40b7807602da0e5c54303950e862a083a0823300f408c40d1809603422bec53f0af902ee01d80ba8ab714f42ad455f8a7a157a2bdc53f0af515e629f8578876f01041db43b580820ed21ddc04107750ee602083b8877b01041de43538e420d4a1aac72106a90d5e39083568abb14f42ae45618a7a15823a2c71b0e891d0e38d87428e7f1c6c39f473d8e361cf2954c60b25514afe30892bea48b1c7c9225201809e4802980c24f049638ca04cc0990be54bfe03081110f421e0297ecbbb15ae0b0454652fb87be15041ce8698a5f31a6408592f0a5ef17ac120823f0d324bd6240848300614bce81590eb0a5e43ba978c5eb25e1138609e803909c14bc62f4809f23cd4a0e9418318a5df0e7c213802509114bb63148568a5d71a2c3478706a59314fc0fc92c8a4a71aac2d68706a2970dfc90a50878d8e18e429f85a924a53b26205845f08a10cce764828b210d0cc619983308ab31aac8a58558a5d33edc0ba8e44960f3c740b98fc28e2318c43148b068e1f1c3c3438710a5cf05540df52e582e605fc70a52e38296052438552e189ca1312198c33101014b7e36485b506621c227eec3a91e623f740bc8e64a5bb18e433552db8d920ccc093831aa5b318e42d986648ff71c4c3fd487ba26621ea96bc5ff0d464926116837525ad230692488c0a5af18c48dac713236912a634684a90e154b5635185ff0e4f1c4c39352d38d864ac2968c6c3240d1f8e45287e2a59f103c89a52cd82f233d2965cf911df205e470d415f8f6e057a394c7130e514b262d486c525594b1e12d85f2a58b3c2471581791f3d4b0e2d486350ccd4b0623d84f6a36b1c9c465d1b5119520de45288369c3f383470f81791f2938360b9817f1c1945d625584e889c3123427047fba2ea1fea95fc03b007e0b54118827ca5771ab495d52bd8bce19aa95dc03d007e0cbc18152b98a8e373a95bc1ff1ab14a6694c8060a56b018494c80aca56701b403882dca56318dc3af52af8bce09f2956c6350af5218643088cd10de14c28dcd1b908594aae35f91baa55314f49544889911222d441a52a98d5616b42ac4881914a2202953c38905b94a96314856688e311c40dd92a3907e226c3e24783915a1e0c03047c9908206e440887c8a54311c4936d26d00c149be030926f039d4a7e35185ff0a720c0c18081cd06b61534393929d90fe22d4462429f853e07ea42bc8570f5722ec3d5527d9116219a454c15324f91a1646188a90d09)) (q (ReplayFast.packedGroup 6 0xfbc8554f0b8f5e0472612c035007200dc78543cf8da615f2091c4150c7214fc29e81230e0208942de83ff2885048e0d6864b0c72183c1e786690a7e0c1c110868b082a112c22e94290eb606ac03c807d232a5134a2086d70eda1cdc09184cb09a23092a20c4150c721174307853f28524654a2087671765513e1fa8dbca89b088429e8543085236d46aa8dc5040a0fdc65880db08de20f43ec9449286e34fca25c1c303d5512629e854108860fec1dc43cf882a18e41e79443835a117252dcdab1aaa15946e243cf8c1e0f3c52d87672885511e9d180c2a88710542b1849b240a10fca20c5210a2150ee3c088170b45296ea20860f082a158c1e7849b240a110c21f86c1077e18e41b9875b0eda1c6c28587370be6150c29e81a5033250a403f83ff0cd250dc52d943b241e23444289443288a2e842c184cb1845511626484d116ed510e29e8d8b1a4a341c6cf8d3f093e05dc2a3847b149550ee5e0853d0b062eba52dcdc51a5650ec6de8d911a1a14bc0bb8a5aa883183c20a8563079e126c9028443087e18e42f580910eb61cbc197876d288245ec03c942ea88317ac307825d0cd20ffca17472f8e5e1bdc3b643cf8ac6183c31c832f079e19a411283ff287f50c42de543da02242e429790b2a8771af490791eb114950c629e84150eb61db4357942f8e360c2c25e9430879f0cbc2b1860f082a0f3c03c80f108861d6c90283950eda50d438d942e879f1d6c1e7520587f6481241cc87f11a10f3e197876d0e360c1c110866300a2183c20a942b0c720c2419686b101020fec8ca84430e6e048c2f9829b04ba0b72091c1bf0c1e1054a15805101020fec22183cf07660f94214864b0a8650dc182811901ee04040918d891a0a348c6ce8d3d1b7a05dc2a38a428247112c0918459107150e60e181ce8247015c237883d0f5e048c676814119b920e641c8c9f194e328c6558cb5008a047c10280e500724caa41cc0db08de20f441c87af0f26047c060808919b550de13381e0a85f50bc25e54358e5e1abca19c3b9087d50c638d805125f64814397843ea85f14f41dc542da2ae0ecc902542b808200ec22154298a82149c1ef54278e421ab41ab85eb0d3150963909152a847472c395542188ee124a92ed25d056d507e07780baa83b1e843d6541b8c62475aa0cc6b106d61cfc2ef8356a7ef13249fb9216a82f082c91c5415a7da1cdca08541386c64cd63529334a7db0e049f693eea8230e041a953c58c024f12a07c07505c950361be940b84760d62a04c39d0911501e2068432a80748e4a014afd8c622bf2a02c6b70e99500e42e84dc9893500c60d84d51891500e26884c9187150063548706a7ff186c1b6873ea50f1b2494353fd8d7e1d329fdc1f9063d20ee41d80aaa7f3181439553f78a6620fc43753f58cf6172c27a532f865e4cba9f9c8d511921d3c3a685c327e319c43924b29965a117c59453ef8d9e0e043af53ed8bce0d629f5c61b0e7d4a1e3569286a7d31b2494353e780ea04628bfc63122fd4f96086832106014f8e31f86d107b215e29f0c74d0b9a19f41a553df8c621d3a9eed21d16594f6e3528728a7b31ac439f53d786420c6a9eac6cf1167191445953a9a7520d229e9c32f05fd4f46118827ea79f08c415b53cd8d661a629e5c2310be54f262ff860715594f1e23c84f6a78b0ea42a853c383be0c129e0c20d06514efe97b9142a77b458c27c53bb883a17ca9dcc7f306514ce63599338a76f1c948e5874ca76b4bdc1ab53b38c2a4ec635991568b9f173c27a53af8c0e1c929d6c4d10dc11d460ad8750a757077c2ad53a98ba613e29d3c24106a94e963d18110a7471e0c3cb53a180fe01ec278521788ee485a9cfc5f104fd4e7623d847918354e6e0778442a73301e41db5397a34e0b3a9cac2730be54e4e0ef86170ac14e4630a83b8a71f1a9498e91b7238d4e361b58744a71708ac1a353898c8e17ca9c3c477091d4e161fb821124db49b42375383a3f623543a653818ef21c929bfc5ff0d461c929bec23522854dee048917aa6f3075413d536b88f24daa9bbc6a50d7e13249bad3730a6544de89b84f50b8a172c39291cb0e914dae3529333226e13d4467936aa6e721c4437877922664dc639285c30e914dbe26a86a10dba22c445791f126db44cc27a936b8b961d229b4c57f077e15e29b3d1fb09ed4d968e587269097212c4645363872a0f6a9b0d31d08be4c2e98588c89093180426486a708ee0ea4247842d105a21229afc63d0d960ff42028578818b08f406282b6a6bb412c821844d1d494d6e8fd88d5248d4d668f884f4a6af1a9498e53558756204403053538c261abc39e535191861b74426c84d115d16c68289043093a3d7a2acc5b10ab10ece30a83b322ad1a1634288cea69f08ec15d534d86420bfa994c61326514a961d492a4a6971aa497084050e154d263bc88b08e5b102c3965347844a16ea9a2c69f0b061b7a928d33324a14d0e3c087dd03cd4d0624f885110c94cfe3f68780a67b415c82886db20354cee3c087ed0599496e300925aa54b4a948e3533983be0bfa99bd1b70e4d4cd63038726a66747c43bc912ca6631dd43ca532f8d5a0c02996c11f26571eac3bb53298d5e455a993c6190e794c968b28532a647123c990c84b11054c7e287873ca63b1814392531b8c32142c39e5319a36e1ca245dc45f1175) (q (ReplayFast.packedGroup 6 0x49ea91ac03d2469558e0df807b028e5586347853f0a860c6c18e838903f5557e29e853f14d32984534858114cd557629e853f00d601a42dd555b992605fc6695559831e0c6aa21c53d0a8226e620083b8936734d42a38d74935f14f429f89af136616044dc49bb8f0626ea99fd33f058d4fa62f085e928854eae3c48776a46b040476cc08f23cd3b5629e853f00fa01ec2dd4ecd80ee06fa75dc40f09f13a9e35787449d07188c35b91d6996f1acc9d549c787fe32da17dc04505f63a223c2c78509b5130e2eb85df056d0bee0238ead00923b34261830d1d761ab43598cb91daa271c1ff83fb1db20bec76549c78d661ab40238ead00923b344ce8ecb196e3b6417dc6db138e2664753848d05f63a0a65cc14b09660ff42764cb7843248d24e3c6db0a8e271a4cec3950771130e0238ead00923b3465c84c3029612cc1fe84ed009a0c5418687090ae64bea261c4c303263a92261c0491d9a32e465b899d097712ec2618698933b3b54aac899c93771f0c0dd499d9daa26744c684cb27d226eaaacc52f1da1555e078917aaaab1b4c18d5553847e450aaa8c61d050153ae34f94ea8def03c422146eb8dd61bdc34c554f89aa536e35b94db0a65553607992e6aa97537445755498c6a16a433255478c1e19a2aa2c4d524a1550e306954186d64f62a9fc8af0dc154f635f953b88f644daa9cd1fb11aa4c12a9bd3650e9119be23d95308cdb19bc2eb866c918714ec46155358ec64fbaa99c63727dd44c627e850522620d62a98c725236e4ad2a97d165261954b635d84d126931c949a486dc8b13082c2c4552ba3ce546aa94d5090ca54d46312853b0b0e4d42a93c783252d5496364951aaa47102c22755218b1e1b721aac08f06a9463e29f918eaa3f1474288551d8746152aa8dc7210d3154668999246aa2f1d8c39f54e9a9d21532a8ac21b05b9544e36a831aaa2305ac90547e981be0b1c05392850fd1543e36e884d0acd54368d18304aa171b7ca84c87f1141541e0848488aa0b169431a8664aa0722044334883905e220aa80c5a70e1953fe1e2930511a620dc22754fda56a47ec464872aa9f71c743678698a9f3188c2fd84650ca553de2bf82bd0ca953d63698698a9e7188c35b858f29ae475a9a6c8d311a2220443f854d0dbe07349a654e3a9c6234aa78c30505fe53be0a78118a9db077c30b827a90f321e444f5275a4ea2342a75c58f0a9553a643c88b0a9cf185421f54e5850609fc0ea82370061538e4468654a9c31a4438654df8d920cbc18d54dda2661d22a6dd1490e91477e8ef8748a9b3054427453ab8c2e4eaa9dfc721277d2ade1ad837302b20cf41a98ab6a9af477c32954d58d4a1c92a69c5b525760202a68c1070df31be43768698a99f468ca5d54cd8522079aa65c0d7036d53260838698a98f1054323949aa98b209c3ce54c3a96a1ddaa60c48d297f03e408a44498bae179422144418892177422054bd887a10dc2f947c981ca1f2423647a782220c8c3fb87a6a9330f9c1c8811329320eaaa5dc14d02310abe157949a83d315940f454b98c2e156aa5bc0e5252d52d63d5811ca96700cc0708776896315bc25883dea963177c2f88444a95f03ec0b98112a32f1acc2b0518d87fe15cc8cb918d07b952b602f805b089a0f1c09094ab904e1ed2a54c48d07220eaa2c8c7810fda0b222c4c047006e070c2c481e90f121f2c3bb859103a151ae042946b017d529e03a84eea94b01fc03d84e8a81f01eca0754a3823a004c0f354a1a7aa0b7aa4fc153037d527610291c2954705549388a9f80f206fa54eca9f09aa134454e4a9f953e1324551549b8c3a4f2aa4cc8110f5149c60aa84ee8b1300dc2c4858124e1525e38285bea92b03fc08c549381e60b9403d81bea92303bc973548f823213c4a46c6ad2345522e1f68782a9131b4c32081f90af5521e2ee85f104f5521630d94838d621d12a40c209006e011409a9238a8ff089420287050b8151f609e80f928f7127408f547981f2044aa3bc2fb234551d6088800d014d51ce24d84e8a8e3040408c546f86221a62a36c557077151ae3ca80aaa8d312fc1ed5467811e02daa32c79f0f1207aaa31c7ab023d518604280c101521e569428794a83b0444a0e811ea8bf3c2c3cb47b981fa058408f87af0f7151762aa83b88e9744cc8b4874aa8b71a3c18e54598e325154a2bc88f0ffe234c3a554558cf21a048eb9453a27e0d12a28c21d03c150fe3648318a48301049204015a47201843d88827023e00541e3543387ea14bc07292a0a863155c1de542f908a22c293ac87f0dbd465642a88b8984311ec23b8c208e5f4a742a543d38cfa0d12091c1ad0c72183c8ca86690246105422e83d30ece1bdc375942f0e5e105422e852724ea22f2397c051044210542f9829b0e5e12f497d43d38c72183c8ca866902460f4ca17c30b060e4ab21e9c2210eb610543b6871b0be60a6c397943107a51cbe03c83fb05ba097422143d3882a1d6c3b683d30e5e50ba1e9c415117a10fc1e983b8a32b105430786390e0208940d6845d07fe50fc20a8639035a11741ff875b0c1e0f641ea856f0b4a14848ca9432a89b03f408e544181b2035c806543581120302a14c0e501b63a628cac4150c72183c09187010eda1c6c2f9845d07fe50d439b83b9088602441bf83890d321224081802b0486098418250ab87ea) (ReplayFast.packedGroup 6 0x345c6928d21197e3454073813d009208042c8828b0512328c0d68d1c8b47079408b853f0a7a08942de8403080a1a2c30d836f0e7e16dc2f5866304f60bcc662827f07fe0f9403c807300d61d8c325868f048a168c3dc831f140a56fc3e988ef016204a48f348ef827217ac2f082b328ce02dc04695cb11de354c6b28db51b3a3664682848d05122ada3dcc697198a192c3478245061233a426281a502164fa48f3852d010602342798a052b7e04e44778db51b5233ac682849d0f7123be072852f1aaa359c65882012acd1f4e6c4852f1b15168e3478a1b011e479c08281a5063d079634b81170a7e14f411285bd0d16186c1b7873f0b6e17ac331827b05e609fc039806b18c1045e30d85eb06de576c2f0853d0a7e150c4e581e5022e44ac8cc94370cd1045e30d85eb06de576c4778d150c3617ac1b7868b0e8a576c4778d2b040a011c0f2803b1396192c2f082450cd2348c110826705b60fdc689949d0386347c2a381d10f961f4c3e687d10f1221b440887a503d6168c2b28d2100a2045ca339235085232fc1d795bd2ae1045e0288d1f006e346c29e8cf5022e02041fe8d251736136426a877f08ce0eba08bc12f029e055c65f957102f6045a477c1e50c361a2c1b785eb0e8a576c4e585e10a7e150c12288ef0cd2099c8958a5b2bc1527629e85412bad512610582051a6149be01c80371a7135361fb83f31b39296e29e85412b8e053caeb947114b606cc0da8d4d02ee33dc682926f19f1353669b8d891a9a49be01b820b07ee011c664c1c324dd296e29e853f2b9e34dc6a68d8514b6151cade8c5d0aca361a52dcd371b1235346c58037041603941fb8047038605049374a1b943606040bb8cbc943733240b98cfe91df0dbc6c881e50c3617acaed89cb0bc214fc2a182450e4619a4133912b1a8a35640ff81c311de06040bb8cd71a1a23d60a7947091df073c3e7880706cd079630d836f0bd6576c4e58245050209fc10e82f305aa07942a1861b06de17ac140821d0a7e576c4e5827f05aa07ec17985e90a7a150412295e5085251241dc83e50802579cae088ef1436578cadf813914ce23d429784d5191e354c47e949c91eb14fc52d8d55192223d4a4e55e79a3634ac63f8cbf1a4634546928033030a03840568047040a04f494c55e58a7a15041dd48efab82286caf195bf006a04e408b87a50f4223bc533c0dd01ca323a477c53d0a7e299c53088ef14ba163491c4a67abca299c47e8585247157962c1859711ea1dfaaf1ca5314ad286eae88a0483cb150c29f81fb0bd2110caef95c12bc6335c64b8da51b7a356409c80dd08560fbc02391c3143607944ef54758f4251d2af1d5c12bc314f45038a0d0a7e160c50455df8a7a14fc68d8d2b18fe32fc6918d1f030a10ac50f95dd9436160c50c55db82a606fc07980ef04fd272e30d868b06de1cfc34785eb139609ec140822101e20b94ae3814f0ee204641c5810101fe0c7c15081aeabb3009408c55d788720eeaae3c68b0609331601a80391995272e17981cd06420dbc29e853f1396099c66295c12abe28345038a0914161a7c2fb86b929d24d12ae0d5c1191205fc66455c183025702662cd1b1a5632fc63f81852abd272e179821d007e571c30d836f0d2e17ac122827f1396013c630c30d2bae02348f381a30215272e29f87230fd634ac6918d211a2a345c2b2865117611fae4d7853f2b8a570c02387eb199a335c662856507d2557c32889cb18c206ccac547eb808e039401a81390fd6557c1fb81811abe194494847eb827200d40728db10fd60fa44058780abaf178429f854303f60c1c9e755d58042019405b55d3aabe3432ae8cdbd0a5e3712ae7c53d02ee340467b85471735571e30d868b06de1cfc29f85412b8e0f8cae6c5290ee1570e6a68d592b86330aae5c0470086329aae4c08d01a1571e30d868b06de1cfc2958770ab83060c63d4d49ab7e57142978d8b2b8637124dbd0492b8a0fdc1fa8dc4935f26bc6b682011ab126be10782051a911faeae08d90859f03946688cd7198a0b3c0a089af0ca21fac4db8782aad30ff4ab442cf81ca335c6628651059d57166c48dbd199e570e0c0955eab8306041b355bf99a214bc66755bd82ae0ff427855bb9a3e05cc6804cbb999a127465d55b9905a10c2adbd55f1b9d56d61458cb4ab6736e4ad8c6511ad126ee07189baab5f161c5d354f38bee53caad6c18b03120c6aad5c58117712f3e618858118692f365e88bcf0b062f32ad4c11f10ae136aad3c581176556962c3858f14b9560e06a9238aabf560caaf55a393f627fc1d48a06ab431e4c05f559fa96a1efaacec5f729c5566e5ce85831735294e29e853f14a6160c5285599ab3231742c78c60ab33160c2c38c5eab2f086411295958d1e4a0aac9c025016d56462a38d1eab0714fcac185871411563e099811eab1b206c3d84ce980920114674558b81c64a42ac4ca390b0628daac3cdc10db635f2ac2cdcf1b8e1b6c6c155838a7a14fc532858314bd5606347853f0a8607ec1c5831aaaff14f429f84050b7a01ec112821909de55f6257945aaaf71d6c3b855799a4e55de6dc852f1b8155d623283a91b3955ce6d3848d1b8d55c668f848d1a4955be23d84f6aadb0b6c335556b8a7a15041dc4817902e1e02ab4c53f0a8212ac1ef556785161642ab2cdc71b7e14bc696527b8d1e)))) (q (q (ReplayFast.packedGroup 6 0x19446914bd79a321b5c3458cc506020ca40a887ef156e04643d58cdd17ab03dc08e49b9815a099c30d868b06de41243a240ad86de186c345873f01063314197861b0bd60dbc13f82bd18fe346c345873f01061d843b3868f0bd21a5c29e853f048a0c0468c80ad1a4a1c342bf92c107fe100c6908d1f1a46110c2158cff023612742628bd717ba2f545ec86212b3a491a056c6d70a7a150437f89b902a234ac68f81190422040467a817d27721e340568d22998b1a2c66283011a3204d467fcab719b933161798703197e04f46924c2d8b0e30b2056c42b01c202b2654c13101f204725f4c68f063e4a3452bc12925e126de3478195031e0c7a402c53d0a7e2eacad78ba88e47223443345a38b022fa22a7cd4d1b4a0fbc6de4393a8924adc6a240138026073a1b3c6630b6d0b3e0a0813919a1045e91c87a50225020e1b782450e46045c2d1854f0726020c16787eb269a04fcac595e11ada038c1b388050f8206da404d59f036d1fae1b785410a7a0ee41228a1b2bbe2adc40481770fd520266868d0119b633ec1f98045292a194468247eb9b22357c6728d891a9a19440229494859f0b3c1b7868b022e5792167c0830b46045c30d836f0bd609fc16795e70f1f33fc0ba8c88859f186c1b785eb050209fc10d95cf01070dbc2f5861b01060b3c140821b04fd0b3e30d85eb06de020c8cc81fd00f601dc03485410a7a0e4c1dc854f0b4606c42f0853f048a1c8ca3392350852331427895c7043619a4ae295c3136e35240728047059e04e43c1883d08da112c1ee87ea8107045c041806700461a2c1b7957081071a2c1b78117010601d440440838c360dbc08b95e9072617acaf780812bd604bc30d836f022e150429e868b07260ee42a785a30bd657bc1228301020205448f38083012a1e3c52b8d731b2236146448d8b19520fe4108803901ba1b6c02191b09ae7060c64b8c8b192231e41fc82112bd9295e6b98183190d1e3eaf1878f1b22362c36d87d314ad57be01f803b05010e4e08b868b06de01f41c98809a8e20c023c7c72306ce20243c795e1192e037405355e39b0235ecaf1852f1af157b601c86db0086035c8d855eb8d165792af4c5eb0d1609fc91a830087270f942a785a3022e186c345836f0e8a09141c98a1b2bbe04fcaf490492bd605dc6868cfb1a0208440718039156e3414af68cdaabd704fc1f2807300d636446af8d850422038c01c95eb23ce03fc6c48ce52bdb19440229290abd701f4aec55e986de168c1c981170d16579c67f81752bca3222af3c68b030605dc63e95e584ce0bfaaefcd7302ee33f21c9c07f0726573e1b7854f0b46045c12287232bc234346c8853d0a861a2c17f8367286e202464b878f2b970374403c087014d0e4e2f5836f07ca153c2d181170c361a2c39f82450e4609ec0e6934d027e0e4caaf8d911ada0d9c40387f323110e4e39187630726562eaf08d90872717ac1ab85370a7a14fc34595e1072634329a6d5e11b01153e2d181170c361a2c1b7873f0e8a17ac29e853f048a1c8c2bf85b70c961d8c331827f04f641240e6821f060216f403583e5080a0ffc91a854f1ae635ec6bc8cfd0a5e05dc502454f8bd60d5c29b853d0a7e1a2cae5848b072633ec10688dd2b15122e3e98a0487270d9c5068a0713e2282450888070d721a7c38c833d067e483c40988d311a24d34440887f115618042a786dd09160e4c1d555cbab7a0124a4ad495041a357c0bb8cfaab7b361c0bb8d02a92b04fcac581771abe52546c2558b827e33ec68094958072562a2d1c68b06de168ca4a9567022e0c02ab3c15109e152562a0853d0c361a2c1b785a31372045c2f5807900fa5254ab3827f016e0094ab8c1190601559e1fe840507ca01fc03e853d0a86091454f8d191a36347c6958d231a42084402487b9286e577c63f80e108562adc08c8cdd020204d467a817d23855256345836f022e52541804a9f80fa2a7aa4ac5410a7a186c345836f0b4626e42f484430e7e101403f81170bc2150c55b82ff286e19a43478c63aaf60c6a2d1c1170c361a2c1b787450d1e1a5c29e853f0a86150412285a320920ee403c807d00fe0f9420183fb292a0a7c1dd8429087206fc68c8d251a56345469095e70db6159455b8c3518c613142648c46a92b1a2c1b781170d1e4fa66cc8300a09317ac29e85412bae09fa6ccc31b156f0514a4a4a5b939605348d5827e8b47045c1b785a314b636646928ab71a3d366634580f3037e05341804ab78a7a150c345803907e20bfc18081db007e50dc55b8d1d81e631860a681be956f14fc29e85b71a32346c6958c7f0286084436d955f02fa33d4080811900ce05148f38cdd012a011465180d52361296e2d181170c361a2c1b7873f0a7e150c33182d905b60b540fd8a5b037e051ca2d4a5b8a8614fc0fd853d1a32349468f8d2b1a46412468a81430072084436d80470f7250dc63f80e123611ee634582fe8b47045c30d836f0bc217ac29e853f048a09fc13d85a303b6272c68c8d251a3e345c0a180390f720fc4106864b0cd2348c2de80e707fe4a440248d2093970534477c0ef037d1ee629f853d0b6e34646928d171a56348c32886db1771168e1b7811703cb1a2c18041178c361a2c1b7873f0bd614f429f82452bb6045c11285b70b7a192c33183e5080a0ffc201827b05e633140f285a31a46) (q (ReplayFast.packedGroup 6 0x3dc0ab96092c7a034c24d932c879700b4a3641bb805a592ca3e87ad0f4204c4a6041258262011402f80250806426c84b94b32b8638f202fc1251ed20f2c84782112142017c1ff9099080a427424e8403212e0e4484d805b00b203dc08f87ab295a1efc7578197201214bc0dd405f8796423c10890a10412416c1019077024a3da402f805b00b207f407b802d1abe3584b2b8101020651dc7d686870ae2595414286c90daa16f41ef85450aae426484b8391023a1eb43d8880d0f320eb424584291d5e584471e842b2135596ea2f848aacb30554ae7565787960494180868d0d62042c37d909eacab00aca7a81faaca715b40fd863b0b7d59462ab85bcac8b00948bd550d8e02428a37dc5010a210f2e0128023003a00ac0168d5f1ac2591482d81ff041641dc850830f079615ccb2492f50d321bec9e689c687970cbc84c964520b607fc83b830f041642840928f6900be016c0fe80f7004a008c00e802b005a357c6b0950d080a58f424d92f5023e1a643d8945d1032425c1c883cb0ac64f342de550da132427407b81251ed2016c24e811f0f5a1e84a86564f82f2587aa86d64520b607fc83b830f041642840928f6900b600b46af8d612a1a1acc17b8f0f2982425cb26c403077159160928f6900b603dc01696450da60c3c36a9077040a4284b1e909d2c92426424e811f0f5a1e841798f0f2982592ea369096ac930ffc1ef56459ac2357cb2296028a2b140428a56458206120c0848f0f1f5a591484e832f09cd591e27687032145591602d81251ed203dc08e87ad0f420094a608111212e05cc804909f2c8305e4b208e3cac8738f484f964181de58fe21c80b6ac7b055c382963b880a13b2b1cc0f7298252d43cf5637885258ce07780b6ac5f05cc804562d8dfa5322092c1fd01fe58b417e802b06021acc0f08245005a58cc850946d212e423c3568f0f020a3eb402d805901ee0494b17900902e646a608891a9036d58be1019077138e42640fe962f0046007404085c12b9e03ac3258e3d1d5e426c41dc44d107558b6b168d5f1ac20c3436990772c5207fc82d563581de45eab16d62d214258ce10282112c6341dc186908eac5b03fc787805f00b607f407b80251abe3584b1894c90d661ab4b1685bcac6303fc3438311060158be02f805b01ee0094b16c07907fe101420190992136427484b848d022a1e9440d94a9085210acb15c0b71c7958a60839602ac4f12341da9096ac4b0e541fd83b4ac471004274562181c210ac054561f810e02a2b0ec3e9078d4a6e099929b023d586e09a82112c33047419396178fee1ecab0ac08501aa0302969c76525a5584e3e081bcac23023407480b6ac1f0c2c34c560d843e460ab05c10122dd522e024948aac1300740118080ac0f006c0108080a91b523408c5605a3460462b01c2f50d3151d69429474ac0301d403c84f0abff0e5c1db55fd88720ed2afdc6c70d8a0f7aafcc04907224d52afbc2250b7957d617b8698abe718fc2bd54af827252baaf8c091012617caaf6c4af09d151b6201946cabd70a4405f55e7889a0302af2c28b017d045e01a8116abc700d409e83f5022d57861c88565079102ae042842b015555b6308956cabb703a48bd55cf807603bc040483b87de036c2158085107611baae3c3e707220f1c1d5880d104520fe35d84770d421b84457883f0945571634e8726a90b0dbca4242a987320eea14ec29d055217caae1c3e500f22054a548429016d56f607d8110ab3f0934055559d84060c8aac5c7812aeb1fdc1915495808e0fb42b287810fba07aaa0bc037026e01141fc9416a89304cc07e929b02394ee639b876ca3330824191516f82a204626f3c45907b526e603c916e83a707fc0e181d2800b206491c8005078d025e04b829d01a122b60dc91a902251fae1fd845926c51e3e15081fb004e0342245c089017d07964568de702ee37ca041c61b0a8614fc2f5868f06de26e401281e5091603fc14082f3010609fc66d831c815b1e3c0c1817718f9020e245861b06de26e401281e50bd60a0417981db0a7a15041dd8101015a1a2c39f80830ece14fc05b826700f216ec3f589fb140a27fc503957514150a0613d828101e202da245c36f265e020a0f2c36f0106122c19781e499cb12746794cdba3320a7c18d448b8c361a2c1b787450a1626e4056873f01061d843b38ab70202122c66d87030d160bfc0ed956099b71a3c345934c89172adc34786970a7a14fc34587010dfe0bfc0ed85bb07fe131424595bd0d0a33940bb8b7f1a0e127466d4ce59b16339424e8b7e8d0b3b640bb87d2891717ac1ab85370a7a14fc24589ff140e282c5028a11141227c450186a71db21c5431186bd0e920cfc342534d865e1c324dcc61b0d160dbc39f80830ece1a2c34789b90d161c0476a9570937326e499792b782320bcc0a8870ca09302548f34ed99a0e14bc6824d739b2205dc6864d4dabaa3b626a4c44d16b93316025806505760b92342c4790d092f762978d7a97af035c65740ad8c361a2c1b785eb015a296eaed8a5b060102b6056836f010626e619787b8815b0dbc30d868b0e7e020c3b386d70a7a14fc05682671a2e26e468f803917ae34ac380821f1a3233142dd820d06520f941ff87f51a42348c02480e724712f5e05682671a2e0dbc30d868b0e7e020c347857f041e0cbc5eb870c97b3) (ReplayFast.packedGroup 6 0x3c3c02f80f71ed2011425a87b5212e123408b85718ae2426a3dac4b51ed2043c85082f5213a0fe40dd8f0f107a1ed480483f9107a011401a805f01ee426c072932c907b011401a805f01ee00b424d849d21320fec1ed8bd508961e0c08b909b107a1324b13842908d91ed601296431ed2043c85082f5213a06ec1fc805f01ee426c02287b489bb044c42c84dc896b3da4022810f21420bd484e83f903763c3c01a805f01ee12d484c849d2982425c97f80d32659530617a909d2cba3c3a97fd09b004a4bfca54ce3d28c758fc84f52ff821e428417a909d008a0fe40dd805f01ee1ed6a3194b2896b3da425a83fb2136425c3da857181ca15c480447b585ea42747878045021e42841fc81bb006a017c91c87a5298115c606d95e2896b3da4022810f21420bd484e83f903763c3c2b8849b0f6a12d480447b5806a017c016817f1c7a427c84d95c3293214bc3c244b58ae2126c7b48045021e428417a909d07f206ec787803500be03dc0128023003a047c3d887b52472217c069808102a6423c36d84dd091a425c84f9641096915c67b48571005a011408790a105ea42741fc81bb1e1e00d402f87b124722f566f3909b01b63aba2b8cf6903762f5217ac10f2142426c1fb82f5201203942b8909907fa06ec787803500be00b425583db08964bfc7b481051f5a1164757804328fb4e8ca1a52ff81ca58a252dc05f01ee208e02294c28ae315c484d481ba146204e37a86e9299115c678780350092043c85083ed00be06ec17a900901ca48e43d280f70ae23da40828fad02e604422b8c04900be043c85083ed03763c3c01a80e52cd115560b981b885eb06ec08790a11e1e00d402f909b03d60bd484c44b5831a3eb217ac18d032e3eb475780db01121134a458797018107ae1fe815522e904960828fad006a017c092818f1d5e036ca458797286906ee08790a11e1e04bc02e8131027a04ec7b4909d211e04140838fad037638f40bc8087096a425c17a9099072207ac84d42f59abe35841fe84b305ea58b427644b59abe358420083af85ea532437e812b09d90bd6378857083d7357c6b0842b2c421e3440983ad0a8e416cb0186f1096a139a0ddcf0f02623da409d908f027a427409c900900ba04bc08790a1004a008c01595cf07fa100484c909721360e4409296370376208c40683ad0a8a151c82d909f03c258cc21e82f504c2296a0ddd5e1061a41da092c44d03523aba087cf0f004615540878139027a4024b2b909c821f043c78781bb03d6427420284f1029604947b441eb837615540878f0f00be03dc016950d02261e7c3d2878910364bfc2149659212e0fc4a5483af075642642a2801707fe271c2de90770ac607aa97fcf0f021e51f42aa802d2a1a564c02f80f725fd54362469097213e100cafe41bb8376543417e52ff81a64bfaaf1c1971d5d15562aa8e3ca5ff578c84d4555a8fa043c787803500be03dc2aa909d027a426c07083f525fd51f6022964b1ed1155608785551e1d22b6a648571896a13b22aac4051abe35842aa8f69029659822aac131024b03dc08896670f3d043e0dd905b1e1e357c6b088ad021e58bcb328e3d02f23eb408281091ed204942aa909d02aa1be42784555824a011401a805f005a357c6b0848d212e0ee484d85450aaa03841fa869924721dfc3d887cd03a641dc2b886d528fa592484c5665804a008c07780b72cae427424690972cb310e484f5657880a5962b17c10f006a017c07b802d1abe3584804817302fe3eb471e909f020a0424ae18f69008a0494a4c909d0df257f484b909b07de48e43d8958f295b126c2735499891a589c21c9096915b3c3c4569499295a3da2b14c045006a017cb3454d18f620472a56c13101ee2f543d687a102290a0e91c87a5022909e613c85df0505526601181051f5a05cc0bc90091c7a051cae748ad80f20f941ff84050806426484d909d212e04f40928f69020a22b4b178fac824b101484e813d07fe42641f280f72cae0492456c03500be00940828fad02f238f40c780b71d5e10a4b3241bb9e1e00d402f8025004606ec7b481051f5a52b44569009028e58a4a68949902f238f484f95cf01de063c05b964107fe3abc214909b212e4264b32c0db2bf153460a3802d1abe3584a369097091a4274a68962b880a13c2a4ccf0f03763da4b14964b115a40240a394ad00be03dc012801d0796045c84b80d32306426484d949901c210a4b1556299abe358409e813b213a423cb1484b52c79592e0168049008e426483b812b07fe15cc1ef48ad805a592c84d81bb1ed204147d68f0f115a42740a584052cc922b60728173027203dc246852f115959960dd8f691abe3584b30d4d12c7312bc27654ad83763da41f294ad21320f2c84b83f1213a052c25984e883770f2c84b81bb07de426a0ddc1bb21323c3c0988045006a017cb1c96612cc959a63bb96678f562f52b32c13100be00748c18157211e2f54abad5750f6558e6b1c909cacc7126c08f566181ee034ca6156398796425c78781312c71597e070909aacbb04c4a6080f70f3e595e3d5947a837706eca56c3e70796425a0ddcf0f0262011401a805f0376427420294ad211e5974b2b84e70dae46c2b2bc023003a595ab2ec405008a017c07b8023003a126c08f87b12472595e069808102aa4024ae1c0e5213552b6202804500be))) (q (ReplayFast.packedGroup 6 0x206e46b874e85070a0c21f47b586be27da3d1d39108891e4646388810aa115c60a6811928e2040c28444e1811e45ea26ec6c109964d421d7c69d2a6d0a0e30e917b088107c631a85788377063428441258c6a19a208bc3c50b0645e2089c13128f1043e91c885d09bd017e6af8d61021e01fc03d84e11ed2044c24d805f213a206c276405f8226126c1d784e11ed203fc7878035020a3eb4087807f00be00b414181172c4e132484d8429213e526471e80e12c9e1e343c887831082012423681bb2131045e1d784e11ed203fc787805f01ee049484c804903e24bfc08b41f189c23da407f8f0f020a3eb40b98858824b044c0168125021e01fc24d83df03e2043c03f802d0226126c1ef86d32b85049601684e11ed2043c03f811309360f7c2b183af01fe3c3c02f80f70432087c83b905b0386519408a4113875e13847b480ff1e1e00d4087805f01ee0a0c08990a1043241dc0238125022a15c43d24125821e044c850821920ee011c0929099115a427414183af09c23da407f8f0f006a04147d6807f00be00b43da950d2c4e1dfc71e8429250a593a089cbd5212e305c6f3909d024a42641d784e11ed203fc78781051f5a043c03f802d02261ed4b138429213e10e471e964f0f1a1e8cade411397aa425c60b8de7213a0a0c1d784e11ed203fc7878035021e017c07b811309ba1e9436d908f042e41dc02385718ae248e260bc4e11ed203fc78781051f5a043c03b802502f252a25eac4e11ed204ac6f3909d09c23da407f8f0f091a0e8c2bf81252132043c03f802d17aa3abcae18687183a1b6c847821d20b6157c2a38c169d5f13847b480ff021e085c10982fc97ab00b4087807f024a42642708f691abe35845ea4de7824a42642708f69021e01ec03f802d1abe358425984ed17ab57ec35694c8850700b42708f69020e0a0c84d48ad89c23da40838d5f1ac21be465c412589c23da4083810f00f601fc0168d5f1ac204941f583e707da427484b90a10df251744564125875e13847b480ff1e1e04147d6810f17aa41dc10c90a11bce05cc80481252135379e2708f6901fe3c3c01a805f00920ebc0828fad2b7a1e9497f923897ab2f5475784e103523da25eac4e11ed22f542708f69020a3eb40448049075e03fc787803500be1e0c3cb95eb035642521d7c4e11ed203fc787810f00f601fc6af8d61027a04ec84e83af211d1386087807b00fe357c6b084e10936379c0988135026e3c3c847909d028e13b2af1c7970915379eaf1908f09c2126c087807f00f6379c84e84ed0dae017c07b9618abc7138424d810f00fe01ec6f396472139570e1ed95f307bd530608486989bcf011402f80f70ae2426c1fa8de71f5a04047878035298551a604294689bcf138424e9099005a043c03f849b07b6379c757844b0ae203dca2f943489c31384804810f1d9b01ec766546981aa02a2a31c6150ab54a5e13085f294b70e44b0e44e1808a017c07b802d026613847d6810902023c3c01a909b01ca0a0c996483d8f62047a270c4e12135208e0e181e689c3011409980f72b1e1ec427087ad250a043c03f805f005a039484f87eb212e57f471e883d07691fae01c83ef24711386087807700be0094016817302ea3c3c71e810328c6425c01c909b01ca0a0c91c410f821e426a0ddc44b07b5043e0dd9009021e03fc7b4810300be03dc012802d05060bd471e84e10072425c3f580e928c51fae08781bb2012039407f8f69026604047d680f71d5e1fac84c945f09611fae2708039212e00b41fd83b509c200e484b80f700be043c07f8f6903764024016810305060bd4b2c8e3c89c300b40878103050606ec80480e501fe3da40998a5a896b0ff404044b18112579a141c3e507ee0fa4850828321310bd601980e50266208a141cd5f1ac20fbc1fa909705ea42720ddc10f0206008c0168d5f1ac2053484d81bb2c12573c71e828307ee0fbc1fa83e92142425c84e909905eb51742588698850704047d680ff1ed203ac75780870066034c022810300be357c6b082832132579c3cb8783026a04dc847909d05ee559c34c86c713710a0e0808fad01fe3da4019804500be03dc01681eb213a04dc3bb87930f5650d408f844b09360f6a0ddc07918c2043a0a3c6f10dfa468a087d09b096a13840a382f5213a3c3c141848d212e043c024804321323abc1fd80eb2c11043e0128f0f096a04147d684e105ea4274141848d212e427cb2094c1021e42841fc81bb006a017c016877f250a1fac03c80ef2c4e38f441ec4292c3d1fae7878025096a04147d684e105ea4274141848d212e427c0dd810f21420fe402f94c1006a1ddc3c9814700460074040963f07f638f484c80872bce20f2141c4e1298212d408790a105ea42741fc81bb1e1e00d402f80f7031e3abc021828289c3530425a81051f5a043c85082f5213a0fe40dd8f0f00be03dc8048173213614bc3f59097091a138408b86db008e58c23f5c1051f5a05cc1fc805f01ee4a5c08b80490086426475784bf0fd54a5e29781051f5a05cc01a805f28d20fec84c948b252d51a684f852f020a3eb40b983f9006a017c0169627293210a471e808701521e343c8948b10824264236844b28d1530625a92ff83523abc5eac0d710b3064c804483d831e3aba3dac48d212e427c1fd94992cbe38f225ac10f21420bd484e83f90376) (q (ReplayFast.packedGroup 6 0xd22b8bc4c72e195c5631f8578ae2717443408344ae2315fcb86570f8236078c18f54f7956e537a0fac1f529ed5c3636486ad26995c2e30a8442ae13151c1d654e18d1a5382b83c1791c4d54ae0b685052a555c160b59218ae0715fc1d19156ae031b142bc472d8c0a18cc39656ff8c66223ab7ec17309255bee2bf9488adf3013c028857cadef17c413e56f583ce1f6c3d856f3838a0c72b78c1c503f55bbe1c0937caddb4a2c0dc56eb806a00e424b56e98d664ed2b73c39928d900663ee8018adcb08f411c8030adc711846b056e183e6580a9e9c6ad27a55b7e1c493faadbb043424956db87124732a86c6b32a19496692c8346adb311fc34c51fd8d4247f2b6bd1f10ffa13ec2e98346acfb1a84b3e56d5875253aab69c08f02e15b461dc8440ad9f07e418c4495a32e0e8c24a56cd82b65a5ab30d4892cc244bab65d117085639c2b64c3a3021a125a24ac6a10ab60c0c2bf810d092947f635d91fcad8f039494d56c58d420c8417686e1232e22c41d18845091d5b0ea608170a85f01ec2e04495a85e1252b60c30b05ed5afe2fb858f0ca521e6312858f0bee0ea423094eb10f2194ab5ed611035d5aee0bc8496ad73078c1908318ad6f15fc65b457b8c7a1b2c2bd56b583c60c84b3456b38996124ab58c71910ca21ac45592550ba20d2a1dad197076a156ab57d393196e0ed620183b4ad5b105422253c38d664f0ab55c681111d5aa6052860904a95a9e03d807505b95a967928e5902fe409ab51c609111d5a8611082dcad3f0614813569d872e109ab4dc23506d20d5a9bec36926f95a6623c840f09f5218e3128862a28f1acc8a34f159e2a3ed40bc8e42887710d421d85f2a8170e14a05569788f25a5a7e0cfc1203205d47275697881a13eab4ad5f1016d5a4e1b69226ad2303c405d568f8bae179421f485990b20d5ab46c6270ca95a2e2d396898d8a15ea8a3c61522ae451c2ad568783b200c2b40d68120115a161c1913cad073e440be8e1aad0338f40ba8facacff0184420846cacfb1aec26586e0acf7404478a81731f693c6e78d8fc102f2393a1ebc05107ae00c2b3cc21703f559de8df84faaccb467415982bb04365992b3acab706054fee36993fa98d7161c635567388f213eab38c27f2c224f3aa17d42f0db959be1cf8488acdb13b40a58157062d59ae9468030a407480c0fd56698d7218842c38569109a1b7ab33c5fd04a944e62ad91390ac1599607682e6a28f07648a35173911615aa2eac40d0baa223c92a886722e54d668f2847b26b2233aab8c08f017153c6a788101060a514418054f1a9e2078403d821d2ae1598611283ff0b81597e308866aa6f308cc9bc565d83f21b4ca4483190afe0c8436f54f78c820acca7b857aacb315fc32a5657857a19b2b2ac5ff0d4615328eec41923b9594e2c79651a4ea3a0ab25c60d110a1a1c39f5647844a1702a71c6230bee3a0c2c794e2ac874fbc2f395e6a49f1904a4481f90afe493ab20c2310c2217cab1bd12f291258ce1ff83daac631d0c3a085d70d0e1d7a3ffc7150c6208b41ba888f0ffe219c1a5868309f5542ea85865486ab02e40488354a6cb4d948eb4c2d8b1e30b2a69c5b329a5463610c918c800b011400253b58e424ed200ac3eb002957e61f395f8ac3304d4b0c5495840a5252662c069198957a62ec95e88f4f04ec3d35433828250ca97bc72125ed4bee02892faab871accae1562f80ea51c2847c3f9211d4e1e3529386a53703f494d562d82664662b14d2012ca90ebe35b83ae85eb03f417a55e58112579241fc4cb107d15560998554a99704fca6554ff8c5e53faa16c615285951562e49454a54b1a9c952483d826e20f2adec13b2b7912c606d84b0ab3f037cacf55e187e657829e6c53d2799589e10c9652a8f704dca3d40ab81b602aa6a6c03b1a991e3e076878ea8c30354a3041e9840a07a2a4bc225292d4d1635c9344a8bf03c4a2f53b1843e4ec284cc3ff213122b61b588acabfb1004afe543983fe50e2a75c5f729d5572e0ba95caac070cbca1f48c38c56230aa82c60b2a0950de10d9436a883036ca20542981ce50a29e4c5f9279122d635e88b4915304c445448a58d7a229214fc215053d221631b888490fb088443e55a181b20b343f3d5a10fcd576e04695daabf70534a38409781da025a17dc04305f526761fd899cab9303a4ae453938d664e4a9b1c3fb26c546b61fd91aca33b00fc8ce55e78702450aae1c1df272610e4aa8553585aa4f42a86c5af076552a60ad84f8a7b30dbc9ec54a78c6e54d2a4cc50b290951e6b128578a8cb1b3c3af5463a2c6475a434c22110d1517e10d826705cd0bde0a782f6a8bb0ed4a3183b8a8630fd40738776a763100cb2842f785ee581241ec49d01fa047a00ac049093a001600a8005000620f29c8c07f00f20b929a8c045026e1e0a97fd3b103c145e603f807905ba18ec17341d1840a151c0e181d0a1431aac2ad409981da034404b8098a13315cc1ee50978c8e117284ac4032861423e108907782861e0a82dc6110cd13da608c80252c12076c8bd4eaf81e21382753c5d70bce09ea04ec4a709cd026e04e809b0be5379e31c84150c1e17ca6b0c40b0859305ea1a80fd28bd2f563c987ab0182003408e42b980f2529a158c2b90bce0ac214ac627052927de2d3948891af184c75348ada2861ac442cc5df0e89) (ReplayFast.packedGroup 6 0x22142928b9f16ba5a64312840f10ce2194435884724aa4f94541836f2d914f961ae822b0bfa5aaa0b7d6c502de5c549f28b7f0c461adc2c7954b23f94f969f28ba4ae2b14745c657038a7e16dc6e754efa33a0c723f0c6d32e29125623b972282df473c0b78b8d173652141b7850b29dd05be24a8b8d2d8a192c8e786d71296253c5cd8b170d5e184caa0836b02de1dc224acb9b150608ac502835d239e184c357853d171a5b1432586d72f122dfc273847709961aec3f093e50ee25d6c24a8b48a7cb148c5c647e1a39e184c357853d140a2e34b62864b0dae235c8b8850b0ee24f945a497830fc2121412b81cd07695b16b6297032f6e2e32bdcc6392e36267421f57738c325dcabdbd7b7173d595e44087e324b65aa42bf9656af6f14745bf97b70a422d72bdbc4cb08ee18bc982811711a22e74bd9c6350da65e52b81cb9f2f662e92b62cb8d17365c0c5cf4495814a39d4b629571283e12547f7905105f25ed60b98f40ae0714f48e786af2f662e94bc48b7f099611dc30686a10a422d7498288d1108e21fcb8157b3a39e5ea63b1975688ff11fca1253e590fe211c8e786a12f122dfc23b84cb27c9594e8b184f6a9e720943fa54e38b1e1adc3508e832ca6538ca7988d311a2233c10680e7110221fc8f894eb2daa1b741f8814306464b3c3fa882508d95e8e455886509e95e5e2f882b6ad6b18c43148acd2e4a2e728cac31b2d6a0c7a26ec6cf239e0e34442852b0a522dfc26e847709961aec8979489077e4652bb4c5a50ccd4c861d4925b26424e1ab7fc63308162242a76c40f2dfd4ac636792b0a39f473c5d15289a51204828e7d7970d425da4bd183732f520df45d28acd0d6e18c48eb88cf0ef24c745a48419140a504c9bf87250e522a0c5cd85f906b608d48e78cb729da196c5cf57b18bce09fabd1d7692f465ea49be8a0515065dd43038363159a18c41d757a9962e5ea4bd186a12f625e6450257b1899611dc35b86a1118a211c428887f2cfa47f4108849302760c8c3f787ab19521282bd7c60b22ad5ea6bd48b7eaf5b184413e57ab8c0e0eba1d0c3b107415ea628e9768af4f18bc3a457a58b0622d2bd1d79717495e7e308827e8ad718a42b5541b86ea506abb4d797171a5da45d25797af2e2e8abced6852aa607eabcbc6cf2f2e0e04bcf851f251a252c28d8b7f2f3a2d748988477099618dc50297a3173a5e5446294132dde2a0abd1c6cf0e3a18ac08b93cd17355e86bca8864af3f5e7cbcb83810d9e1a845c68b7f08f24ccc26586bb109e22c49ebc4a127ae1b82bcfd7970a4a5bbc3508b8d16ba2a0c3039312af2f148cbcb4c5d8b1e31720eec6b303ba0c0abcec6d709ba5e6e3b99256af330d8439457978d422c5c5d18b8d140a056c1b09319278d5e5635d84cb08ee214443f849f26d247f28cac57f232a127abc9c35f26695e468db93c6a32b46548fe44dd8d422e7c5bf8b9d09ba2d72b57c5f7111d1e3e10a878ea7934f2439254efad5e4ce49e1802d29dd4f9624993e52cf95e3e357855aaf1b02e4ab880930a115a1e50b83a914a154ae73887371ce95046b99968682df05bca0886cf2a555e2e0b98f22af131c7c23f86d52f095e1e01f803d06095e163588698af071ac4a7d57818a1e5212a3cc63528f148ee3a0923b0e8947b68f691c6aeff08dc2f941dd83ba07640fd54798b4a51e48ab577d819e0ac298fc6b1263d5dee8fd91c6a80f0ea4a03577981de527abbbc2310c220b54b38577582d65032bb9c50b0e89173e45591f10b9d59ae31c8668a85718641bf84192e0a05ac2858241047e14243488485090e50acb355383a706226ab72d2452dca1422b8dd71b2d595dc610981faa6cb188c2fc9364aedf0e2418d576d8e3e18ec8c254558ba25152a86c7371fb121362c19345109a22d2062c63b03e60cb436a928d2a1a4f348c592f505ae0312916c63b24595dae87790df091a3ca2bb4c6b726d5590631d9640aecf10042785765842a0b728bcd1790cd95d8e38e8645245958de28f9636aec31c743229184aebf41547a2817f1cf15d7691292cea6274c4c967575b8d624c6abacc38d28c95d5e367838d25615d561a785f2aea7169433456e5890a121cb7285f2ad5b183cb565751882a110a9ebc11b27ad5d3e3ad81aea4e71b3c358836b070249cc19093e8a4e71ac41b59272ae630dacb98574d85fe0bdc182574ba7860bdc99c574981365b0a703c1851c0d49ce1c0941126fa554c0ac927329e15d1ea5e827ea4e749cc43293c6ae8b58049735743a64a4f1aba0c11b09415cfe1c388acaa5f118ca9792ceacc35984b67542fac561014a17573d8c7a15e29e5c61b01064f2a872d0e50e6e445ab9dc40107795ce64468874ae6f184c2b0532389aa1a84b6a858f2646220433d88b70db95cd622f8861238d5cce020803f0ac15a1eb4383b4ae630e1489e53238d420ea499196d4a2cb45948e352738d42211c43f86e50dc215fc33d927322ad4a9623c92a4ae5f0194018572d864259f2b59c4772d655cae0e2827cae53106422257278a7618ac207888eae4b1694a44572389965c0e8fe9703091d5c8636a9280ad93077c8cb96c927855c7e1038590a4331a3c1bf921902d24a340b291e6ae3b1b5497b571babb61172b5dd5f10171501e45f92252d2e11e44628847118e20b4b5d9406ae33093483356abad56))))) (q (q (q (ReplayFast.packedGroup 6 0x30e620797fa98671ac43598bac985f1adc93a816e985b30bc61c858318652f3e6168bce90932dd45b8858f16ed205e22f840b1091168640b85a0b00f05bcc02c46522cd600e8e3950327894dd635284d50d6e4dd2c00c3fd07bd5ffe363870ca9af188ca6b9230affb03cc17357fb8c5e4d62bfcc62326b15fde22f9158afeb1b2438657f388c617e429888c10e495fc63b29756afdf1de49bf57ed8d6e1d22bf5c511087d5fa633a8724afcf009c0158170afcb033c22e57e38cd219b4306876c999307fc66454a38f5e1f64a5157e1810a02fabefc26b1d5d5f76354873ca5171004020804b01da21a22aac0d70aaa4a2c24557dba1763c5c24690aeafb340ec828848d1e115f5e07882e6afab105421f494d899622c445c91f1108a1dec9e3894d02e614cabe9c0b92ae209041ab57d18cba57c29b0c4d126c15f3e31c9232a71308ec9c457cd88f64ad2be5cde716d15f26aec9556ab97595494e937e9d77056c75d5299a532572abe3c40d111d5c0e29e9702a45b1c8491657998d4a5e62bc2c71b2f095c261f99708ac6f146cb1b51858e3e4612b4fc17f2d3d579606c95e4a99705dca6556b58c165ad2a08c6bf28214f1635393c48ad71af42b557c58c1e5d429e5c71b279548662f59218a4b71a9c92d564b8ec6592aa4bc405292d5f0e02394c2af8301dc2e0573d8bae1cfa455c6cb2e791746432886b115649542e88348af7f1ac499357bda3e2225a251c049008a128a24ac84710fe1252bddc6132e6520ae41585309ac30ea422f8d60aa13163ca9095092f6d54a631085872a515ee64388530af6f18942318652ae8f183431d871b0106521416a823106de5d1a91fc8c510fe48fc94f5789874615fc9945529aa524a7a3d4c8110f520442bc1cbaf0b1e2ef2a0ec0f928395dfe116834490c717ec43156bf8c4a118cb5f4c13983e13446095769872a0edaba9c63908b95d2e33f92ecae47118c32b56d788ca17ec32b56c98c46194a26ec62f09b95b1638f853f0c824612a91c45f2a455ad631a9752aa3b19a421f857f2a394eee31c93baab5304dcad456b38d621d02a90c69f2a412f1e2318465178d59c61189670a7b3186c9ec56b1941e056c5cb554b88be552ab55c647279d5a8e2688530aa97552c8b0566187f21e0a159c2310c760b5415956518b9613ea8afc0a50c12457aac6c5871185552e0ba853495532aa40ad89daaa1b5ac427d54e38f56563aa3cc4630a61504631791d6a70318c49c053cd9c8e40540ba8fb884d3096413485f2a77f05f471553818c5e2b8a9b4c61523de00c41d8843e892b1a8424a535b8c32142c3a15273846a0b728e7c60b0d6650428cac361140945ce20a97b89f8b077c9c9843904f13a0e98d84190a161a340d28508929f18d436885a50af1159e31a85668afb18d4bca43d787ae15f24a6c6a12d6525262fc8724910f188c3178c0490a7013402581ae909b102c3299369089d1dd630686af28f11d468b988528dc7472c98241f5847207d21a5c8030695173e9c088b08acf182cbb4455b86d6450c2ef954089bb102cb51449fa6b6226a209c5870acd05be35b9230818b031458b837f08262dfc26580c5162e05bc8e7836b227a450c1a98acd0bbe05649398ba50c62120e44d916323c9104e0628b17239e253c4a586d5074b1ac41b593be8687188c8f242e9813605c212bc7170e9223442e788ce818b03140b78a0516fe056c35d825706e60e349c18ba484af03145bf86bb099605bc502815b129a252436b84e708f21c5c8e786a104ae14e42418ba51136219c432884710a221fc4558493091e48dc17582e9021a0e9408d849f06b60dbc3a8915b15060d0c5668ca90c064fec3d68b9d0eea18a4209888e893f1ac4b968300890705bc8e786b108f21a843678885173e17dc2c793c710ce2194440884710fe153424986e3039a0434190830284af28140ad8b7f0d6211e42798b9b0c26120c5d2889b10ce21943f1884710a2124c2479237093e0e8c1f383910ac24e4c0e68a8306ba08ac12b8ca92b1a0eb2241c53d140a1ac419c871b0d9e2214bc196ab173e2a0c1ae84831fd63f2c39b93d5159a0b7c1608fb289075304244802902e103160b780c506e6120c5d286b7140a056c23c8389159a18c4b2991d689070e34062c16f018a151436a91cf0d421b5c26e8ba509062e7ca718375159a04b4b3091951739120e3068ba5140a056c4a7894b0a8a1b5435884f30e361b5c09691cd242a0c8419681e3109a2e7429f863527f607dcbc29605159a120c97a83750136156ca868fd68ab71ac438d923b0a1e0c148f7977f233913760b78a0502b614e436a8717239e22142928b9f16ba17dcb4c8625081e219c447822d09ba2b32062c6a1239e05bcaa586b70daa11e45028b9b02b65aac541835d018a0dccb6b88cf1d062e7cb5a91d6818b1b5430986b70e8e1ac436b80c5173e1dc48b8812d239a465419082ed173a156c9fd857f159a0dd4b2840c5940a1b54b558a8306ba1c6c9e684810c26056c4a586b109e6473490a81e31f8a0bb42ad83b50afe16940628b9d159a22d41ba96d7110d3f1638d86d50a7a0bdc50296ab15060d749e68613129e252c3a386b124760c1428781d9018a4bd49018acd0c6a0dd404d8fc4aa971b545028b9b174a0e34aa556ab8a7a1c6c1b7974aaa97184c0ad84790e2e) (q (ReplayFast.packedGroup 6 0x4dba08bc6b1022d20fe28e86b1172e2de43f486b70a4e2d9c3d4d2cf22c65e9a178c7e901161ac41788b5316f21ea45cb93f725491ea635882f1022f2de404587e90d0e14845b3862f0a3a2e242658477022e2b6c5da8bbb0c6a1ea2178c2f10fd2022c2ff883f02d644d41d7835b241544d6317863128ad20fe34d808b0fd244d49eb86b723b60e2441f9357118a22fc43f9263226659743a48b830c5e149c5b0483f87122d342c681f927f644bc190921502360efc41f8b44a3b744d48ed8ac3161a0dec4fd51db8fd20bc435b9357117e44cc3a4862f0c62508289ac2f101161a6c58891db226a49228edc7e90d6e1a6c1c4927516e659740fc88af242a14848998b6b260a2d5a178c7e905e22d0c5b691f9262e0df65ab852716d50bc617887e9011617fc35b869b27ae4dac5a38b91162a4d5c9db88c506e60dd443f965d15950bc63f486b701160ce417893d726d62d1c5c8935706fa22fc31894dc85e31fa435b8b4316da0dfc8ed927505e21d243188ac6a8af5dd4a10c5211589504e60f953b18294fde26a80c488e305040728470a7af46149235275a48e49d44684ab58c5e18c455a437d962a0df456553c9a30a1d2293ac87f23921fa404586872f4a5ae49a252638fd2132c23b9274a49317fc9248ac6a26b0d844ff4aeb8c4618c457542e381e20b8a178d13d05e22dca619c6312a9d2b6e35b816f10725482538c6b116f121dea448af48fd330cc3f4808b14e244d456d86ad26fe22fc9128b9502b621da619d2630a4229c43f4808b26fe22fc89993051865498e28e93c895b7498c56d87e914e2022c9bf88bf22661ab49eb924717654f5e1be87e914e2022c9bf88bf226648943568ad50c621d2435f8b870a4e14745b292cf17294f263568b86a3531afc5234a71a35229c29d7c5ff29a9220e4418d60a6931324a10521186ea1d3a1e9c74f0e9a17341e944a5ae1e12928d4c523242246a2931c6ad163d484693186ad0fd2022c2ff869b2421498e2958c32a47f14945b25211a6262dda8f1d337259d477611a836906a146e62de866ca36f11dc264848e892f1c54317840b28ad10ce20684790c020ea438a85393006471c952886710ca2204416888f108e496c219842d0c52125c10583f701c204f42d047518236078c3a884a4a3531ab45ca4acf8bee0ea45679356a30b5fbc46751358d5a2832896c5f7075210348e384652371315e35f936a98671ab45b24be58c461d3a580c58111852bde23194d5118245623f4c6ad0d622efa2c9c5930fd12b6e3568b76959f478cb714abbaf225352538c6ad178127a692d929d0e4d248626490ba8ff314ac5b2459d88f217fca984365827246a2045c6ad0d662eac3598b7118660d9435b808b0bf2535445f91332461022e2ce83650d6e30cc062936b01161acc34d868b0ff218d44909357275e2aec57b8adb14e247744f44abb98660d94490869b275e4d5c35986b726d61a2c9eb49218d360d9435b80c509aa231443f86e1253e211c2c588c90ef616743598abb1242084426a853107ee057a55dc3650d6e0314462887f253e15fca44808a8ff31adc9b58b0118ae1fe4462887f2df64a7a3fcd35727925b145f2459d86ca18c406284d518661adc04585630d364dd43a4937311a2233c298887f0ef24a7c37094d504220fdc09f85f90b3a0c8c43687f886fb0df4b4282f185e216323d4d3052f2a23421b2c0c50f520d94a3148cb8bf25352405c8c10e511f1e22185168f5311e426a8c330d3655143e388c5117e211c91284930f5205cc9e347c78d6630cc26a954508f21a6c9ed912d10ca211c2498181140d1ea623c9333225a4f1c8e384f510e223142088531108e123c24983ef01f604e43d483ac8c5b5a5c8db93568b1b1a1cb67429783c60a5a045c08b01890dee318822d06ea0d8446597988117022c3598baf06f61acc6198ba70c5a1ae43e38b1906ea475c46787790b191f1e3598c3301162e9c35c936b0d3613549a486b10d5a1db43e3837326fa2ea45c78a07150a5c14a0985df0bce48fa3e3c6b918664dac34d86b30d6248445c7926302d65a6a2c5c03500721262045c0c518661acc0458ba70b161636bcc8a068b171ae4359895112aa135434d88c5119221fc3bd929f0dc216342c5815f8a6614c409f80e52b15022e26a8c330d661a6c045815f09aa30cc35986b10d162c645d4863724a214cc5c788710ef24d5ca6a8b4b23ba498a045c08b06cb1acc2918b8e81171354619869b266621c498680e50115057e9a48ba6811711e40af88c5117e211c9128493278e04e40b9808a82bf11e49ed93af225a21944238493030204e40db836510161f1a045c479118a22fc423922509264f1c89a80fb0222022c0af879e86f70314359837b159d27a655d979913d10dee1bd918527ee518e3598baea7ef1a6c61984d526921ae4359868b26d6491c467877926ae4ebc9ebca8517522e3cbb68b4a86f70dec8c2c6b3174d0dee359837b159d3b1625784e686f7191461986b30d621a6c345837b11621de499993570e4a2e3c5a5918524c50dee359895112aa0e2c35c874709aa30cc356869b0d0e4a7c370858b0b1a0c8418d811b27ae04fc19187ef0fea1f5491c80d706f614a40d484e71d894f5e92893f7171e146c5c053498d7217e42c39348a4eb1a6c343885110fe4f5a44dd4631135) (ReplayFast.packedGroup 6 0x239c4769317254614a495f876f2491239e98b812d06fe4a8c9fd8529263a23cc48089030d7a14a4481936b11cd4c76924931706fe14a409694df0ed9492698b92490a3a0634037803b0a2248cc73c5317a5464ab61b59684a5470dfc294928f00165e1c9be836b06b6241448c896512de25a431897aaa51f0dfc93ac12d29bd4926036837f239a04b4a06949f00da006c2939248a4c71adc35093f7107e54fa926d3f70dc1492606881ae911322ec44488c2a46741540bf81751e8a51c47f95223af7247c43bc92ed0cea4c728ffc06b00ce13a28f2c63900a2012c20a845ca3b7102ca7f51d79cde3fa40bc8f3aa38b18bcbf651b58d524c9a8c2c5a92e01458e01f960c927b1aa4a924939927224f40404d61816e02ec30895f0896b014425a4c7781e252c2638c61b0e8931be106928e98b70d749c54c4d80160dbc1804c3ba81a067c9fd4c0f86be08ac1ba884b8c62212a0cec319033a0c725ffc17f1ca52fc690788b5a3d622d25f6c5a52f1d152e360854a97d7002c38f85e90d312f4e160886294e314e4b5749e98a7217fc8ff92d48ff71fec1a448838a7e14f42de484ba36a212c33b94529097475c33891b49007495c0fd47e98bf21c9a358c21f03c11a6e11f83588d1357c405a4687a40e0b7a2cbd225226613e427b85cb0cf6475a2bed133244a11ecb2891e48a9718ac8e244cb86d25a6c9e188f52671128e0478030839f1c7cb6c415f8d0619ec1ba88032445022e005803f007a0c0a029d74d0017002c0e786890fd2022c34d815f0189002e3f48689018a002c29587e90d12073c265808b0d621a6c2518bb500a62d9a251c6b1039e128c34487e90d0e15f4432854b0b174b3c5b3454b8d62212c5cb44a390961fa40e786bb0d12132c005808b0d621a6c343852b0a96220c251863d2f41152e2fb950916cd128e60692cf18b5057e23b86bb099617fc9d788c7118a2324440884710a221fc3bd854b0b16128c8fe967d0b2e057a441cc6f00a63032412c58f0b062ec22cac0471991073e3f48689018a073c00585950a462df22cac5290015152e1d385950a95167631b9232839f1a24005808b0d621a6c0e7859d0a522e220e7c9e90d121fa4045869b1106135423c8847091e0e9c24992a526fe551499988bf027221c4912930d278e0394b7e80fb02221e94412846f0b1e073a4f4c6890116219446292cf275e220e00586b10a5614a45ff40538d760f1431580528d131a24425c52300151a260058b6d14e2022c9bf88bf244a1806295852916ae5f345b54579a736527a08bc6bb2499002e005811716f50eae1ff83dc86fb1804441925a868b1844a9a42f1838e090a08bc3450fd24fdc1be808b0bfe535417888c711021a6c462884710fe47f437296550a960e8c36e867b09260734190810d05fa0d6c08b86b10d5a1db42bc800b171614741d545798d161a246f397c5260e024405a4117811617fc178800b0fd21a6c4f4811717d6571435c88c510fe4fdc36e43458af2002c5c5812d0fd24fdc178800b0d361a1c42588c510fe1b94190831b068a0e2456c434590962314096800b0d0e0c6c1bf8b23045a0bc4096868706360dcc3f4837d27ee002c34d887f0dba19f442588bf22d20d145e2c3611421212e425837c8af3022c35887e900160bc48fe88b10ef215e42fb94d51785212e9bf808a8af34dfc63b42f18fd2022c2c7800b0af20df41788bed0b0631c461d85ff0afe4d5c02a88c7189a20b49f18c0f1ac203122bcc08b0fd2160c0058bb70d5a1ac43b682f10d661a1c31a857f0af22674956808b0d62145c886854720e6467430886648aeb17c421f43ab96f62e649898b6885e30eac045837d0afe002c2ba8b7b17324dfc17888bf171648949f192cf16d11f56857854720c115d604587e90b06002c5db43ab81161fa42c1800b176e1a1c2bf83ab0af218d42ba43ab875615d63f4800b0d665e0a1d5c6b3133a10642bf86890d0e183c31a92ad0aea19a422181f90dee0974bb2437d8d62002c5e1437781da0a84bb242f180161fa404586b30d0e4dfc462887f23fa15f4bc141cf89aa4ebc46288470b1623243bd887f118e22042ff929f0a965954372867b074e0824249815f00121e9a08bc6b116a6002c5aa8b43039e13cc08b4255877e22aa0e7c523168d045e04587e90d0e18f49bf88c5117e5e54912852b0a522f149678bd280bb249c48c837b11b5015626583a926ae212c9c340538b06543a00bd6d5253a4d5a005c7e9022e022c35b800b0c5e4f22005c7e9022e022c005918502dd002e08b808b26fe1fa435b8117117e44cc3a486310b9a1d34464877b118a21fc46387e31102458c178842901161a6c00b849b00162fc429094128017002c9d64017a2c60df2005c01700160174029805509b2057a00bc59704125952005c5ff06461fbc3f887f50fee1f543e6880d104a0ddc8ed86dd2caa152c26b80370756002c00b8781039e0d7c8fc853501c6037412a51f981ce038412a51db8b2a1b6c298853301ca11ba8b1c7e9022e022c2ff82f108521adc34d916302de1d2431780c527ee53549ba88c526e614c443f80e50dc21b7409f85950b2e0c8ca79846ea2c7022c8c28116a26b4a8c237483fa44a4db208bc6b10d5a1fa41788b79107e2e2423b808b09962b6c5dd8117172e1adc3a3876d17461ea45b397cf0afe))) (q (ReplayFast.packedGroup 6 0x2dea2e7c53d0a7e088c2de836700fa10145d291ab2ac902be057832f178614f45d786a30bfe14fc5db80af06422f042e79344991332246c2842b1b114b36ab98cd8a4d731fc68b824d1a25207e2a1854100da5cba3dcc1e105da09fa18cc189063d02be057896f103e1ee40f785e10632516c90c956106e2086482d5145843207ea698d2cd197d31d6202888298db0854900481fa4520c66057914485af01e403b8882828b35a46a0824d192502be01f81ef0d1e14f42a180af0436078416a92011a620c62057cc75015e073493d82d703de17ac29e8543028a1ac4af483570a7a2ebc5e18b232caa207c4628bc525a905162f085d90eda199a057c1ef0d1e1a2c636870d0b6a02bc63a868b06020514ab040af83de1a3c3458c6d0e1a16d4ab0868f0d1631b438681ef24f61c2c331853d0a861ac42d980af18eb0be416b853d0d162ebc8d98bc2815f00fc345830101fe02ba636d27b05ae07bc2f085e90a7a17642a184c718da19a4914943702961684a2184e3088631d2636c03f24f61a3c2f0853d0bb2150c34585b30b6a1ac437f956d0cd602049719228936709f41b842d798da4db40f7868f0d1615fc9db870d0dae49ec2f085d90cd248a40a593c309661684a2182d68b4314f42a1803f043649ac0f042d78bc217642bf81ef0cd249ec325853f0a86168410a81fb05ae022c04045a1936615fc2a792290d1e0c640c885a0896714fc2a084b307bd4f0e347857f276e1a2c9b6870d0bc217640f78669245231b436b8bc30c9614fc2a1807300fe0f94271840107fa4f0c14f81911a6216844d94d318a7e150c14f922924f61a3c29e868b271650dc18080ff034e067497845a1842249bc6b9813f1a62011ca098d3d1a7603942b285a0a827151c0e18d9d1b360394a4a4d319a62151c6a753c38bc217642bf81ef0cd21a3c2f4853f0a860c640f181fb054a425c29f937f118e222c5db8b8b0a962da28a2c68b2ce902be8f385d90a8253940579144a76f0cbc9b6c53d175e14fc990cbb70b062f02914c68f0a7e150c18d829f28b535ceac88d128ad31b042b443a786b606046b9960b19ad07be0f78321177a14f429f8543074e0cbc19585b727862f0404181e11a8a020c547853f176e1ae429e8baf0d3e18842fb83a70bc217acb34950b03c60af4160824d15b2325caed82b48ed756c46e441ef8d1e14f429f868b03de16dc76a876b0e1648a420295ed063935be6a38d6f049a326263acbaf17862dec5c58b550d464c823b5c76b0a7a07bc2a1868b0ede020c39b86b105fd228629e853f00f201dc2dd476b83de14f429f857f177a17a42ec8baf176e2e942fb86210ed64db440f88a10ca6119463a536d96f614f45d785d90bd2496c63ac43f16a91dae29e876b03dd31ae29e876b8a8259321d5c53f0a820eaa0f7cbbd0d1e1a2c0f78709276d07be5de941326da1dac34581ef0e6e0bfa0f7c53f177a07bc6368c6b1b9131b629e8bae83df2ef436b81ef074f14f429f8baf0b022eda0f7d413177a31b465a83a71a5607bc6b68c7527932b641608a8e98eb17842f58389056d07be34782df01e60b9c1c481ef06310e9e0218d8126da3514104803701ae04fc29e83a7175d31b66c0936d1a8a082401b94130a7a31b46b68c751a5604fc0718baf12e20e9e5bd91b107ca0e9cab58da498eb1a3c0ca955898db0a9416f4c6b8b1e160463a476b8a7a14fc9e4876b1b9e351ca128da70a8e31ac6365425aad601e403f8dbf05ce50863288d6ea8271a3c3458083275e020c9e18bbca7931a3c34593aea7871dac9dbc53d0a7e2ebc5db85812e054ebe3b78708854b1a3c15282a106314eb69d69200a6db1a2c9b68301156e516c1099560a71714f42a18265270f086c0f0536d8d1e1a2c9b6870905f22ef429e8543270e0784041938aa75b17842f583892ac2063c15b538b8a7a1a2c5d78bc11786163c8d95387842656529b6c68f0a7a4db43b5808326eb4674941536d8d1e14f42a1868b0e1a1dbc04181e1233a4db418e536fab6637225eccd2b17b2345a9b6c07b00fe57b2993cd410a8e368298ec44507754a6668f8c8b1a02037409c9298a51f1c2c20292c0a0930414824525d8bc217ac92e9200a4531a3c29e853f0d1616dc10c870b229710142dd4d59ab6a3562316c62d174130ae2ef85e70ccd18b60628c2a89d7486c275921922960dfc36a928d0c5a07dc97a800b284923ce275837f0daa4a341d2462da2960dfc8e682172f3a0dac294928f263a48a41bf914b239a085c47981592f3a0d3c1ad84eb24320c840f1851d0e422e645db8bc32cd21ca45de88bf244a2dec31696992f962d52947d28f177e4c74914914b06fe473410b979d06b64a3c28e8b9516ee2f04394852b117e5d745b2531da51e4c7499386a516ed4c9e5df931d8d421a745bc5229a4524c7435e928f0a3a2ddc5df936b17294c7691486bd06fe452c8e682172f3a0d6c190931d0dc2491c467877927ee1ca45bc531da4525464457531781e65a82914cbb506fe452c8e6821711e60564bce835b0a3a2e4491487288ad7491c8f5856aa4933ff4715824d202526b60628ba0921b2b2c1608a8092074154892852f223d23cea06869b03f523b601781f707b9239e28690be89d70dfc28e92a30a52239c4d6812d27f626a435e8629262e26acb42835b11da13ac48648ed8a3a) (q (ReplayFast.packedGroup 6 0x14fc2a0879f0f4a1eac91c83e507d2366cb3183de80130524086868b00120c0a0c7c5430a8200ec25140099b3a063c01a84b3029235d409d819b1956010c3bf928500121e94026810d0bc217ac29e85d90a86150401f957f1ac6044407b800d01f600c4680808f1916029c12286b1233a36943348d4f056a194414589ec833700243d281491aea56f40cd8d00831f036c0728cab031e347a004cd9d0fa2002407380db0fda358c403ccab1a9e1f5e10a82a185424802004c0351b3a12cc0a48d75027648e400481490f4e35d2259c3e507ea0fa42598d9e87571f0c3f9813b23310c6639b8da68597083ca4541a78e06369a0a4c1490f9a043401a86970a8615046ce83ab0596353c02387ed100e358c10083191a3e04e498b8d970fae0a2c655804b268626dc01d808d034e00c24dbd34306320b2c6a788071ac6080402383ab006a322c4db9298a687201c6b182cb1a9e00d402381490f9a1fb410083191a3e04e46ce83ab262e365c3eb828b034232aa3ebcd9d0fae0eac99d53178402011c144933b0faf1f5c6d34319a93e201c6b182cb1a9e4c5c0a487cd0fda4a1434780ef01d6322c65589b7010a029c0bc83191a014c5e1658d4f100e358c10081490f9a1fb402383ab006a062c6808191032a339c6558131274657924dbc53d0a86091412694511a71201e40394571a3d201e4038cab136e322c04281490f9a0b2c6a787ed008e0eac6ce9285006a04e4a9f817f1a7251a40ff87830f861e5c060845f037126de4038cab044205243e682cb1a9e1fb402383ab006a14f42a1943701e234e40ff89b704d65f7c16e8d01050a0224a4f8d1f02721e0c3cb80be936f150c29e94371a72201c1658d4f02921f343d085e10bd63614a1c82452aae023c68080fb02f6044409c81311a3e339c98b83090575201e0a487a1009626dc68f8139100e00ec04691e701ee55646c281810221201e01a82cb1a9e05243e687ed100e34e40ff83ab008e26dc68f81390bd217642219343048a020c94c85151b414d0e69c81ff01da088416e82852685201e025822102924a1429e8543007e0784a1b82ed048a322c6c2818528ea201c0988d012092339a4dbc2cb136d1fb66ce853d0a86039c06d80e11ac632ac64594372ac634e4122943885970eac6ce821724020b2c07380db1ac60a8465543ab87ca5642165c2cb061a339c0989597006a48e43d88ca88597085c90082850a7a150cad987b30f621fb43cc82cb1ac60a8465597e10186322c225844d286e366c69c83ab04163692165c21724020a1429e853f0a86081c1078d391b4a0cbc0f085b7048a192c16541498f5a56cc0a455918a7a14fc6ce83f50a9e367c38295f68faf14f429f864b0ca2369438085b68293353cad881490272064c68f41498612365c3eb80350a7a150caca81491b4a5644ad595ed038634e401f821d03c20bb49be8d852b8a32ac06c80d52b695716026853f0a824124680833d163615946cd934788b212fc1f14149a68e0c246cb8149009a011c3eb95c51a72070caf6d4cd035232aaae2c2250a7a150c01f808107ca36743bf80e101ce56d664594371ac5565610082051ac656546d253478292013429e853f00f256d40ff8201040a34e46b18da50b424d1aadac0d300f2011c29e853f0efe56446d2832f2bed56c63d695b0ab670c34ad8cca919cd56ae02382050efd565e02380451a9e0c3467355958a7a14fc6d3870106cd4d0e0238d3924de070c9a1559187ca14641f684b38966366aabfc68b27160c02ab9c26b05bd558e0469556aab3023405a55458446198c2dd553fa716180c6c282450306029aa9dc5832b5554d6025804f057554661ac8370a51f17a42ec86f70886581c05a52658d1e14f429f868b251e1c221d3c3a7009e17842f5838324ca0e9aa87c03d0a86150404a810100610b2694982c8834f069c085550b82fe3202a79c7bf036d537691a806509c152563519314a7934f245de5463a8c636a2a29d4531a41513ea2783f907ee36d2a27d44f1b89518e6de85651aa5515e0a991aaa8a734542b28d2a9b6736cc6e747918bfe1a8c3c8937e8a330fcc1fc8d9e87bb14fc2a083df0a320f72a12c5e10bd2176437b86688af317a42ec8578a82734fc2468cc09b67356c2b28db2874f0e9ca0653b78bb217acaf785e101020b6c82d4d739b9e369c2a38d46978b35cc69543a782ca05a48f341ef96462f145e140af815e0e9c0f787670bc2176433581ef074e14f405780830a861a2c3b392df03c21a2c1978d3106054c86b03917aa5c710143424d31956e48a24b9cd31116f05fc0ba8cbc8d0b088c44146038a7a150c9c345cfa93e558a1d3c53d0a7e2ebc5e09321074e173c16b92e3015e07bc2f085d9074e19ac5d280830a7a150c5e0853f175e4c842e786b10d3e2a3c3018bb712e61a2c50895970b7a01f420181bf276e1cdc17f830506424d1445b88810a9a4f0c3e986850496094491a8c84a787345c1258d1aa76f17a42ec843f2aee02ec93552e3874e14f45e0853f175e4c84abf85cf8a7e2edc35c853d175e1a7c0578083151e180c0f785e10bb235b433385cf098e1b7445b88810a9a092c9e145cfa5c637121d3c5cf0a7e14f45d7932103de17842ec93b70cca02bc508954d1a560e9c9e1cdc90e6e36429dbc5cf0a7e14f45d793211b8a4db65e092e3a7ee) (ReplayFast.packedGroup 6 0x1a4c345880702164be440f88ef80ce06fa403c0bd0082013452b47f58a7a26723f6c0090f7703bc0df83dd80fa55aa192c53d0012150454f83b8831f14f42a0808f08724e64b1f4105809a04140c74005831a0024a2180bd001217842f4853d000a267422e40059a4634941fa83dd197e04f419280db00121a3c34b853d0a7e46b4690844d0f76063c08284c519ba12745fb8bf918d634ac2c280048f770f7465f8c7f030a346c69385010f751f4629e853f181630242c0858524d91eee69687958e6e14422bcc7370a250f7618c8008864b348c69280bd0bc217a40268051015e337422e89811a410c66080819baad601f408c41638a82002429e83ba814f1e5405340af8d1e1a5c02680510989002629f8541015e13cc18c8da10a0234040048d1f02c614840cb819307c632ac6738d9b011203f43dd816082c7147405740098012332c0b1819a834f080c192416382c6367c05783190a3a069c1ee8d9b093a201c52041a787ca058c6cf80af1b421404680853f0a82367429787f50a420f8c2034163815e002466581510a3a13a40048ccb156e339c8b780f702c61b5c2028da52c36069c6ba43198012332c2bc8d1f029a23bc05787d10a0234042f485d91916110c0be8d850632145a3e8c5791a3e02bc2f48697037515e66d08da702c602bc2808d0102ee36142bc8175191636740048ccb0fa2367c1fa87ed03361fd60a080fd0fea052442b958e8feb14fc2a0849b093a59246cd47ed8012332c347868b05de1c323e8c009199655a437f8703156e45bc6d2854f1aea33a401282f9042204fc05a926f1376358a2bccd9d01ca1b5c0048ccb1b4e14bc0d98d9f2ad21bfc3818ab71b4a153c6ba8ce905f2084493791b089470a34ad0416382c6369c25187ec82c7058c68f85791b3602bc28e84e71b3e4fdc0048ccb156e339c24e8807182915e60b18d1f094602bc0048ccb0bc2176434583dd2ad201e41ff8d9f1b4a36742978a530a321b6c3328d7505de1db46c297730106060c8a04163894602bc279853f0a8214840cb818d0332064c28e83e3195634046cb8ce71b36022407e85791b0a0cf40b187bb8f761e642588d9c8af31a5c2f481bb2772369a251c523015f15e40578d4f1b4e1d842514579815e14f429f86d71b4e15e42db87631a9d15e60048ccb1b4a1f446cf86db1aea02bc6d3875b13da1a3c2f58d9d0fea1d8c17795e7251a15e42898da08af3367436d8d750012332c2f485d90af2110c68f92350a5e3404529815b162d1fd60048ccb0db635d40a7803d0a3214bc68f81bf031a272c03c807700ca03cc07587f48fa302bc6d3875b0dae1a3c6a78885136e557a057c0af1b4d146629e853f2b3102be05786d70ee202bc36b85191b421f446a48da70a7a150c04186b11a721b5c29f83670e6e358c6c2824b13ad1f466d087d123314a6607f91e6a33302bc36b8d498eda369a28cc5191b4124b629e853f2bb9146605786d70012332c2f485d90a32559c288916f00f2020c287802522f6110a28ccda5015e1b5c0048ccb0bd217646cf85190db6369c6ba9597029e0bcc69c926f041624b4a1284430eda020c3d2492d815e4fdc3258513010635244968d1f2332126c296844b286636728ccc1410f0a034c06e91418176322a6a4c92d1a3e201e2978d9c815f369c6d080af0fda1d9c28847ed8eda128e6d080830012332c39b8d85141a1fb468f818d100e34040be8c8a815f02bc3b88da6815f369c25180af0a7a14fc5028a09140e282c31492470bee16044698da5111a228476a86ff0ca606fc6cf852f1a3d24b60048ccb007a05340c681bf032e066403c807700ca03bc07987f5a4ba2fa2251c9ed0012332c2519141125a32ac3fa8d491a9d1fd602580091996543c68087f5032e347a8a0c68f0d161c343848d4f136f36840048ccb2c161cdc2878d011b0a26dc0bb8d1e9a9f14446d0492d925a369a6a4c5d90d160bbc39f492d8012332c49682ef1b0a1dbc0c680831a3e53740c18c8a925b0024665814f017a00f42f58d0102b61fd468f81bf033201e403b806501e6365c92e83590562358c1468ab28feb05dc6d091411b09128e2518da68fb71f6c3fa44a39daa2284aae85e10bd214f429f86ff0e02367c6ba81431b3a0fd44968d6325820ffc54f8d9b1a3e14bc2518cab08ba3522251cd9d01ca128c0048ccb2a1e353c68091b102ee08246c2938b1a7124b66ce89ed0a7e150410680e7125a32ac6a791b1009201146cd934719cd353e2f4853d0bb2150c019926f19161ac4b0880832fd524b66ce80e7041a002466585e10bd214f42a180bd008646c4019926f19161ac48b192351b361174b4d8d01089a056c49649ed9b4214445018da10fa31fb468f80091996020c4038c8b031a34040be87d0936f00244db8cca8fdb020c0048ccb13da322ca6e87ed1a0127b60c187d0936f17a42ec814d273606fa403c0ef22f60094a5d47ed82ee1f4618c8d848f4b57648bd44db80f651c2259c04b2a1d066e55b8ce68293136c9fb84de8013066c00481492b76347c6d081811b0a140418c85108293052464580ef0b9d05260a4819b001205e4680817f1a3e1a3cad644a3808e010c403419b829235d4086820d0412358cabf8d38801336740a48d750276002467380f90222066c07392291ac5066e07c80451b3a05246ba813b006a)))) (q (q (ReplayFast.packedGroup 6 0x1406e80330f8a002429e85412ad60eec4ce807d085251c476c808702ea02a43c68807291636ac2978da8900f043c1088bdc8f93083c103820d1a8a0bcc6c0476b815251a40438cb10966341a150c2f3072634ec24e830d19bd066e64082f3190d03fe004853d0a82176407f85e92639043e108820b1af20bcc69e40ff800a03fc0728db881ff0a846e4819b0a7a002434b80ff133a001416782a1289e55dc3478dc119a636b401a80490ed6342408284c5100e043a3b5c53d001203fc4ce8dad0092334c01a8dc11b72066c00282cf2aee1daca5b948b211e08146be830d1aad043e29e853f148a043c521476b99de201c94d419b801203fc29e899d054200140cd83dd9a1205cc669419b8d2e1a3c08284c5155e066a087c5850b06043a0cdcdb90bc2176466981811b1a5f7c334876b170903fe1ee94710336001417780ff037334240bb8d8c81ff17640cd82f30542513c00295770bc203fc3348c0903722adc5fc41b98bc2176433482f3000a06e4635839314a65844aed842905aa572422587c91b71294e6528a53194d31ae3eb830d2892327a604cd0d1a0e33dc0a080370416294c67c87d71942010ca934a53806e302207fc2a101fe294c6864c09808e549a07fc19b05e60a84002957701fe294eb86955e9223013494c40ff8012513c00280410a8615046e28c090282013407f81b90062023465a419b80120a84a2780052aee0104347853d0a7e150c2a0868b0e1a1f14488819b18d6557c02680ff1a1a00c40468cb514a606e414294371ada5dc46ac419b8012178429e85d90a861a2c0cd4911854200242f0853d0bb2150c3458911033719a4a1b819b05fd244600287c50542513c68481771b7237246be8d8d1222084417c80b504d6350404682df006e32cc14280432746122a0cdc0b5004a066a635d5d32abe302600280090a7e33cc511929b093648121eec3dd00112fe60a0813319d92f5e02480471aa12abe4038dac8f8b050409f8d7a8373010c00280090a7e294c0dc82850f7e1f143c99435089646b45569239006e34f42588d3a955b07f4900839294a75bb42454a4181ca2f5a511cd0d1b7a33cc4ed96c6855b1a3c29f854303f60ab418d49db9b8a33946d849118d1e1a2c38695870ed62ee23e7c68f0635164639b8772800b00245118004854331ac004409581fa56a2002c005001214f42a08ca32c9a025209dc53d0a7e551204acd2b0542344c10580370096010469183f7012a510c692813b1a2e290407385910f9e4d4466e80ff23ce0234935830d287234522c8c4b319ea1e34693853d0a82575c1dd8c7f0852021cacf413b812a348c02580410a86150409d80e118fe023401880ff2452025402585410a860104691813b01c231fc046803101fe3374a218d250fae03b434786970a7e08848cf83fb1a42514c262849d170504ee15087d7012a34540238d2b1a460fdc689820b006e04ec3c087dd1a2a34ac105853d133a514ca25413ba886349409b8cfe812b34ac69183f7197e294c63f80e10b22025409d813d1a324a2c69240958542344c3eb8d15008e34ac1058037008214f42a0877f250a025467a8bf72c9d02563eb8d150096150c2a08095209200c466e80f72f8516466918a5318fe038465f8d2b07ee0a84689820b006e012c020868f0bc217ac29e85d90a7e150c3458d1717b219a4935827d155a2444557953b13b6412466e81310b220a14a21870d066a33240fd8d1497ef10a41dd49db98fe25cc4ed4a578fae1a3c18f4a53ac2210e46934a419a3234ac347868b098e1b6c3868a40854334ac1508d190422348c1fb868f0a7a150c2a0868b2886349438681430db62904abf94372716180c2598c7f1a3609141dd899d19ea03842148d2102fa01248e14a418bc217645ec866917710a866958d230a7a150c10e82f303c20bb465f94431a4a04f469382a108725842150c0351a3609141fb85eb0bb231fc13f80e1030a51d4ad582a11a292896112919e8f77178429e85d90a7e16dc342866a864b1994adb40058012001419287ba94472a7cab5498182625072471c0852b411eee29f844b235a34842268d22800b001400488e30f7614f44ce8d208f7714f42a080092c9a02f42f085e90a7a176429f87bb029a1fd422e8db1145628a42c08a2d235619a23ddc7bb0fea33346d8853d0a822604646803513da0fdc2f485e1017a117406d80430a7a14fc2149469288628ac514878d1b56161409e878293db14f44ce8da8936f14f42a083bb1b7210a421c9469191d238e1df8005017a17842f4845d11c60024a2183bf0a7a15044f6964d136d27b669283bf0d1e1a5c66e84c5093a28924dbc53f145614f4514868f0d1634aca298583145e0c3438648e380121eec4714981953e0eda471c005031a00241df85e90bc202f422e88e300824bc44c0868f017a1a5c34588e300821a4c0c992f893030efc34786970a7a1504a2180ff098a28941dd8a23144e10a426494611921201e6e0849d19dd1fb61af87268fa3092ca1c4005801200143f687d1293a349a3e8ccf5008602f434785e10bd214f42a0868b18fe00cc4b980d502fa510c68d8d250fea0bbc81e8d2308ba34841dd964d1a321c3422684291a56050c36d87d08fdb001400487ed100e55ac03c8c60903f373ca108dbe900f002405e85e90bd6027c020868f0d2e) (q (ReplayFast.packedGroup 6 0x1556a4481f90e0a0c5a28cd7330aba1aac2df446d8daa002c0e743fb8d5e5eea1ddc00b2f0d0e4e118861b2bdd0d16027804d0d220c7a18cc04f009617c42f282ba859f0e44030882728e60f1a156c3fb2ed10a860b2940c840b00cc021958283a719441fb933a837b036c3f541a1801658120cdc133101106564d68a3482c709749bd4057811a015c66e816301a600141d185e90bb233ac06d8c9f2c22576c21f81bf029a065202bc0d30b9e015a0cac06700761a5c04180b10a22479c0b3810a80af058c046853d0a86065467a80fd00ad06560468d23011a036c0738ca31a2e068452b40579a46036c0738ca31a2e576ca1b8245011a344c3eb8d1500ae50e4a5a87ca831f001429e9413091a4fdc66b8cbb0a8e31120b1c16301be0354070808d1a4632bc6b287d70d1e065418f4163811a31fc0b1819718f1058e0b1808d18fe034c06c8c85037e1a2c0a9957f0605058e0468c7f029a034c0df408d948206a40468a410fae1a3c0d6831e82271f340e9410f87220f1a07fd6f50239023607180e51ac901661f4923880130fb491c40058012510c004853d0a825934002853d0a7e150c089808d03fa043c02c8dc502c6083c10582051ace3554a1b82ad033607ea02cc00901fe14f42a095d700b1016e29e8543135e50dc1c94059811a063c102810f000a01646a9852f00b50166002810f011a063c105811303fa083c15082ad00b20c340de42adab824e2ca858cc0854317ac29e85d90a861ee469941bd8a7e150c0fd82850fae066c6608c8119be3294bf091551951066e29e854303c24e2c19783452abd016e02d805903fa14f42a18cc319060e4c0f0824502fe066a0c7c10f011a016c02c81fd022603fc002853d0a86574466b818f03c20bb41228d9103021dac64b819ba8ea584a0c7c059000a00241c98aad1a8a0a14103830d1ada33cc3eb8ca9196a1ec42aa87991a1a5f840c78c96821f0234089800901fe001429e85412bae0bcc0a7899d072651c41868163021e574464b83191445043e1798393061a0164105810f19020a8466f8cf70a5e05d494d41639b8a082c69f408d8226002407f944f000a14f42a0808d1b6a058caeb814f192251c468382f5156e33b20b1c08d148636ac0b18005001203fc6da80e51b8a14f42a082cf19a200d4a4587c3077610e40de8c9082c7002429e899d02260c843b5819b011a324400280091b6a0394a2787f502c610a4ab582ad1a0e0bd44038ced0f1a1e0c55b82ce855b513c046876b1922044c190819b0fea058c21480051b6a039403e9471059e56fc3bf817f250a1e84156408d801203fc002808d000a11b40898009289e290c3fa87c5028214f42a08519006a1dfc94283bb001203fc002852f028210a421c8c8f02fe27b4a3481a3195d1466002846d0a5e044c00480ff289e290c3fa8141064214f42a095bf2bae053c1dd88fd0336323c21484738efe4a14403446d801214f42a08bf7001203fc002808d01fe0024a2781130f8a290c23687f5000a0504190859f0f22066c28c877f00c24a14420880708e6333447a8d0288e7217c179814f2ad623f4a38807900fe11cc2268cf71942192c3288cfb05ce1f5c172824519f20a142c4485f999e32f422681a3193914663fa800502820c840cd80611082217c43685188f235274004459f81fe0024a2781130f8a290c23687f5000a050429e8541006a01843c1884110be21b43e181bd2bae146600281410a7e323c6468473089a192c3288c79190a03b411082e70fae0b940a48519048a020c6418285078a16242cf879118c906f6002817f037911b63fa800502820c8400480410a7a1504ab583bb00d601f421c8a6703361dfc0309285108211b46d48c8f100e23f4682817f015251a40038caf093a4124675480782ea587a0cdc035006e00cc0cd8c7a8feb2f5c1868ce8811b034c5208a67011a58fa3e2c0090a7a26740028dbd01ca57440a0944f1b6201243b58c9700660c64a93476b8012527407f4113801203fc29e85410ed6044c3e295d7192d1f1600480ff0ed6044c347868b0e1a001429e8541077610e46488c8f190e1b6c2978ba08ed71a3c2f5853d0bb214fc2a181fd0ed6083c108820b040a357469a8d4b03c24e2cabf8ab719b51dae6c0820d041235b46a28d312afd044e08980050f8a513c3b58319000a037401980090a7a26744038db086330014004817f02ea335c18c8d0c8ed70014004876b0fea05fc0ba8cc7063233f23fac0090ed6044c00280dd00661f14a2787f51aee201e02495268ed7044c00280dd00661a3c345870d0f8a002429e8541100e26dc668956b0776267403e84291b5651c4a458d070f1a05d43b549b78db62e8247ecccf28e23412403c113000a0374019868f0d161c343e28009289e05fc3fa88070db623f4a934807936e36aa089c0050f8a0024a27853d2ba2201cadf81131af626dc4ce8daa936f0844002817f01ba00cc004804929161e34019877f0f4214f42a083bb08520ab6054800d0221044e00280092ba2201cadf817f01ba00cc347868b0e1a1f14a2780410d2e14fc2978d790db608444f68a431b520124a45877f0f1a1e8408984c9136e55ac657806b00fe412415684c528c6311a089c113033e33aa521c7f5001127b6002817f0012037476c89ed010e00cc29e854129161e345fb80a8900f) (ReplayFast.packedGroup 6 0x37440341a182a2068248cc32f00164cbc18183692339244e2fb86bb09a25422482c6bb09a25482337c5f90cdd2136312888d106e11844264901881618942274869851a0a2c84247cb9d6a3aac1448ec68d5f1194984922510de5a8a129c5fd04520b0412946159e5205fc72d45f5805200b40b8449980160da417f449182ea46921fdc137026a4332182c00b06090a7e09b811e80e711942308b2a80db126433a849080bb005c040886904461c22020c60b0b5a428201fc31b053e0c7201ec6a5266e59ca00bc05d12de005c01e86a30bfe01ca01ec03d124e010401f939312a500fe01f804100da465c4a9406d920a0fec95d801706be240400b800b12a62594305869d12be1c9c31382c100da231a1fdc017007e01042fa91970d5d00f602e896f002e4aec4b2869d001600f401f830506d2241430380728777175c3af428f8bf60a3414788632dfe2272045c5f1088501ce29485230a561f2c499401792d2005c1dd4071a14639141289060802f244c1fd801700e201cc1b792b301161d843b187370b8224644a9890512ca257c2c782c12179022e045801706de4acc48983fb00e201cc95d85c10c1a18dc335408ba576244c00b836f2566185404583fb12ca24644a9882512be241416090c0925f1124287457b82fe05cc704408ba4ae15ec183808a922b13447f7491380ba25ba487c73720311d2e00594fa8bab1c5c2ea46158c1a18dc333455f881e46fc967406f82f23eda036c88d007e0104b99855f0bea596202ec61512020174114863100de01b4038807312260fec1dd836b12a6249c1ba874b115e4aec4b2808b0d6e1a7c19086e127ee24e202ec05d0775242630686a91211017602e890f12d1244e02e8968921f0dbc48249098ece1cfa480c01712311dae1ba876a909718d48c2476b845a212a02ec05d0ed523ee35291e280bb23ec00b805c91f74aec1dd808b06d20d6c190801712ca241499a88c510fe59f4951894091b71a943029337238d1b7e918859fa39625222aec8d3111a5b2200bd2bb002d01562ff86a5280d00ee3118654803f18342cf401d8d4e10ca00dd48903f21c141c4943e802f1dac00e801f0036259435b803b0082005c9eb936b117e44cc0b791c50aba15fca4489cd13522614be2897907520154002846d1345157600f801b12ca1adc00b88c510fe1a7436f83210115007600f8017117e44cc9238017117e44cc2ae801d2e4a256a00ec965003e005c45f913302de00742bf91c5118a21fc4c789c1130647f490f89a0802f006c00b860712ca1a74393861586b60eea2aec01f12ca05bc4af401d807e0104a4489cd1382182c2ae4017920a4afc4af8231003e006c4b286230bf2005caf7835b075d005e3b5801b12ca187430b8953002e24ba00dc969003618544b2801d125d018e89991c4803b01bc036807100e624e404583210d3e007c35b803b00824fdc56d86e112be22bcbe29133238a24ca00dc90100e6006c037807100da24e200dc06307760dac00e801b02e20fec46d8953007a00ec02083a91fba1cdc01e803b00823ccc73381791fbd018e031806f00e613c4036803d007601041dd808b0e6e527cbec92cd09fa5e14188896527ee3d047c68e7501f205fc06e819a80c70fec01e803b0082018c4e288fb07523cc47328185014a43741b7891280c701bc03984f127ee018a480c909003e27544cd89ad27ee601c4e892bf12022452484c06f00e627544cd8429007613c49fb85171ce12406052890091fb10349ac486d808a4cb242fd13b22924712404c67b2461158630585608f97250433789448f8b11eca7e47b988f617e4a7e47918bf21caa00fc01f12de01bc036807100e624e43618529071e22cc29592d30ec2252c4a0893312be25a4372c5f915ed163678297071f3514663b093d4872737cc77d81751dd5007e00f896e80c700ec0208392803f018c00f801d0036148c0b84393ad96441a00fd3d5003e2592043c3c52375007e031801f0ec64afc1b883ba803f257c3b580c50ed600ec00f804100e201cc2c68865118a232c04385bf0b820fecb1b89ab08f2471c27a897b08125c2a043c76b0b1a2314465887300de01cc27884d50726163c7f6803b1ce6021c01e8f3f01f605e402091090a6614c409c9621274a1e321c9c03b007e0104a4485190bea17ec2fe855d12ee243c4e483930e6e110228cc5190c2b0fec4a9451980e201cc4e789c90d7254a428c846512f516363b5887f0b1a1ae42c3929e8b1b1354350858d0c2a15fc2c7948913820fec4e746158716045c372832112b601c40399489225e07e42e0831707f612fc4d2458d80e201cc1c584d50d4217e4a6a97f311921dec29884650f22045c37283210f72522489781f90b1a170418b9733097e18544ba47b9930a14944d1479180e201cc2bf858f2912270428c89788ed701bc036807100e624e2031c06312dd1abe2ff8607121d063e34e952c80c750340cf818f132e0e143678c3b13221ae4b42835b00c6007400d801f00820c6c18f832103c65bbcb9889091336181c34e87272cd223144ca887f268a1b7c4c7857f2766473a0c7c52300de1b3c1c2940d033e5cc40058c3b0c8a4fbc11d803d003a007c01f8073034614a415b84e90a221dcc24483df0cc6546c0c78dc0814f021406a80a72fc1167e3b397dc8a3300fc02086150a31))) (q (ReplayFast.packedGroup 6 0x187e2e688d5241e2f949f9859717621afc90f8b848b9b23545f293f30b2e18bc31886bf15e2149c56f45978e22187c2e688d50b2d1c462e688d5241e2ed22cbc74d0e9e1afc2cb461f8b9a2354a0288c90c3d173621988d5280a483c00f8bb3003e1d3c318874d0d7e487456a8b87243e2d92219c5cd0e2223cc39b873b0eea552421988d5241e2dca3bac8d508661dd2479c7110b9a10cc46a89090ee921de0ad8c5a8eeb483c5f28bb1243a1d343a78bf30d7e2bac90f8c1a8e231dd421988d5280a483c60e8c35243a1d3c5fa8631243e2bb230fc74d0d7e187a2e6c8d527fa2354a0285cd1192187e907921d0e9a1d3c33885c30c621c9438845cd91aa2f9446485cd0eea48743a6874f0ce2170c31887250c3e165c606921f18951dd646a93fc8c3f2c24571908715e9173646a874f11aa23242e185cd27e21d322e6c8d5241e30dc219c4f3086614422cbc6310b5221dc84392c9270110ce23c88d50e9a19c43a785cb09ea219442396eb0c621afc35a921d0c3e17342cb8be5280a24242199405241e302c2938c46886710cc3ba815b145e291c90f89ee8e232c2c639461f91aa1d3446a86bf17ca483c5d8921d0e9e18c45b18b85243e2b4a2e6c61f11920d6c9ed859702b223545f29405241e20041e9874d0e9e1ad435f85cd0e222c6c47992c912451c46a0284f3281a143c3078ab50e221ce439b8abe956b143c8f2860f0e4218c4288918f0e721cdcaa48c6b15e51736318844b17ca483c5d88ab90b9a2af230fc35b11aa2f94400861f15720f4c9ee461f86b62354a02920f10020f4c90e874f15722c6c59792c91569165e2cb8ced1572187a55fc36d0e4218e420a97cf260e088c16e807901da1bdc664845d2ad612f255cc4f306d6144230fc8d5280a483c58d8be5243a1d343a786bf11e61734964861e9247487c59c48f38c622ad455c8abf210e2af22cbcced11aa50145828597108611e4a028be5243a1d343a786710d6a1afc2e186312dd62aec219877516762b0490f8b308eeb1dd455f890915791dd62e689090c3f2ce490f8b2e8b9b2cb490f8b368867187c31885cd09e61444b42843315be242457044338e425be429f84330c32463c3ba890909d62bca3bac23f04821c845dc8af10d5231e434c4433886623cc578443392121dd44918add08662c0a585cc4f1616487c6084b0591aa483c67684f3160a1d3c3118bb112121442582c8d527be483c58d9685160933b646a880127c223543a74ceba4b25a62673c1432b1533960ec920299bf4c1c2874cd184265bc2667c71b0c6a18342f94ccda2aa585200cc047003207fa665c5312e72194a664c4150dee03b4902845c998f0b04b464cc58e2e5f1a661c0b9017600949f34cc18dd2068265ec5f928460d0a65dce691c72159473b49518b5a19922a8c55112a132c6361870a995f16b465b4cab806600dc7168e2f093a37fa4e1c9c30aa317fc2a892d4994f2adc181442f806600e420585fb08c210ba652c8c323d64c121a4c6830691154694e803700721a8c2a843b7805e071c21d83b6928b00dc02393ab128920d609a8a412c2e4622315c6c1078a18ac207847b106a113a651c137027a3b8a00bc01724b9244600b8910874f005c1d344b5802e12d2650c01727750f5e00b83d6993f005c9b44c9d802e5ba21d2c0170749324600b96e4991f005cb8e4c8d802e4862645c017228d2fa600b8be8990f005c8984c83802e5392640c017276931e600b92f498d7005c97b4c45802e4be2198c017066130ee00b927e9147005c4514c13802e4682604c0172479107600b841c97f3005c8f74bf7802e479a5eec01723152cae00b919095ef005c8c14031802e00c2040c0170101226e318889a955b093c9484a679cb609348344a57a63213da529c62f0d7e1d248a497f69487191431e81fa90074f544014a41826a0472238c3f508e1288e00593e880b3012402c4491827e12420cdc0fd033527a638989e88b2b00dc2ca489b8d7e226a4f6c6a5262526ae31c89aa8de3510c37849d58d2a0682480c4611201208e3909388837b010c0de47ed8c0e1fb20afc63102bd04460988110821f0f9c08741ff83fe208a4e8c0d70915273e06a97e0939b002ca8d42ff80160bfa180c00b06012726307951c938b1a9cb2b49c18e324f924dbc00b29e11ae635c952893571054b8d49a98c1e45ca4d2c00b2365268e9fb8c1289bb1c5426e46b38e2e53b21dac6b30769005609b8014934300e4afc499d809e33124cdc5fb2dc5265e00b8405044649fa4cac20d1375044607c811093230e64b26498f84ce3aba02cc0e500b126165d08983818a2dba4bdc6a90e8921ee0b7887b29d525e61d4910292ef10ac81c4975828204fc370496fa38e540c92d48bba6124c4445d49699196472c1a14965aaae5ad24afc2d52bb5256ebe793070446183c31c84152d5a10fc07883a3000a483491682dc88b70544ab3845b0d8e13a222dc151291d115622d84550be50c0e005830292a705ccade485b90b6052240cc017235e48aa239c2e505ce0a14122946a878f00cc23940118f3220640608011078d252e25c8698928b081c14488228dfb0fbc01c80e5027e1dfa378c151080213c427486fd0de21c14afa82f3090251724a0c6d5025a131249cc07900ee16fa499c0cf0c8e0e0c9a74927a1ee3b1c22690f8900f) (q (ReplayFast.packedGroup 6 0xf82798c25f27293c7e0bc8e229dfb18742224ef7a5ca3d0a775c5f70d3e53a4a904dc59b8a2a2a4f4c22b06be27a2771c41d08b909d613a92969db31774b7b4ba7958a0b0453d4287974e2e045af862b171d029e1248287014d3ac634c85eb1db136860248da09d3f01240228f8097573a7cad78baa9bd73ac4099813f1ece19447b94d33806a00dc0198dea964b001413c8c851abe35b45928d329dc3118c2328b409db30adc9004e659cca082410890709d8f14acae445758bbe15d2758c133027e3db2755c6cf0635366e0448d9a97ef042c5fb4e9f8b1e569a74cd0110ca2414a743c5bf0b6e087cb9b4e67808a399a70fc0e31c3d39de6d48e1e9ce704cc94481b69b53039c6d44e399c720fbc1fb90ac9ccf01240238f649ccb418c10590d0879b15941e64c5d98ba2e822c4c1330b1138e685a83f3215138b6716912107da443a716c3f707d24452712c0d501c23ac2710c21b04420bf26facdf51d32035470d4de19bc2388407080db1bad388671180d51d3d378606e80e501ae3782584c6c9161103a602580e90101387ea2094291d6131762c38c5c9bff086c11083029beb037406b8dd89be70c748ce85a703b937b62ed85ed08891cbe96a86a30e5d37a63888a789b8b0b0456a4907923a0b044834db18c825be26cec1391b3936ae2308b5c9b53036474f4da7827206da6d2d11d0a5e448a6d0c0431d0d367e06c80df1bad367609e81311eb5366e060879329e5365e09981411dc136162a185d925fe0c0a004c049001135ee54182c1159935de3d086fc906b03f441a4d758c1e5f5230bc6170d56455a6b3c7ab09d2126c4544d63829613ba6acc03926a935563d58ca89aa71c742f185db0e361db43b786ff0cd135463ad876c9a9f17642f484428f1b113425894c5021d02a607087770f061e4c3c6961508be02a26a5ce2502fa3e6269fcd3f2122352610390629a7f0824106905e9a7b41f410090928fe3040417447ef829612d21e6c49d28f652ac1e64013841258b43f787f10f561f34009811c9a7704c4aba8ca89a734e9c0184d3588f2498a698c4790b9907961c9818303c934969de97ec9a4305ec0be8de88727387c1c9400d8516003268fc17502e637f24f5c9b925cd279e09b8c1693cb447c73c842b221921863b086c30d52218439e85d713d521864f2876113ce21824f5c1990ebd279e4f389ea94cf3adc22690b093d71d8494349e7880214a467e49e58d860e340c9831a93c70824106906080e301c49808a66925f1474287406f80de3912430c5232ef224bcbac45c989a22184be642578b92095a4f0d73d0ebd277e4fe8a0b140a28044ff86e5141d22ee4f289e713be27844f188bb13d5345623d93412f99208e1d38822885b17ec446882d085a5e243294d07801614fca7a49e9881e18944f44d0580161a62607c607181d340e38b8465081a195c44f91f12e96224a680c21b04ca0b9a04ac0fd07ea025467fd3f709bd28962f485e108b90f2622684b1298a0f22000c04517aa03040008776880701441ff8a2485470714151804f0806155c8ce826917f257fa67ec15509d133e6005938c99ef13248b3834299db1324c028342993b191cbf24c739d3e400c145900c98b7176439e4c4f835e033c2964c4b8a5e3fa2623d01b219e14bc8654c37882a18fc22e4c1d809a013c18b49c190de14ca3f1c0a50bfa08ac20696cd02b6219c435882d0fc6495421896a90c9a270260dc04f04320202608c349119e491a4cac13f132930364698be4965f459c5f24b29a61e143a56ecadd1c4240740c28efc95bb2cbc0c08adc964f119422f8a2c944f295450b8461144d2c961288547150901ce0398b29167901ce0398b2708c62c92605cfb71fd219447fa4bff849a395a59bc35d166d2fee2ef85d72a692fce0ad848280db0e8c0364b3b82b6173259cd6072c1205c259bc22b0c1217523fec54707e650ea1a4c7fd23e2056ca5484f70ba60d22598c6b105fd2166005836b10b12cbe5ff8f1e965b580c8ce8af4961746749e94b09801649e21a3c22d06ea0d1a582c00b06d648ea460c53511821caa581c053001601ec10e960506012bd6197830295e3078417f4aeb82ca0d4a571c6a124992b869fb974295bf45949864add9dfa060c6fa4ac39dee060c6f64ac1905e10b255fc7172ced2af610f82250605167e2cf834295731694bd7423983f208e255ac6d50da648123f3c24b01b2081c14682c722ee1f9a52bc0dd02ea066a4f7c60d0c6e1d8c332483d808a20f41f5932a89bf04dc26f8857053d248e5668923158a5afc4f7889d15b244cc0b74923958e4fdc4918adb1596147c56c49ef959a244c56489230a362b2a491c58f0bee1a7c5638acd27ee2b6c56c892311e62b12491c525124647f45644975881a5fe2491c479116222e48f888450ef64f1c29996fd13b91b8607286e10dba25d49c248f38c4a118c66547758d8e32722e4c5cb0b925e8a388cb4f05822b0a30fc53d0d561a622e6d3670865074ebbd843281ff19c433d8a56817f10cc3a6874f23f64fd2007c20f03a5003610094a30f2e02fc006800f01fd0f3e0a89622847318fc1e783d5019e0e2415d823d047200c409496de8b2f086c17f443391aa1d3446a874f0b9a18bc35f88d5280a2f949f985971772483c5d884330c3e2feca4481f9025a0e2418b870121f9) (ReplayFast.packedGroup 6 0x148c32594a52382412a3e7c6c300b60b940d2875f0bca175c29585232282192ca5289b9209641f428687cea097143cbee8c7c9e77412c737817f1e751f3e82a8e79223e1f3c7a25141831a0b92898c399091144a6220861926a6111420b83b8a0e302c45fb862a9cef4f6428843ab875641ca3e5c17303023f42315c61d04c617ca2bdc57b259515962b290c085cb016c4f594a50c96139c36188b313720b9483c85230a561c7426381a11cee58f40ab84e926be1f2c3154c7d8a2242923e5cdef18161f2c0b98c7c9cef139c361805b116641c473b89eb1d8e148c1c684e70d861d7c0d7814b09d210049a585112d1d23ee5d18b5d171a23ec5b74e77a0e20e3427386c300b61d7c22484011cee13a2891c4412962187477e827d082e51b485251218d161a5c6224d9f81c6367a88ac17902f6396a844c17f1c2d39de0a581571d55159683d85652161387e70f8e768c5734e4315401983860062768d0b72112432c7c58ed1221f03644ce506b807200dc8354dab9b562d22886c50d2149441e034805ca0e3148c27386c300b622cc295864b137252944f5871d05ca41e40d09070a2070544b1d50f1a0aa40e687981771fe53e167c29039204d4346078805c9e4f05dc0b98f26a17b05d473650b59c8a39ec3288e6ea15b3c5c7a386511e7542a605b82772be1429688f90bf0ca244a2850cdcb0341423e1359690a10b1f54860507d85ce0b9432293caa0f3192c29f853d2296207a838c50f10d2284c88f503d81da017263ecf170ca23d1a2c6cc7d0b193fb67f38f3902e6411a71ed04b1e7605cc7f448699e8a41540b98ff28f97302c6f781731e75147e43487cb0a3e4292714cf1702e63eda70dcf391cda05e47f34defa302404a02dc52b00b522ae70d88ab1bde060c7874e1ba012386c0c28ef8964f4dbc0d0499d826a0032455c17f030238f2045c5df01151fbea2189e88f471104014841b0f45016e02d875b033e381a1d9c02f09110a1e20d809e80b7139c3b086f50dfe26e43ad805b0e3a26741438151079e330408c96451a9d0a1e14395db102626e4973864b29620d641b881e513bd0a1e40989b925ce192ca5282e7098e148c0d7814b0fde13a445589df08020ecc5938dfb0aea0d64143499d80b626e432594a505ce139c3b086ff0eb61c7405d8e29198217aca8c899c9c5302ec28b92e7098e38a429185171fda31f46904f859f0a39640ba8fcc9f0b05dc81e4973808a3e122bdc9730af605d46f7506382e605fc70849e98bb217a421f4287850e160458d8a8716c22ed44f48b90a09317642f484469ecb3d948144dfbacf61944593462b9412280c4fe862b140134e6502846313f92baeaa98aeb1a7137ae82390e7030639b21a6c34d06e116264eb82c113b9147e148907880b7016c27341d78e3a0e1cba4405b83ae412405985890e3a192c36b86ff0e061d84a5292e71bf605441e79471156e330425a85e9000a153cac0805b00ae33a417f82830072099c2888bd90a3e277c6f591b12bbd2fde34b8bf6a0bf05ec7cd504989ce26e46fd81510eb6075c9739471156e5af2801d0f10a8e419a6fdc7030b120c020ebc58909ce1c0c3b081d70bb217a4a218301088626760a8853d13724b9ca3885172032491480141d789ce1c7466084e70ec2075c409c5230a21075e27386f50e061d5c3a9875b0b121c7432588130c3a52c42208efd04fe55444ce8401082e0ee40eb88189027139c2c487610e061bfc3a9875b13724b9c77b864b102637ec28f89de9bf7139c30b89b925ce3bdc8014813880213a40a5831a8b13192c409853f1bf61624347875b09ce1c0c6cc8fdd84e20c0a6fdc6ff20911f3e0bf8a128b13204ca2185e90bb226e427394a50e061f3c22180830d1e091438e864b25ce145c55b8fdd05f2015cac082e51a4e0a146778d571a8216246e447cf9026020ca2185e90bb21f3c0cf84431bf51f3e40984e70e061d6c3e74dfb89ce1c0c181938b13724b9c29e8517248a37ea6d0c0451b413d6602480451eb1412620285bf00f613b263dc40107325172409c4e71026067c3ad94de90271d5c2738c7b04ee098c38e85f32092204c291966f0e9541263ad8e07a9be139a63dc75709ce31ec3b08e070c3a110428884190885381e27387610a2e381a74cc26d258d381e63d871d09ce1bfc38186e90ec2381c0d083029c0f139c30b89b904ca3cc468285032cde040c9738dfb9a4231f48014d219d32411a63dc4e70dfe0f3c2008c7b15e931f69728ef102ea37ea63dc71d1e620e5c65b83b88727464cba441e583ca0e4c6908e071dc925ce2bd8ee6916f25cc63f88b718f605cc63e503d8306385281cce2702fa3e6a80cc0ad1a4d21a643487caa01b55a45125003940e280c5008a0f292a27ea7eec1a10bb217ac7ee4fed94062814507922313f50a0e05880b305053f7617c827c9c53284cb3d86511c513e6610892949c47388c0be8f969f0353041a682e884bb097413785f297bf2f1c6018bc708c22f7a7b9c5d90bd609fa7b6c283016d3d9e79081731f913d96804865120453d0e2ee939e9e7f175cbd84ef79e7e3bdc7824f3fad4a060c0c08dfa9def5a7c7134be38b1e161c5f14a698c9629a2593d0531fe205cc7a14a278e3a530429182e89427192c5138b2708c6284a714cef71e0e38a40bc8f9c94d356945344f3387fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc345864b09c6139416992c1201a35cc5ef40d18a4e14a439c80d10e360eac32580ed04da09ac13283972a9a12b40d084af093611cc5098980872f3ce422284410e621dc437f839708025172076c0d10c960eac076871b0d52129a2eac22d0ba91ce639c80d08b47576c0d744739b56460a20bc41708890b4e025903c81a3149c06842d198ba11942d140ed8b72580492584f081a30eac32580d1211e145c294876f2a9a0b4a068c3ab0c960b4407692e701a2032c29480b50a3a14443b782d3a23e39e47568d3881a303b49c895c901a2547c3d142d18c963cd41d5849b2a3e0b441698ded095612b40d084af19990b4ebef9491233d0b461d5951f0852192c7c4838306e209ac16882d325ce39e476b8de108e53e261d5951f0852192ca079391292655cc2788ded0d8e068488f8e791dae5d7ca30844d0956444a20bc4172da13ab6baf81512465333676b9113223e11346664791889a4102153c5f923c21e4214dc29b054e17ca1d5c3ab1f123ab27ecc51b0a213ab68258ead103d29a629e853f0c9629a4b814eada096192c20288a11daa14fca4b8c1b2af90cce1998289051a3ab269dd0931ed634ec78b4f2f8fee1e6a1e4c3e90791398e7978e6302f23f62037c06f1e2d0f661ec8c3697972e840628bcaa0970eac28e85110e731c6c39c84a6a077056c6984fe3a0963c5a772d03b0f1a410a454c8a9023e03f47724fa785621922765c7370a2d043e0bc8c0a802322a400887b0800f0bec3c180070eee1e5c41080c1021e3b2a7c4c7370a22192c28d876e9e7344a422044718a5e11c278fc7172e4d1cbe2ff872e9bf71834aa44cc78bfa331a6d4c5f92f6d365e09894be999f03bc8b24c7d81c636a260ec1391b2d2fb63068bec965f14fc66743a1882e0e824eac69113a9206660e88188da30544a4643c781ba0f1a007c0e7001d0f5e36883d6964f385c1268fa6936705d4649462b84e2072a248d5f10c550eae1d581570c961244b1595cd214912461d587030e0a42921d5cb2707560544248962b214912461d58b271e710eae4d98b270a3a0eac63e8b270756464c24d886920aa3d147f990a51bf63c7c07d962b036e052c3df94e31f1d0eae24894910a522c9c2489193165e138c27280e910d241548528f4521a637ec78f821f075606da597c4c723262c9c4348527233e0dcc59749b3964e124438d8c5b1f1226cc0d086c72c013e262948b2726a63e24325942f21493e26248949123262c9c24891b52c22467c1b9852710d2131c5974b27964e192c79ac5290edd37ee07180e52165354e1b795da964f12443258529095a2c9c79a905f0fde330a593c4912922464c32585290ee21bfc6fd86d7095e149c7708d391f1126ce0a8836f0f4912466a9849102a2147459389b3221a58ac79cc6c71b9a42824d9c49102a23ce4593936f0c9626cc3b94973809225ca593cb2718b612442568f3498b71a2c62d4f358e360682734d56103412c9e24881511e721c6c2568b269aa712440a88441080255ac2788d5313671b1c0a88119020626ca6a9c71b02a213c436381a128864122248c5271aa6464c79a94b11cd212446a99193224606b4a8c44919aa6464c79a8e691aa6464c21484912962448c0cc95189cd3354c7344f35a23e37dc5094e69a25211048cc478b9e6a39a47f144919b3e3fcc82a8f4521a639e4b27878b09213e267c4911d219203f4b0d4d53825a354c97396010dd2461418d4e6982f239a28c2c1991aa53ce637f962a93033ce44c08f889aa7464c28e85290a4e192c8c284c71aa646843f784a6a34316344fd89ff140a280cb9a89fca33f12bc0d742c7851a0b1a63ec1552c5631f2163c0d901864a4c1634ccd9cf23d1476b8f8f199a22a28cccdab223d37ce1c48df315e9465e0d294de8d9b1b343638770a32706948e647318e621bd43b951918006563a8c5d0131d4a03643e74b2f9a7228145978a1089db101437684ec93670be40d089cd0bb617bc4d9462b8c5645ea894d353080244a4b9d51898c8e5e5c84b4c91af2e324275ac0d701c63ad28bec38909852f8e138917d00ee07822d1cbe30b453b867708fe6a0bf1c6c0418cc10ee13bc68c4905f1e0a05dc778505fa312060482f51899e4a409c0b98fcc9ee304fc0998f709fe3363c0bb8d0a9dc33ed43288ff09b573b846d551858e621bd43b4497792ee389a8c1d0471e7205fc7364dfb9bf63fb28c0d1df0cad37967408de502f23a528bbd0551cf205d47f945a38b462f9a8b9c10102e14596ac994baa2af101490451558d521cfa844ce292025418e7ee83709c4b036c0738eb681c3037c07090b69beb037c71246158c2a40aa68fd2c51a3e422477a4d9f9b3e37d26fec183030237f278fc139027e3c72230c46113f937de7f98f4502f239e2172c2e51dda418c7cb42e585ca418c0ba8df685cb3c7c780405b80b6582c172514986ba0d84546405b80b6139a8a3c15709d145065428a7914f629f453f8817150541f607080e701b6376202dc05b05ca0694382819f1d55412e0bf8e448f9f404c7528f5f001a401a02dc05b05ca069436188b30a461f3c04786c300b61d7c2f0871d1372412c8bd86a927fe5b0a825c64b294a470463e47cf8f9e0b9402d81a50d861d7c45985230c96112420084e902ae503c9708c7c8f9f0b943e786c300b606943af85d71166) (q (ReplayFast.packedGroup 6 0x18ec1b986112eda0b54b384b5396ba2dfc86c94110356233c7bc8779093a4b548708b9b26c64aa21fdcf7107f63d72140c28116431ff420e4281850226041afc35f229229cc1b18b2086bf27c44eb835f141d255ea6987068503107414087fd82d63022140c28113011b9e10587fc85030a04481441f89a22c7a140c41d12ae107c21284190bca17c43b686110a0e07bc14089771f0a099c37349578eda184420e8957142645446098487090a197479f80b126f200c24abc41d0a421db43088b531826255c778897703dd2d4e3b68a13833e465a4bbc9ff13f6280452989fc92af19744ab495b841e48e24abc6e70bca1964753850905e65382373c6110e3e304c82d85030dce1bcc34c44218e3e1082495c1d500a510764ab841d0ede43cc48192270f39107620e892a90831db4879479d97462a0c1b18a04883b10744c0446f81ae366a20ec95712b614b491386390896192c509904d241655c40d181a502ca05a47138ea32aa6107401896150f3a2104225904707ea378422e83d5240a25dc2374a1394262d4cb4881831bd614bc7384a13ad0a284a5a9c52d23a6284c0c18177176a14bc5a94bb59ce255c47f54b539bd655c47f34a1393f6280c5008a1113ba18c447e495b92b6255a4e4c52f2199256e4ad89c90ed9256e4ad852c9393183c390852d0c72379cb56920d048226acaab88bd0b5204924abc957164224ac4ab8981172e2e240f7847b141e5ac459d848306ea18a43178ad7176a08e45b349579256255c5898b151646315c588495792ae260687690270a5e439a4abc36114220d8450189030eda255c3b7496b8b525c324abc36114020d841af953d0d46275c6578a0692572dfc5c68ba51746315c5b7491d962e46545d148fb8bba179433548e39a1634a40ba8c9491832c740ad8b9290373cb47eb81791cc1202e31a84e523711eee2f085d90f761992402c12d0ed70e2418b425788f2095a39ccd3516211a1e3b986868e6318dcb2f45bb841a35222aac4050cd114360a8976689cb101433640ff8daa5dba02ec60f01fd00f628e803d09d6139201ec03d00ba00840328731010645ec271956b0bd21764221850e800f0f9c226800680bb147401e873100ba007c62d876109d61552272c731007a316c3b0801f0aa9017639884e3007a55ac2f085e90bb21a2c27286c70e6e143c2dd805d0a1916ee3988737007a2c2429e853f0d8e138c38285bb04324a02398c51d0e61017637b805c8e63144401e8dcb0e0649ec01e85110e62372c37f84e509c632342f085d90e7219a2398c51d007a1444294876f1b95162e92a881a891f07dc01842d98ec24b4201ec4eb0a5200f2020c58b162900f6020836f00790106398803d0ece1b1c38d81a1075500f6398803d09ca138c1ad848f06e20b5413282d9008225ac495891d25ae255a39cc2d906e1123e24787308e530e24a6f42d985b20b6c040403d8a5200f2302c60508be23022c5cb0d254a2c62247c4c7091d00f6275803c818f18ec06393ce8a1b1d9c306866a85a74c1c37f81258c1e59aa07fc4490cd500f639c803d0ece1b1c38d81a10a1900f62c5873906b60dc4657803d16f22c445b885ff0ed62b1c076c38924e900f6236803c80ab0dec566403d8e720dc4657835b0a2203b45d18a05171a2c5c5cd86a502b617fc96a805511f600f44638b490c72102444089c881db1ce41b886110b160d6c26380ed0e521bfc092852716ce2d6c587936b02b603fa092c125172e2c541bd8acb0c7619a2092c2d302491ca693b800b094d162e39c86c7098e123c38d81a10ece14361b783aa891f2c8c1ad8371178632bc5d792d508da22fc91288c5108e2dec5e186a5142214445cc847900aa3aec2478b5516d20e8c6ba42d3a3e647d4394426da266453a076c0d106b6131c13686ff01da2e5c58a93db117e44cc286921d248e0dd45c892c9159503b623c81250d4a4f6c07688db24a2231445f80e5108e4894249848f259e369c1f79134824b04945b38639210e2ed431486bd23da551c5a94125ae6a1ea45a986bd0c1e04945da426d86b6131c1368b9727b622fc46491330ef60b4c5a3913b0a1b149c5ad42d38c1e4b0c9238b9084db0d6c263858b26d60b4c92893db0d7a03940d888bf0cda09b491285a90a1a4b3c9838b608b171e8c0e9843316a647ec983858a8f470dcc93a473989d61cc628e855581a20d6c5ba8b1d1726282c5de903b1822155233ac83f10dd19c62d3861687571b1c09683aa8aab2ec409683730aaa11ce58e837515a50eae1978b091be6537a1cbc28d11c50b4e98593da854b083494a426d8936415473984af1f1d03b629880ed10de19d4338883e81db202c29840d18c960eac068853f271603b48ab8529000a0e8c32587712e0635cc40240ed8756034427184e504da0b4c847864b01060b7c29e853f258255349c580ed0e061cdc1cb82a520190e5e00283a30a7a36e45ef8a13178a26ccaad94711a110b4e00283a30d1e17a42ec868b087e1bdc9478737220d09b632580d10a7a0eac29f84e3258200141d1938b04da0b4c84785171b9236e4649932724d10b4e00283a30bd217647ec843e84db034400283a307564e2c325876f04da499443e8d4e85a300141d1854f1a5636f464b8d0d05ea33ca136c53d0a7e192c3b78dbf01da0b44b8140ed9b7e00141d1868f0a7a) (ReplayFast.packedGroup 6 0x295439487030e6e0c0252ac511137247743b7886918ce45da24bc2e5087b2e7c3118b8d16fe2fcc58b437b879e10fa172c2e506f650ac1bd82e50832148438f94a51372284c4f5876f092e13f4b4d879d2eea2e7c17390791af6273437c90a3087a2cf21bdc2e50832148438f89b9142627ac1bd86a90a16453498d8619248a454462e843f0dfe33042008c7b09d23404138814b2cf6576c0d78b9f071235ea1bdc9b90ede125c1bd8a5906e240ac7e887cb02ea3ca46338e5a86f72954263837a892f49148a889d510d10dee1bd88cf0ef22344428871f09fa125c6218c07190a0f146838c64892f25243528b6e86f729d424b86bf2d8a30546218b3506f62bba642cc43255630a224bca75248e1afc61f42e58a4226e450989eb092e40c4172872982a20464a0c836b02061ba4a1344978a421c7ca5289b9142627ac818849706b62e7c39480bb05ce07941e78151023213a401584052652078417f870320f2051a394c35b0d52020c64293ea892f284c2908729092d33862c6873703c91ca64f582e5156e1ca2642ccc105cb2e7c5ae8b7f1b562d2498282e50bf6102c46980a12b7126be97490128af71bfca52857b156e0f3c0a88119198238e4081962919f6345c64289af1aca0bd46704497973e2d7458b8b490bca2b34a2a822d0bf6125a818c76f0a2e45dc4349027816e0544aec48fd971a2dfc47e8b4895fb188c57e50039af62e7a7fbc36d18e13f666d58b9e9f732e8c1b08b16992f1c145844347868e506a634c50f0b1a423c7784c6782a21e92620c37103aa0c0a1a3d13f068d301664b90f2967b302c6f781752169179658b8ba506ea2b322eec5dd0bca199252acc6914aa31046338c05167a309c98291cb2f311e3e3c783169f130f1468a4f79898646f278ccbfd0a1119267238f1902f23ee221ec68f0d8a192421e90a9017510f621e8490821f42b408790b49edf40342964f539f1e434c85f88351fe52ff638f85dd0bca1064b4a44d597de13545fe40d581aa305a52bd05114ae3fba7a2cc1d1b3a3c0a79cc203041a41ea5a7cdab16c6117c5a74eb389ae133c5c34d4f800a0e8c6a74bab8482027a412cbab175220945dc4bf597ea13445f74bdb8c060c125e8cbdb08c63aca5e4cbd117912f6e5ba84c917092f265e484d517b53cd617982789897312c7cf4f2d9c5614bc7374f0b8d161a3c3864aad841a2ab276ec1c7270d3ace5ab84c916b13ab604484a29d533aa406c80d51c113aa674580df1ba93a9e7d982071f453a862ee85e50cd10a1e11e82869ce716a48a24e618d92341209ec137027a3b72713c28904024cfa6f9cf3f20b537ae2ef85e70cd12f4626884c917a1369638f84ff0a42025c2f94a579f1a295c73a424f9c263f2c1278fb297ab01e44414b3f811e45ca53ac8870e911ed63da8a5994b20d8c1b08a7494b32aac1ae8b3e93b3075417f47b594b21ed44ec4471a03a435c23890d4948f1324523480f9bd628f23cdc80f0f35000e09b8da480032f5400087770f2e000c7854ded89aa37ae2688a329b4b050c7a94b81807200dc7fb499d9702403c75090171eb626748024bff827e04cc7b7425184a241945ff909c9b370a341448ea899e733cc7694d498afe157269cc0e503350e4e79f839299e73b3c2978ea2999b0ab4b5a9204997741540c18e78992f41540c08f4498bb1864b94455d8aba2f92609c0792f8130266d2905284a33024720825120b93026127824b1c5d2e065c080e301ae3aca5c0d00f01b23a824acc03319762562579c1351eb52bb657684d509922bca576caed09a22b925a5d68513b92d1ebe8955692cb183c31c89a9135657c44b288bc92f735543df491d8be657c4178433f8a5e3faa140d0fb21f214bc818401d8502007434585d90e8a0cfc3ce8d8c867f0a0400e868b0bb21d146c6922712390a06abc801d803a0a0446b898512f6242430c833e92ef0cbc9ba93d292eb2adc4ef433f96fe2e945cf8b9b16de2d2435f86230e92234c440971124b50076140801d12ea0cfc3fe49758c1a33e219fc5df06a101067ae9041093a413200ec28112ee235c00e8b131622132419f8040803b007419fc6192905007646b801d17162ebc5cc8b5516f61324952401d91ae5214005923b0dae242400e8b7d17022d145b5912d170900764ba822b067e2d1c20693590c462ea44b0895d003a2dd25a3cb9319da2db219fc6bf0e322d1c5a18b4b169e132435382570c4643b419f848297bf188c2414975950229e44ba8a8892ef25dc5919485151e26041ae8a1092ef25dc0059772976b51145b584d5170d25dea42800b247626044bb8b1314fe0d745004977ad661d9c4c088d712ee2c645868a73163a188c1a188d311022234b6b824b278a2c424bbc98111ae14848a0835d12ed2c8626a885e93bf0cbc9e986c929dd1ff63a1897b0ee11076364978485030a0420e87fd0ede2dfc5d28b9f0686233c3bc90f317461e74265937f17351ff620e82810ede2c5c5d18a0506c243ca20ecb2105021dbc20e87fd0a4243cc89289df06c22c4c2648b108ffb0a043b78b89224a13245bc4281883a1ff41404b538d4a54da140c281083a2e8c48e884121da2e9458b8b7f0a422d745a98375159a2ed49648b9d078a43849b183e307c24374954802f00fe16cc5cd81e120052ed65d28b1721da14845a98375159a))) (q (ReplayFast.packedGroup 6 0x148c1d393d5171a2e7c58b8b5d173a1d8423d815b081e2e8427d927d2b190e9e2918b8d173e2c5c5ae8b9d159a11ec1d3815b081e0f1411684fb10ce20dc4458f1f089e193c46144cb80aa0e340ee805524ae1d844c241dd83ba0154bf8898483bb2614265854b00aa1b0c29183870e3a0b4c64692db291a002cb869603065e398457a8919235e59bc2a9976303b9152e29f80550d860e1c38e82d325b65234b8696030b4e2462252c4a50a95132e4c284cb00aa0b4c7dc86c3071a14acb8694df065e2e8c2bf8ab714460c0c4d2837103be30f462f8c510f72300a265c52300a910f639388bf244a056c27c84f70ba61a0c3fd44238c3a09d422143a78c4e188457d437b8c7e5a220cec5d109f501565028055174901b620791bf2f990156036805506f606741b589092d0a26b460a8c1f15ce18c49178482833b0dec036857d0c1e0b4c3be80550e4206743ce843d074e08eca068de702b2108a21ecacd0c6210f20cec2d30efa4df426583730e9a233c3bc819c86f715f4005805506f60dacbb9437b80aa05acb4d977505a601b43be837b17462b345418b6f0c0e18c45a9457d80da0154371857d06d65a14394457d80aa01b437182d30a261f7c3ce8729281a05645d18b7f171a2d242be88bf27f11f7e9be969b06d20dcc1c18159031600744cf89a71136247a371c16b2d361b8c1b5890913091b8e3ce85210dc51df635b8a5512d62e82371cba316fe2d245ae86e327f1108e5bf8b5d2a72108a394cacd0c6223f2036c05500da1c641b5968515fa2dfc905815909062e3238cc36b2a211336b3c831e88472e3423d84fb0812103c4118b5c84a71094211825286c70dfc646893d068b0d146434253863200c2036c2d300da1ca460a406d973e01548ee86bf0c461c642888363137a26fc6108aab1852314c2fe91ed107e120c9ac8be10fbe210c44e81590ba6103c1bd940d15fe0b041298cc70cae599c10583f723f202840bc967f08821334036436380aa1afc8ee87190c4632f41bd815906c51ca639489ac8e3305ac1bd8ba30c4617e45a98b6e86c70d8c2418aa6887b2e343be8ba2833b2e6c9bf8ba280ab2c5c5d2805505a626140ce8767250e26120cec43d174a26140ce82d300aa10663b39286833b2dfc4c2819d00aa0b4c38c850b083252641c4970d29be2adc57a8b2d0aae539a38cc19d05a61fbc1b9960303f21c623f7c6bf07125c34b01857f03c607e43f747198a421c62426c5fb1099238e197836f14451c665cf8b4916ba2e746d591da833b26145bf805505a62b3435f85e50d9208b438c82df200645fc0f19287065e580c0ce831d03222adcb3d8737265d1c66041948509fa10722e8c7190ba11fbe5cf8b9d116a476202acb1700aa2e8a063c6350b56416a02acba5018e0e2402a8b6e818f261447187ef05a6537cb0192872e1a013409385ad29a6198c06383711615238e4c287ef05a6537cb01970d1ce6071455b8af49017031461347ef930a0b4c394c76f250d1be636286ab2a010b4e16984e6887702ec8bd94bd0876183c049843e8deb08ec93946ed8c765722356d629062d15ee405866a89cb13940bb817b1e0d139677981811f39125e7e78f2720510deeb4d879c85a70b4cbf882d300b62e7a169ca0505a62e92172d047217a3f9a169c2e505a60dec3b3954286f70b4c39082e5142627ac1bd91ff1372529424b86ed0b1a2adc0a886ad09d2534c25a811907ca212c08182a12c52399c7c2895905ba0bbc2728fc1198215ec4ca8d268ddb0b4c1bd86f4892f52944dc89eb0a22145c27f84fd0c1e503437a86f90e520b7424b86ed0cd91ca637484968df30f3c22146f59372486c8bd4497916e27321bdc2d314265a6a169c2e5142627ac24b852d06f61c6c3b3801f0c1a4b6437a850f09d20b4c20a814b2d4e3274627956905351bd600f89090e36020c28782d304b6379a1bdc4970a5a0b9450989eb0a220dec37a92770df25ab43f789648df327ac50989b901760dc47c246f594b21ba41b88ef11b1e36340d0437b85ca125c29685110c72284c4f5861113720dec93b92d909d205442c68ef104d60b4c6b083dd87ba349a1bdc6110e061ba437a86f905a65ab420a826704d60dec17e46f993721be477890271f091be630886390df20544831858c8df313a42aa8c69211e046447191a30bbb349c4d98d08892f0b9450989eb0e3e47fc4dc84970d521d9c00f860d263613f42ee80bb0e5218ec33294d302a222dc37c47298c1a1d9ca5289b905ba19b433586ed0bc25e122eec2e5092e14263b393d8892f26e48ff82e5142627ac24b92450e5229d41b88ef102a22754a6985dd0a1129d64f58a1305ca26e424b872923fe2cf42c68b351de11ca6922871f0e0633042c690631de1125e4dc91ff05ca284c4f584ff0a2e1ca424b837114ea183c382833122f219925f9ca1b1a35125e39484fd137247fc1728a1313d62cf45f9871f092d2fce59a8301060a1c14133866c967b0544a698b08966b418c13584e506612bbe794902b02e63f4253aca75079e10e40f24a758c1e0c040a887a50885295635f86bd187d1ca617284fd0e3e1ca4a218e608e53145c30784ff08861ba438194a50e3e1ca455b8e688e531c0c8318300892f22dc73042e585ca125c50989eb14aa1ca4a5289b90a5a477417391d3200659ec84489eb1426) (q (ReplayFast.packedGroup 6 0x3ab675683169dcf196432f8c8c9897312c7f74e918eda1f2a708cc672be2384273dce890b6316c4774491597722e145cf88c112292bbe3a98757144d1f2e57787cb1d223c22624d171165e57da405cbb91892202a087c10f17721b6c73d8ff502f23d1a756d55503f532f62518ead010a384a621c66b0cda18d42de4c378ed25d7a2b7c56f186d2d4e3b48d1e95e72bcc5a9817703023b9a5ffccbd18852bce8048f0f02e63eb2001c00317fe2bcc80b4eed9bd615bcba94e1781a2016a6a5ce7b20ae05d47fa4b7f96fe352c0c181771c2513ee70b84fa9dd71b5418e47438a1e1d0a6f8c51107b919266f8864895d72bac0b480309d3b54ac74e9050985730acbd64e199586061470c4ee9a09e3c247528f5f26ba00448214ee5a9825b4a76fc1b503664cb276dc209042241d275cc6c70d524554728c03d0e15385e70b93bf1f3d385e0bb81831c2d38ae80d8fc302ea39426fec3830476497a3f5c0e50fd523b64768572846b08d49bd46edac224c1c376866a960f2c1c80d47cb8f9605ec7cf46158c2a37f471581851e1139be8758e6f02fa3fa274ec17f1e813a6e796817518953a460bb8ef48e834c3c497874090db04d4436478d8f1a42da744c52f2f6a3fba734cf9f1dca3a9264dcc9b1a5d001e7c38f7f1d12001c7c5405d9caa01723c6d0b11d6e42bc3c68fb69ccf4dec59791450cd90cce199806e9cbb0accae44e059c0a3c6a72ac5df2579392e76f81731e950176336861100ba4ec413e4e439f1e423486990bf221e3b5a64dcd1102ea326a71ccfef13a705d473a49c39386274a71ac0f11c6937c66f8817d030a3ba26f8cdf102f6382a4afc95f2b9138d60b196949c470724b954093804e024c59781fa8ae715cc8a24e1d80ce31e2708c4352d390e5e1cb8eb89c0b206c78a8de5041a3ab425180851c2937ee7ae8e0502ea3d426fac53f0c6a30f26d5cdf51b5638726fac1770306382a6d8cecd153e03bc4418d609b5705f47c94d9d83023c4c2978f109af718d4b7842b385620accaed4d658a5e05dc7d94c85800606cc4ce4c51990a2d4c62892909a0338d4786817f1ffd32168048c851df532f629783ef07d243fa646c7212ea9321601a9290987b1b542759748983b307461e4c7ba1ae06047954bfd8bd22ff2634ce9b1eaa40247ff910f2029319e13182770be531966e28bb896c32cdc5b0498d81fa21b2315c4410aea18ac4c64afd9cb22bf47e6498d88822fe4141498b9fd639c40ba904c8f0b2e84062898b131a1e12454c8a9008a3d72454cf05209a3d7401a94310f5622a262fc52f1e7a05cc7f54c5d8c361864ab84c5387ea0fa488847c3808a1efc3e187ab23221e0a61ecd9d1e8a04dc76d43f9987a0fe488c83f3220124e62b6893898a300d401c8efe96a72d4c7c84c2189ca3082621cc43208a0fc481a4c4387ea0fbc81b4c3d87ea30f2603cc072049000e0a0800296ff40945bf8fca987f3f4c0be8e5c987b0fbc1fb910887f30fc41fc9104973b2e7484e4c279f96395c0bc8f2298433d9c8114c07af163f2a601c0ad1a352f867a68e911f7a3ec48878fa89693430c7ba909b16923af25a7c52f169d2e768628f771d7e443c8404b7f82ea395a554cf950a5e3f2a54bc15b1552118c54b4b619f923c840bc8e5496a705ec77c4a7594ea388c0bb81831c2129d672a8fc902ea29d25a7cf951d36407c3c69020812b14bc04a4287846631e20f9c1f3050e31e25a4d10f20fd1396272817703023bb2272cf9702f63c0224bc4e5092d2b9e5d080c515cd2cf674d901d05223ffa59bcb4f1fb11e161fa8784966b554cbf34b0b832606647554aff8db658620b1c0f102c652f257ec1791e492bee0a691ab0cd52b368268ea315570a345764aa79e3a3f0c0bc8e50928b25147e84a9da1023afc14890d6928b4454794413d84022512006d02f20163d5c74e9001027a003253ad0470e6e408a487c90f2029296631d977691df0194477486f82f23cf2252c4e7003902965e480a5153909b6231853510e221bc8f8826c810f1b0404343c588ea0f143608851239212924e0c83f1381295652a8e3d283e475a52ac18d2ae23cea521d0e5223526fe8928f411cea14044dec1791fdd26ce2318cf6935b1d9c6fd49a79e7a41340bf8e70932b13245fa45c988c617220c7c117031e22c42e297bc92d706ccac5482b88be20ac921458b86ea162cbbf496588be476a4acd247260a2d8236fc6b70d3a1b7a486c90d172525461c49260927b1a742cf491f97822e2c5cc8b550d5e2ef22eac6270ba92466305895091fb101427448c382b255ba44dc2c1158d1fee8088fb502ea390a3f0cdf520fa392a247d68302ee060c70443d58da61f84af983d5091d1fbe34e89488fc753dc57a47df8c825c023cec40d166e0d740ce477d86ba2a023a8c5f52a0d1ca61608ac88dc74a1ca6f84c72e81193e2c78eea8ba30e24b70457d86ba1f8a2a9c39d1a0d152e116837528b10676339819c89f740ac72d81751fa10ece00583b289972adc0f243b386621c2a11cc6d31b6208e20cec67f0cf21a040ce43a78d924a1c0d0932e85a7015450241dd8d82580c3a894de80ab261402a81dd074e0b4c3b086a90d861c1c65882250ec20e1c361875f0bae5f742f08523282a24f40b2819f063e0ecc52143a783ba0154bd480550a562dfc02a81dd0996) (ReplayFast.packedGroup 6 0xbbc55b81a51d5601742b7947100ea138403d807d156e0be4177800b0d5a0dac32d85010e760e5c287852d0bea463c6f385bf28ba5d4232dd7bf0cb51ab60d18ab705f20bbc1b886fb02d614b422586ac8cb7068c005873d0c1a196c296878f223d196e225865a8d5b21bc32dd0731dae39e482a90d30d5a3e3a2b7c05d101614042b7852912e6023c37d836b2fce196c9ea82428adf202c280805d0016068c473836b0bea2654ab884e1086e10e477286d52c0201e400580550a5a1a242b793290da60f7c22e8c37176a449a2b7c56f1d0d2656473819f034625cc4c2800b097a129c74e8de11e7614bc2d8497391ce01542738bb51d39259e0058c3d1bea1b5431d84cc91cf1bec405486f8aa21382405c05d0016202c1b8975f09c213ac2a8480b8e7a3174baf47f1835e576c009475d851a0a02376c039006e41ac5c0852f20d91b6e02480451d3e3d642978f8280271fec7e08dfb026a20d47cd8e151f4a093400946adac2a3cbcb16465b8a52148c38e800b2ae2138477287530eba52f42a8462b8c7214b22a8c6ad00a9143671e84bd094e39ea26ac6d3095f5bc41814299851a0a62213c2110406082482c43978bce17bc2ef85010fe10c8e71c9050862b34fc1cb8e4e859b09dc14cc20d059a469c19141c98bde085414c81c91a0e07ea13bc13f1e01096e2578efa80bb002c1b7836900ba1dcc6a8876d0c6e184438e8753144e09dc0c981970a4614a4930825b07f6144418a43fbaef20c6a18ac36f0ee6184418a82f91a3a09f218acaa324c2015418582651e35098e4ca84d484b72a8c02a836f04b6098c18a83eb8a220c2a18ac00b299d0c2e6f2881b1e2a2aac163ce7110de3faa13bc27706de01744e9876c84ef0dbc02e876d0ea6354413b82ef1b3109de1b7805d0ee61db431b875304ee098c38e8c67058e09ac308905b2be209c40058369144e192c6a882451fda59ec07385290a5601544298e11184a3f7434c839f084e02cc18581af2b923974142918d16562ffc60e8c5f12e65c7c7fd430ba9920c3431542c78a062faa13bc36f00ba1db400587530ee618dc3088369144e16341778d511b31017602e8277058e5de458542c784ee30ac13b8529193509de02e836906de0fac163836f00ba098c13b826b06b60fec18582ef0a22270c005871f09fe14842f986990a1a154418a81a92b925844157876a862b06bc68383151f4d15463768f0c8a1b14740d581ad05f601541898d3d0a2e10e49c98e1f1da2139c6428c47231614bc286910b07de562a286c55112cd0c2e163836f0a220fec163805d04ee09ac005871f09fa147429080550a1a1a64185865b1c7a2cdc21c84e71d124144bec880b08c62fd232dc6ed062206ba286c36f00ba0da483143fb8db60b1e1b7805d06d20b1c1f5c0ef2ef206fc0a69062858f0174138826b0016352c177865b1b9a0b1c24d84bd094e42fc8398d3f1fe600dc8e69113224a0fac82a81ab035a36841fd8f8f01fa3b7c4dd42c7848a0dbc02e826b04e209dc1318d4b05de196c6e680551bee14b422584550a1a239c76b8d3f058e43f40d58c168a1b1054481850d0505305e82a8ed71f1e3fcc75a8f71182d37de02a890313aa0ae478c465b9a960bbc02e82710cb5352e02e8369001621a46a596d3021237348a98c9b993601526a5c51d00aa147464dc4e712051ab615c890280bb1ab402e8c2b86de274e3a589c389fa1442356c05d0d5a06340c981991bee0bbc75546ada2ee5d7c17c82ef0cb70914615405d86de1ab44e9805d2356053464d405d93a60dbc02e865b0a22147402a84e7138501764e9805d06de1bec7824c378c7e20924e9c6ad04ca274c8d59457029a0c0a4e9c6ad04ca01741b7824522ee3c3c61b478f8a422cda356c36f0016196c3c789d31d9a064c0cc8d4b05de0be4288871f09fa145c30e827d297608c43564e99966e3fa486590b7106a3e2a6a5c36f0f1e326e2888b538a3a2a8c02a8a57976a26fa4e9c36f00ba196c3c78b5305f23b64288851d00aa145c30e84430a1a270e55b8bb514ad1e3e8bb81931bee0bbc7a9465b8cb61b6e1b786fa8cb7063402e836f048a30dc17782f91855017602e82651e223c7468e836f00ba3c44789851106de01747888f131936099478e82ef1c561844122835b0016147429084fd09fe015434c8e990c6a196c6a594b91db6145c2738ab70886312c8d686db1c5a270c4e9878f035d274e0d581ad06260bec6f092951ffa3c042ca90068db74cf436d89d29e3b347c78dd45706053c4e8bb91ab029a37da788c36f0df6063402e8265048a5d7c787c2ef1857067c86990731f1e4154099801295f71c7c8c3405d86de30ac7878afb1bee145c02e86352cbd2bee30882f9255e2bea787cc2b0c22347c17c8e5504f93c3655b81ae98570dbc37d8611031a068c0d29261033e0da4baf82ef05f2040413e8c2b0bde179c11982e90a0a0c5c683914493df00141d189e92ae10b8e4f782e30cd534f679c8d3c9e07301c78181771ddd1a2630786390d124c1a784d35323713c1e335965f0c1e55c2247c48f2d013c163b88d1e9b5736ac9e64f01826a050c7ad4eff9eae380c0ba8f489c9701240228e4b1eb13bee2aa8d629df314f429f85b70ee2373e4128dce9deb570463f8d1b030a32fa266c4cd06353bce3b68cbb997643ca774d55b1a4d)))) (q (q (ReplayFast.packedGroup 6 0x54a2b977905de01545518199032e3b3454f818d00ba3de472a88fb2a3218345978f0925ba14b427e9785061e26fc1998aec802b00045518199032e064c7668a9f11de06340058eab06360c5c34886d300820be40a691ab037e573c06980cd27721db439a80150c76497c64897e30be214b42de8c9d240a158200ac64b00aa07ec01783df012600540838926802b34fc0498015020f34fc6d08eb3020e339c1a74107995624fa00ad0f7002a3df2066c001029a46ac0cc81971d9a002c7bc80a3ac5252ea020c0010332064c18d86d30d220c5c7558ecd11de063402e810b06065bc48ce81d90c76182c02081c90be63284129852c8083192c0008199032e063402e925f047a58d47bc93b91c09004e009804081331b5468284b90635024e69f809321f5025e04b84d115222a943028a94812f2ac454c86051525024e7698cbd217101067f78f8d219e20d485d4013821e2a9a000c05d0002001e38d92668003017400380a30002012caed801301261d4c3ad809719c21d8c55b8040812f002c1b88c6b2a31024e009805d0002576c05180070eda338417795db0eda33840d68ab72a25004e000804b000e017400987530eb6024c39b8371139a321c2884093800e004c3ad875300ba0004aed80a30b1a0bbc17c81a90a56024ca8c80970fe1024e3b180408027017400095db0146001c3b687710e6e0dac39a8ce105de0be47e08055035a06a427380130cc619741bb84271812024c2968c4f08aa033412196a700560462049c1ad0352148404c8097053a072c12980f71bf62bfc4c540018146001c02e800b020e00041b5865b094e12f46a8876d0d360d643a9851b048231ac288878f00d601a4032806726421632000c0010a52041a020c7370016338417782f92c0a16e40094001820e028c0058001035e13044a54001820e002c25e84a700ba001c1b887370e6a1dc400080a3168e06ac00586d507123414240804105de581418e807b00ea45ec9bd809280833fb4b3d81f105da01044c241f186060c74356946d042604f60f896f08003001c02e83710e6e041c051800b19c20bbc55b84a7097a06bc00086d507125a9cb024001956e3f043fd820d1b3e09dc4c28da11bf60b944c58c5319e600042978790820f028c003805d05020dac6a8876d0ea627344e184e7139a0dac1ac82410bbe1db4a05869b0ee618dc005813d168e5aec11a86690aea01e403280751322581464f96b52406155c7f6967b020e4bec28f804115cd04f6005858d05de0be455b813d2c090a06051800700ba0dc439b805509ce0a04ba78ab706290a0602e800701460a04273805506e21cd439b800b0ee20c5417c8cc3064614b44d589a917da22f2191ccc3059a1a4424285032c0a01f403a843f28ba196424843159fda317c5da904c8083317c02082071ff5010660e8c5f008222a2166d1512f190a061b8873700aa139c5da898a827b5a9c00940a38146001c005813d06d61cd45778771034a067c28e97e712cd04f605180070a521db2051c1a3000e017400583230e6e0dac39a8aef0ee20d34273813d05de0be40808ab728e201d402a84e101461974b53845703921daa051d43d034a0a046f0864b01460a141668314814750f41408cf31a7e0a342518bb514de028c738413d89ce0c8c1b580070e6a002c5778771069a1cdc02e850d2fbe55c470f819f183a069402a8281287a141c1db82ed0d320c3c55a82b30a3e2bb488b906f2116314c09e43b7aae210d40d284e1033e01dcbef83b724be2cbc2578316876f138403c97df011e179c6f583030aae0edc5f145079aea10fc283852c8a1b139c00383230e6e01545da89a68a0b5d4c77696491bd5115e57d82e8869f0c54848434d8212141431582e88647001c02e800b06e20d343b9876d069e192c31b8753139a5304282819f00aa1bec27384892cde0e741cc8ee70be6368460483f9050233cc30786612ae2367c6fe943d041e2b3414681b3122e4cea003c05d0ade001c0d695db0646347c17791cc8647017400395db10d1001e003812d000e15bc02a8ec5156e239a003c56f00ba002c22b86890646202cbdf850d05de0be404e84bd086e10e430c849b035e1b541c48eeb2c0a01f403a812f2d4e45ec2488e1f0f1a009c733962720060fe462586ed188e278c4c680068a1b115c40597bf00ba0dac344856f035e0d6c28e852900160e242868ba10c5a2b9c06286b71666456c60f43238d121474294856f035e0d6c0058d1f22ee0bbc04e8e2b097a0c8ca8f836b0db209dc1918c4b1d363cb47af8ea526ba035236ccba10c5a031436c83891666307c8ad8ae68d1315bc0d7838d10d2015422b856f035e139c405836b1d065efc29684390d1225cc17782f90dda139c02a8c4704ee0bec0d783892ae6387c4f184e7176a2454ac58469223525ce27388e79c7a3a245da905090df2ed402a478f898a3874b0244578ade017422b851d0f1d115e02e880b08ae330c434c0550ade002c04e8bb50645115e02a856f00ba21a468f873b0172423c05d96bb0052387c03c82b914aa3a242d8845707b5202e2b781af00ba0dfc1b8478f8f1e330c28788688f1f143c8bb46ad80160c0c18e81c5233a084c55c81fa8a1b12f424d8d1f2bb610e471e850d01ca39a232dc4c1097227322b7c56f05de464c32d40079ec60824003465b8ade) (q (ReplayFast.packedGroup 6 0x1844288871b053a4f6215bc5010a2a1d0c38d829d8cba0ba20bfc001034a0a04280805d03462cd414e8dfd02fd0ac6bf180f515ee5d4a14ec50103462cd41cb925f02ff23d404dc31b05fe0c5c369977080bb0a0428081a50002068c02e86150eda198c38d860d0cba026c7108b3512ce0c14296817f26fa450c0b286f525fe17c4032975307aa48120bfc3050602388456e8b3502b2002cba4830f0da60a7497f8ab52ea610242f882bb02fd0a7656e82d504d210240bfc17f053a2b6456a8acb15a218a4692429d853a38641488e7d030a375a14ec18103062b0c1488dd082ff05fc56c8acb15a23044559417f9a022b7459e82911cfe05fc6ee405d853a000400586150eda183438d81a50502068c2808b350602259c182832b065a14b431c805d228617c4bf180f522c65d4a02ec63901365d2418782b105e217cc75080f500b90a7600081a50502068c280800b23ba18447a1979f0bea17bc1c985ef166a259c282852c8503002c00082811dee069447a8eaa850348ec7794277974226c42c189b480bb5f9c59c85af03c1000602e81930001028e6b98d6f1509000602e819900021a3c1fd80a284b75de429e8543060609c4129cecd03c1028e000805d031a028c347819905de0c6a051c68f0d2e1a4c005809f91de065c622405d80021a3c2f0805d01463be40378083013e094c39b875f156e096c6ff97d684b714f429f85b7103e2ee4184800507463614ac2807f00f658e2129c53d0a7e16dc4128dc8813f000404f805c8147017400085e10bd6028c04182532716027c6a980f1156e37fc18182dd06120c3415d409f8bd217ac0cf88b7013e2442129c0a3000201742f085d904a6096c39b866a84b7020c00283a30bc217a42ec8ab70cd210fc55e8bd50175094e000805d0146041c087c737000d028e02e80010bd6028c9c5810f04d65f7ca8c8309194d043e000805d0bd217ac0878911033e027a0f8c911000a0e8c2f485eb0bb2110c28a809f8352027a087c10f020d028e02e80010bc217ac2ec81c9014604140f881f32a32354433541f3922202c428981cb000d07c602e8001014604142f085d91be219ac0e5c5230ed9028e02e80010bd2072c05188b706e224440d48baa8397000402e86fb0393041c0828ab707b9042e2f085d904b5041e55b8ee880bb000402e806f1df2178408387372eb1041e08382ef0002017403780831dd227bc1ee410780020174037853d0a7e16dc08387371b9d041e000805d00de1a3c6318c5a80df14f429f8773104a5c0a02ec0010d1e17842ec805d00de0bbc08380830ec622140d288b707160b8a083c06f05de017400085eb020e0884085810f04d65f7c078837105ba0e14a8c410f800a0e8c2f485d90886145445b410b9dd25f7c1ee410780de0bbc17680010d1e17842f585d90a7e150c0038d510cd20334266925f020e5464aed86fb1dd1041e00283a30bc217a42f586930bb209f4b0889e90df641c2037c05d00021a3c03787631aa20c6a066c06b00d2220a051c5eb0bb209f417c88b680df0004347853f0a8600fc003800080bb000400283a30bd2176402e806f05de028c3b68737087e423c77440a39a5a33640b9817f1a1e5f7c64c406f800248a402ec001000a0e8c2f085e90a7a176429f80070eda020c39b805d05de3ba4bf1843f2bee01e405d405d80021784bf180158d1e558410c831c8027004c68c813519b9004e099813f19c5001e2f085d90cd5000602e80070002004c293806f0a521dc428e8199032e064c477818d001613ac36a92152a26129c25e84c5299e0c84bbc801523ae398c59b81f3012501be00080130a3a14a40cc81970326063402e800b09d61b54a898371094e12f4a67832105da5de4a4f945701a601bc7bc8e63002a024e9b6804106ea2b2c56a8d35158d010658a8739163d005673a89bd1e81004e0008ecd00ba0054bfe8aa30332065c0c98a9f031a004c2958eab05da0bbcbbc949f01a60104a0693fb27aa0dc41f0806f8e6e01ba020ceab293e1b3c18f977905de0bb454f8ecd2ffa015455180410ee61cdc185406f9c3603346f2844d0f1501069f6975910060dc449c802f23aa0ee42248b3723ad004e0008ecd00ba0054bfe8199032e064c54f88ef031a1dc400982ef029a0c6c18b95cf0d221b4c0f185bf008250341b8806f0a5a5d6c74c406f898601543b8852123120efc9029751123e15ac5d88b1b1816056c5c8404180023b3400580a28027000400a877100ba06640cb8193031a0104a068371002614b45a9975b283d004e54f8ecd27f616fcbfe82b10ee22a8c0058647056e08f4b1a801323120c3c97d4041802a01bc296800103321dc402a8ecd03260104bbc8aa314ad01be000818d00aa1dc4766819303320104bbc91d700ba5ff403793c91cc62a8c0cb81b10a42024c1b584730c9a37145da94da81270fac02a40418636135418b4015800201545518199032e063402e801505de5de4a2b80410a465d5c3b1837128160faa020c001002a527c06994572ef20bbc1768055154606640cb8193153e23bc0c6804127721db439a8093020e14b4185863b1921041e005844b0c725ab4bf195f70ac23334066cda11a663c546f282c710361e2c70d828d0186328c1f487970f06081c7188f6101aa3e92049c055154606640cb8193031a4fec18540418002) (ReplayFast.packedGroup 6 0x3de0dc8d26813f03dc0c680f7024a1a3c34b86930d16064c04f412581ee14f42a197791e162af41818129060103de0928ee907ba27bc08280051b820fc436b83a30bd20a0c6a680f702da126c6938cef2aee137a0b6c1251dd20f744f780050746023c2f48f6d02fe0a0caea80791a9a584434786930a7e1a2c97d8a25269a03c40418701114257a43b2906302da14b20bfc68f0bc21a2c383956d1141049629e8543250e049428086fb0a1e020c39b8d4f09c201dc0f08304824b4a1c09187370a22145ca8f8123116e14f42a181251e162af4181812984e20782092c123000a0e8c2f085d90a7e150438085210a460cdc19a876f07c619a4203928e82472fcc50d8cf502f632fa07fc083017502b60568c0318fe05f467a40e98d1e1a2cb0588f50e1500660058001003204f4006819f0a462adc2888ef0803300340cf800101d2003455b8019001a067c0008ef101fe10dc748850b025a06a4000800b0a5a5d4c180946f0252502207fc001001a067c0058ef1060251bc02ec4fd0a1d0066006819f0002132a006c05d001a00640058001027a18dc38e85230a5614a402a80ff024605fc4af8ef12e9e1674881890282470174006800b000204f400c85230a5203fc307871d0a223bc410d81231d8e576c9bc9641290e23ec5fc875328ed048eba790f081ff18dc38e96111ac2144cba785508033002c000813d0e3a023c00c95330ea61d6ca6089cd26fa450caa983550a4613842ef85f100ca00c41cc97ea803318dc38e800b0a462cfc77283050ea6263c783400d80020034905800d00020064074c71b0eda34bc6ca81771a21006602e80010016071c00c817f0bae197439f951f0002003400c805d038e05fc31c895f035e18ec29684fd01e2002cb0782ff0083099ca8a4019838e003400c951f0002002c3a085270a3a126c07f805d053610e421b86d5094e12f417b805300820e24b2085a280832bcc61080e71c963074190860f0c96572414e86350cb2125cbd783f9041e024c074824318a20d740208b2281d32d3c6034093ab362e8200cc4e701fe071c02e829b086e0034000800b024606bcaed8019055e0aca00cc0ff06560cb402e800d001600040e3829b09ce015409181af01d20f9430795db26f2091419084390c96572422a84590896148409282610db616ac8a283050dda046407b809304d22ed4822900f205e40fc80290371ff2039c1c88289119a0062134c1b302ee06d41348bb51d4d024e273805f0502407404990248503038c0d98bb508e2389c8404123ac1e5b0427e87cb024614b207fc1c700ba0a6c21c843700020a0430786d501fe3bac17f8b031af60a72140c29b038e003402e82810c760e24155876a8503000417f805d001a071c14d805509ce10e421b860f053a18e429695c90a160a040d7429d88462472140c0010eda270c14083131a090a6e0e3800d00ba000400596110a1e06bc27e851d0a42139c02a960f035e0e24682831305360a744ce826315da2f2422f8c72855706bc15594bc853b05dc5f0852f1aca3efc7498fab221e3d3a14dcb9d169214bc63442819c3e321462592f302ee1f3a134c77f0f9a05dc1348d650a5e4a441258fa284d33e847d887d11f51090e0c0852f1e05071e006805d00023bc410d84a50a4e071c078895f035e090c3d28e0d2d4d090e13396c105fd071e000800d1de2086c252852700ba002c121860f0e8a071cae495db2c821db447d41c78002003400582430c1e1d140e381ae848700040068ef100ba002cb088cc3035e31c40e3421b8046019c08c41c79aa243c20bfc0f102c6358204ecff11a51003602e864b0002056404e8721034606940b583512d0a4774aa985df046a3abc03a80d328e226dcb0083012d6a59e44b380550a5a112c00682bb056e2ed46cd8d9d201d00364378c7b0019027602e8001001606940d1809d0a022cfcbf385f5060a263c37d850f0e36183421b8ee512ce14b42828de6813b0004005809d28e22cfcb0580670a3a007204ed23b0eda301202ec00100ba3e14005809d102604f63069516813b000402e920b0002017400584fb0eda3e140bf8a750e361984331865d03ca02745bf83f5027a071c14e8321029e0bdc18781190daa03dc29681af189e01542258459012614bc8168eff20660f3480041c79b4a06ba09ec00b2d820bfc10d81c709fe143c20a83890a5a1b5477584bd0279071e2f982690536071c12196a72bb105fe0bf805d0002482a0bfc00100ba3e14140817f2c96274a0bfc00100ba07940bf828105c6053c79a84fb0eda1c6c7c2850f05ee046436a830f00560094296977d0486379a171c00109f61db438d829d86361a44a8982ff062e341c0e28213189e07ea140c00100ba0a04000805d03ca13ec3b6871b2d82002c02e800109f61db4306871b02fe079417f8389053a1b5477584bd23463414581804f038a07ec240894f1906078214ec05d00023e1427d876d0e360bfc296850f2f8a0494b738d0727610a063ad84fa82ff000402e800b0e3e02745bf846d10dd017600081a505020174b2586fa80bb00040d2828100ba05fc14e937d227a5a9ca3842b788e20aec15b8b3c85772b645648acb093e2b4215bca9d0a5e41fc1488ebc853b0404000829d056e183c080850128e21becb53871b0c760ba215bc5150c1a0ada14ec5010202))) (q (ReplayFast.packedGroup 6 0x78410b40cb802a1a2c34780cb0e163c2c0748a9f027503a6065868f002a3b349d692828197005400283a30bd21764a4f939b0555015e02b80150d1e1a2c07481450e1252446a78ecb002a52446a7853f007a004c2f085e90d2e17ac973954d1d9a03ac0dd93ad201a0ad406588ba828b03a402b870305da0054a48954d014503a602b80150bc214f42ec853f0dfe265c335914b1d9a005204fc5eb0a7a176413e81451509015e04f868f0d16015c38694570029027e2ec80570d1e1a2c38692eb002a1784334809f000a0e8c4f485d90bc219a400980e8813f1cdcbbc876f1a9e027a065cd691aae0a2c6594057800a0e8c0b380150d161a3c02b870b02da272c065416d84b6032e6a7816c80af1c04943401581960cbc02b82ff002a0a040a8853d0a8650dc17182610dfe004ca3880050746153c2f485d9088e349c6e48d7d1b72324c684813f042210ac47083c685c70cbc06580570a7a150c17f943705c6180a140c32f00ae0c02130c32f24f6032c347868b065e1c2400a840524ca015c18082ff02a21682129d2471411032e02b801500261b5c2f085d9065e0c0417f82610dfe19a446e8a0b0196094c3e482111ad9098634785e10a7a176429f868b0cd609843844253800a0e8c2a7812500722f6494a80ca842f00141d1853d1ae6297a07bc0050072349c94a8d7c81d34dbc0744057802a00141d185e90bb2015c10b825302a203dc82486f7050103de00a82172716015c009908f01ee1bfc002853d1b7235046e48c930a8e10ac50c42a5a94a0b9a129c015042e03dc381938b0605085e02b853f0a82005401e98010dae001401c8d271b5a35a4046804907ce03dc38182a51af9059e4f482aa81ef015c6e540e9800a14f451d8a5f0752287202bc015007a00141d1868f0bd21764345805702a20bbc08c802501d202d4274840508863b2c38440e980ae005417781510d1e17842ec868b09d210142aa81670e11027e291851280af027c02b957f0605032e6bc8d5d0ca2360202bc5d90bc2015c3348015007a004c065805b1415032e347868b013e015c38487370bb21784334876e80af005404f86ff01d2032c141805681d3178429e85d90a7e55fc10f866b2295032e009809f002a1bfc02b853f0a8200f4c0080e9000a34b46df8d4719b2343c6c182091aee56f202bc0150dfe10142f085d90cd63b5402b40a38bd6176413e8005074614f4051409f813e005438282ed0e06004c00283a30bc217a429e85d90a7e150c2a08665007a032cc0080f714ba297c6d9881f2cf21f5cbef909708862f1c6df40f7800a4ae46a340cb8e0a0bb4381801301ed027e29f8541002a00f4c0087050e0617842ec866505da004c00283a30a7a032c43e809f1b6635cc52e40f7800a0e8c29e8d7314a1032e00a87050e0617842ec866500261a3c34b86930a7e150c345881f14ca23e46d9830d042e59e407b80cb17ed005600a8013000a0e8c12942e381060b3600283a30bd217643e340e981d21f5c5eb417f840608046ae4015865e05fc00a8f0a82ff0cbc180868b0d1e0cbc3858737000a0e8c2f485d90f8e0cbc785853d0a8605fc57a42bb8cc61dba15bcd13178a4f0c54242b3800a0e8c2f485d90886285c3da8c8884a727a4abc82528557004c144429d920e258a14dc9410a590a26002853d2b450a0e2808005074617a42ec86fb0a1e020c6a786f709c109a60e3830484a7001429e96871469071e00283a30bb2150c10e92fe82cf1cdc28885230edd04960468d2301ce345a083cd1b0282362a07bc3071d6103a60248043195902ce00283ef07e236d204fc68f0d26013c3eb830d2241004e0748013013e14f42a180f70e06553417f80b31ee6094a07bc5d9013e004caa6868f0bc21a2c335832f0e12228497340e9813e00f44f580128167004ca48809e80af00f42744013813e0494009803d2c1603dc04f8013007a0494b0580ad02a2138c0748005074617642a181c70e060bfc7b4807725fe020c05985168027071c0098057142602b202bc005074617a42ec84431d96177408391968027027c0e38703024a03a436b853d0a86582c14182ff286e059c3e4853f0a82600400283a30a9e00e42ec8543156e529402b8ce900264bfc3c0824504d10a0e2ec85e101d2027c09282830cd20be40e38703000a0e8c2a786d7007214f4144805b0a461d842888d691b9235f49938d271b723994073813f12aa50ea144c6970ede020c39b8d53059a3dba141c15101e20a0613587a484d34a443fb8bd90652577a0b3cd5f19f605dc68b4125813e049401e932e824b027c34785e102ce3ba445b8125034a14040d1875f1edd059e04f868f0bc214f42a18269011e068c0d2900d02ce14b43af870306022f8c1814167800a0e8c280816713d23532134c09f0d1e14f409181c70e060c0c1389374838f03a45844125800a0e8c2f485d91dea3ba445b8443024903a60e3809f0dfe1c1400283a30bd21764134844305023ae401e851701d24062140c09f038e054447e4269813e054437f84050e0a1a3c2f0853d0bb214fc345821b09d2434401e866b05fe098610f914a8487584480641c7813e1bfc38285e10a7a176429f8abd0606452cabf866a82ff09c435841298a7a150c094416d8a7a150c28b812981061cdc59841258e6e145204fc32f1e16027c00acab70029) (q (ReplayFast.packedGroup 6 0x3724b008d2701d2028e051960b0199023600380af00264e8407b8dc90a7e14f400283f32c020e8c61a8c31264e16140098999000e349c0468a3d0166028a07bc01318e903a629e853f2b1103360038013000206e2065c92d0026287a062c3a914c102be00380130a7e14f40579579012502ce17980f6815f02bc0038dc8815f001c00283a313d2004c0039579179602cc29f853d000a15046938dc11b7202340a0842b19260314057964907fe271c24d86852bee355c0bf8784818b005c07f40af800e004c5d080c51a4e37040a0808d0d1e1a5c0578c15098a072442d40af80262e8406280071852001429e8c230856324c34f8aaf020a491498a8c1e815b004c29e853f1799028e00383dd28ce3ba202bc0130a7e14f42db8007000a37046e48cd3091a015a00acdcb000f00540038065293e49ea00ac00700ce01ac00984f1002a020c0038065004245ec051800700ce0194034806b002617ac00080ad06a201ba051c0af00260334028804d0a7a14fc47588ff11e223dc2c189da802b0aac00a406f8a022ce200ac013000e033403580cb000201bcab3801505c901be00980cd00a2013429e853f015e55944cf827713b5005e00982d6800f001c08580a3000e005c041860305fe005c003808300de043c0a797c902cd005e00b806f0196043c0838007002635443b68ab70d1e0c7c3eb974e80df043c051800700de020c30182ff029e5f240568283000d01be009810f0146001c34785eb0a7a14fc2a18107015a50dc07882ff029e03a40378d51156e0c7c89587a4821f001c051810f01062f6a087c007014614f42a18305286e0b3200ac53d0a86005477a40a3800e028c085c0f30b9d028e0098001002e17842ec810b0026001c051938b0002005c34785eb0a7e150c083810f1aa21dcca8c826b05aa07c4266410f802617842ec866514d2085a051c0130002005c2f085d90146042e39b83248147005c00380a3059a004c00085e10bd61764bef810b0cca3544a8c410b800a5564bef938b0026557c43e8cd71a5636f46868d45196a36044a98043041235da051c00704d60b3200bc00700261a1403e91ab0a7e14f4003801306ce176434580170e7e1a1403e807925c616dc2f595650146041c1ab810b0f4a02b4159410baaca02cc08580ad1409042e29e8543286e0b5463682450275028e00986fb0246065200bc00700261a1403e853f0a7a0d9c9718001235655940ca40078bb217840518669021604940a680070d16043c39f80132af63b340df8a9f13960634075801717d1049608580070146043c0418013000a0e8c2f0853d0bb2150c33481252ace0544b058ab700f201fc3d292ff164a02b43e48144824b1764345873f010617642f08669002617ac29e853f2af60494b3288251ada34acae89002824b17642f08669002614f429f8125104a35b46c895d11a8a092c541410f802617842ec80010e6e0862051c0130a7a14fc0ab810b000e028c08780130bb21a2c39f853f0a7a16dc09e816d2c161404259812901ea004c29f853d0b6e17842f48697029e089420182b1053505b608580070146043c05681679a9e0a22087c5d90d161cfc04180130a7a14fc094814f2bee01e43d240a38a7a004c29f810f0b6d001e003816705c5001e0b3810b000e004c0b685d90bc2199c009881f1772561417989cb0145059e00380130a7a14fc0abcecd153e16f2003c10b002617842ec8157000e139cab385110a3615543b4400782ae004c2f085d9000e0b42083d235020d04962f585d904f600141d1853d056d041e6a78514800f004c0ab8007021614f42a18d51020e2cc400381570026354429f853d0b6e042c34781671ee5041e2f59143024a02cc009853f0a7a16dc3258005007214dc2ec82f32bee09ec1ff835f0fea346c6af8d87020e1f4c69b8d8907222e845028ba31736031458b82070a924a849aa872d267505b6a8f84e682af004c2f085d905020ad2003c10b000e004c2f58d5105de055c37d951882af001c0098d510216055c009868f0bd6176417c827d02cf07cc18d4007800e055e00980010a7a14fc2db877304c1042e08581570bb2020c2f0816704b619a20b3c0130a7a14fc2db816d0609055e0858737002606ec2f085d902ae15543dd41578e6e004c0008166821709a418081bb04d2042c2f085d902ae0bb42aa8305038e08749db42ed85ca0ba6009877285cb004c2f085d9056b199c03742698216004c00085e10bb219a413080130b21098600985e10bb2086633395b68217004c0dd84051106086429f853d0b6e042cafb945a84b7020c12d41bb856a0c0415a8261010606ec13442e3802617842ec82d18cd21dca0ddc53d056a150c13080830375098613082ab8556144215ac2610f2a1cdc155c013039509862f085d90502199c13042818026178429e85d90a7e19ac2db4261802600141d192cd00ae5c0a12dc53d0a8606ee358830480af004c29e853f179e015a0b6c1c70601059e29e853f0b6e56da0a2d55f05a104ee6968dc71a8e356c04681410b2903a66968d9302ee343a065c0130bc217641924057802614f429f8c2c802b50dc1824013802623bc00a401381960054aa680570196005400985eb0a7a17642a194911d9a09fc5784013802a515c38285e10bb21c0c332881f0bb2005400985eb0a7a150ca488ecd04fe) (ReplayFast.packedGroup 6 0x143ca0f83531d5601cc17981950d22025c1af8afc812f235c8ce831e80e73b34bfe941f0e3a0d4c03996310ea6014a039c35f21ce3f3484f8e5920ce01cc1268a9680bf23bc7668a9f00be03bcae7949f06ed017e04b82791e7e4f3c38e8ecd153e002c2878cfd00be053417981bb02321a443a996291c85025eaa694572356053417e945f0a1e017e1638bd11c3501761928199031a065c0c9833500be025c02e871d0a46592c31b85290a260154551813d05b646ac13e814d176a0b1a09ecaa32c96144c31b871d14b2002c398905b0ea636c40dd830a80bb3b3454f8a590c2202949bc809b02a6573c13f82791be639542f781df2bee1db4683805d29090296a2b8298812f23bc192405f827a0294192805f28ae0d34a0f8335033206c454f817b0396592c294852b0a26050c02a8e59213e43b41799719012d072e005876d0a1e48ea0bdd75711f639543368c490a26210209ec0a5064a017ca2b941f027a145c19a83250286072c47d8570827b147402a85230e3e0294192805f28ae0d34a0f8335032e0634325800b2476527c27e80d3059a0c3c5da8c271cae427475f908105e60804128828a814b0c9402f945702a60d34a0f8335033206341a981970c96002c1af871b027a183491d8a9f125e0154287852109fa341c1f080a505e60d3c1de8bb504a205ec0be8fe51fb63a4c41d8fe082f701545da83551c82378c3f38e2e814b0154052817a86ab21bc72f417b86aa05ec5da8df886ab2ed4709434f85e6046401683b4867b3fbc0be8e7482870cd4192818d15fa144c0e5894480bf0c941a68335032e06340cc836700aa017c0a182999a3a0c02052c17d030a0294777414386ce015419a8325033206340c981970c96507c1a9834f028605f414c8dd3106a376214cc08905320d5471f820d2b420a1417f81c501350a66044833d07162c4c58f84d11c81050e75483931c1e37547098e0902860a621c9cea900660e4c7498e851d16050c759804515590e4e0198043072630fc7d78f491faa0fd409a8aac872702141c580a51f650e2e146820d2b410d3ea0f8649069e1f840a681bf07260e2c7df80a51c150e2e0be838b1c760e5e3d8828d0f32122a1c9ce8d02fa376a1c5c33d02fa380472680fd083e0a7a02fd41f00be391c05290c480bf0ddc8d5941f0c960c0408c805f0716394c05290d6871708345da8cbd1d7d0dde0a6830086cf0c940cc81932a250d5671f8e031bbe443c71b434f9c9205f47dd434d864a5d1419ac32506670664193c19329bd0c9619983272ae20c946618ef0864b006448483250a250c9e00c8909066a0c9c2894335866658444a88019066a0274778800b0d920b5c19793d305124a0c38681d51ce50cd6509801886670cd400c832706650cd600c89090a260cce5098f84864f0064192c71f09fa0b5a164c1ab24ad0a2e14582c9139d0c8e3128890862b032c52486bb14d90c4e668831c861b17ec3048a88861313ac5c3430789d62daa17bc20d272e0c9a04cc6c70016073a002c00501310036002800c8033001400c42f1800a32320b1c00502c50bb60028e3485d3001421d42e5800a108a171c005074d0b5e0028e6085ab001449542d1800a107212ec00504b90b3e0028420859b001468242b7800a1baa0ebc00503ad0ad60028f8084eb001413a42b3800a3cc2158c0052e910a8e00282a2855f001466042ab800a1b4214dc00510310a2600289d48507001422d4281800a11b20d0c005034109f60028d60839f00140e74053800a014a13dc0052f0909de002976c84df0014bb14269800a5d82130c005298d096e00282f684b300144e64243800a57c210cc0052981085e0029604840f0014b074147800a051a0f9c005291907c600284ba83930014a6441c7800a546a0ddc005299d06e600282ae834f0014a4d4195800a1d2a0bfc005234505b600291ae82cf00142534157800a17ca0a7cfc50cc632da0a2c15b164504ee1b0843c825322bc37041258e92491c35f8a448247177c2f38664821f056c3ce410baaa62baa01fc02b007d041e3108412820b083c99f40ff8e5229fa07bccc309f503a600286ef05ed0336352869d1479032e35b91a8818b5a6cbe940b3800a11fa057c0052a4902b6137969081530dd44f840a38c62152a04fc6310b15024e09a81a6811b096476e408380720b3a02bc0430151005e2fd8d02802b050442d4013806e1b9a003c137107900160468005000e17842ec80131b920054aa68669011a5534174808d0a7a150c0418ecd292207840494013800a023400b92e6800b001c00283a313d2001c04680050026372402b8ccf192602bc04f4057800e37240028dc119a612340568057015e324a02bc057011a03bc2f0853d0bb2150c334949f286e423c17f4013800e023400b801318c2334a009c0070146324c0028013015f10ac6dc4013800e3704002848d0146324c0098a15030a00046c640a3802614fc29e85b70d2602342f08db0813f001c04695fb1a12004c00283a30a7a032c0be8d8d05de0be4ac3932717cd024e003800507464c9c04f408d800e02bc00283a3011a27a4009853f0a7a001c9d080f71b92024c6dc80050166028c49683a908be10ac5148243192502ce0518013000a14f40628a1e8147004cb0080070146349a046c007000a0e8c4f480af011a004c00393a101ee))))) (q (q (q (ReplayFast.packedGroup 6 0xa1401484b71ae24304a0b90611a0e3342019c3ff07a24304668941720c100a60c68fb703263dac07e801121760a7c85b81971d6e1ec43cc80891c4a03042258199214e57ac83d84b121622a7c6b883db07c20e742bb82cc802305540128011096a12ac4dc4011832e42dc71281931ed606347db80fd1d6e35c4858878d01ba0fa401480110f623c5c52086f1212500a63cc84b1216d009601480251f6e011c19081fd033e34ea014c02509b63eda012c07100fe3adc17d8047027e015c0148159006607f403b90b7026a0b4c070849b016e45ec85f8e29004a10e403d916f019d04d685b852f217612aca5240e185a6147473b90be819f217485d90ab029102de24d80d72536070a03fc057005200ccaed80b700fe1164ae440b7886e42fa03fc0cf0066011c190807f1ae2069c0dc8641100a0f8203dc439216e1fac8574057805210a40ac80471c8a3b3480989af027e201c94287c1234900a6019804701c20bec75b8ecd2026035c09f815903fa01ec03b807f216e04d402b80b70052009422594350f2e1e0c01a81191e2d015e8098e45135e015a014d013017602dc01483db093606fc0e1c4bf1ed506fe06b813f01fa563c3e187b129965204851827120c104d61f7834e81c301ec03b80e1037e404a070d0b72c2239140fe81a91ed60cf417a4033806601c67669012806742fc019851d216e0b4c2978070806700cc287408383523ada019c033217d01c6a5290ba806742c4024804703fa01c472280330106404c0c98f6b026a42dc07083e9247206343d88fb701fa2902041c0711c8a10a402381fd027e42dc858804907d20f1ca598fb70f26020cb0a811383463ada041c1a314cd01c621490b10092011c0fe8439216e42bc1f780390226404c09f80e500e2020c3bb90610896299c3c4821f0426572483d8565050a07b2089d0b1008e064c7b5813501ba020c0cb8e2481bb065c5334071a1620e4401c83ef0092011c0fe807b00ee01fc09f80e50dfa1ddc40687892e12430460d907b0386020c2258a672b920a14038408380920fbc01c81fd0eee20844d0807b00fe296cb3f8083124101c60fe81e6808f01ec03b807f21262f7410e822520f6418486081c31d9a404c03880dd216e044c8588047085242fc21c90af210a0e441d6881d102a1f7441081e92bc20a1422595c914cd011e85b822501ba0874830807700fe01ec5ee907b03fa01dca338fb7008e04cc09c838b1ed5011e0728037008e1ddc3c984b10699044e8498ecd202642dc072822500e2037410e9061006e01dc03f807b17ba41ec02381fd06621dfc3e681132c4a430483090af03a2091405d4113a12608741128071217e430408984390fa9044e849822501ba0874830803700ee01fc03d8bdd20f6011c7669013216e03940fe833102261dfa198c07700d201fc09981411ed642ec1988cb881bb0d2c8604071a1263b3480982252182391403881ab034a3dac7db80dd06970fdc85b40dd83fa0bd485b408585de428a038cecd2026391410e906100ee01fc03d8bdd20f6070c0fe90a7010a3adc03881a91ed501c60fe807700fe01ec5ee8225043a418483d81c31d9a404c72290a7010a3adc06e90c1026601c485d94170f6251340d18fb680e304cc72280dd044a430403b807f00f62f7483d821d03fa01c478b8fe3069606da1cdc03d228d01c68308037008e35c437890af07e61dfc3e681d105de01c2042c0dd20f60214af587970fb253321c9c1412cc10c4618881a087172adc78b4377842200221b3c02907363db21aad0b1069f5894857434dac223ada1a5cd670f7d0cf61fa83e907de42ec85890af08b212ac9b1433582b62cec219867b0d0647eca5485d30b960d2a192c15b2add072e00583a519020dcc0e5425d8c1e105431c930704860974aab404181e20102054c0a913f20dd450842ed807a5ffa02bc0850086037401980572a4d058e27d82ed02c602b2187c47503290c2e29482d285fb068418042c796124cbc94385b329b10a2e01e9286839f1b1c0e7427d8a4e09f44c18ba12e2a281444387a30e9e233c8f88ebb16b909f62948ba484a3235c6388a84849b021c5a64201899201ca0e5c1591a6105ee0c5969a82a7000402e41438a1e22b206ac76127b102969438b0925b623f204bc839253d01ce8fd877b10aa55bc29985311a7248da02fc05d033206340c9805f00e60b4c29380a5012e2cdc49790e6812f0d4c3da892f012d02960cc818d00e60b4c293805f00ba064c0cb8143166e0294a2b9512814b0d4c05280ef293e544a052cf3f187e4f3c2f2407380be01740cc818d11de3b3454f8193032e01cc06a8b370a42149c05296ab02f6054cae7827905e633f428794df061505eeb5583772b9e09e40ea809a81ab02944778ecd153e03544778ecd153e054cae7832f0ee239ba0a1c05d033206344778ecd153e064c0cb814302f603540a995cf04f20bcc5b040d581aa4f3c79f83772b9d05eea2b91ab029a0bf4a2f8b608287017c0cc818d0326065c02e8521014a23bc7668a9f2d5603540a995cf04f20bcc57e8513265e04f63b893d881ab276404d40978016537c91d40738332064ca6f941f00be01740c68193032e1dc47378b370896149c5518073176a0cf2039cfd11ef63b0c72d90ef026e035202fc05d033206340c981970a4614a4295805500be) (q (ReplayFast.packedGroup 6 0x20c2a686532d7e00ec23595c7020e05a4204841108863564aed897f13120f644c94169911e13d4123847d12163562034c16900d226da11ec4630d7a535a11ac46515bd04ae3b18b1c823b04ac03e811c844b1a749b0421f8ece18341978eb88437119435c421993e64b3c4fa420b8416192c9ec836f0ee207e436481fd065e4f4c55b83890625082e32586d30e36002c9ec836f03f209ec3b88ab7055e05fc12d805305aa5c3418e96e7009615b41724089930a022440741fd8d92238a0fcd32f0ee107de29c83a915821e1a0f8c72301c107b6446882d0bf610c432b80a1057a4f420f4c05103a1079e19581db05fd074636a82cc8397214404341c98bce1d648a141c3870a0d1204cc60d0ece026498f41c1825a5b7a0dfc2610a1d06f6486807a80b301644ee41b98c6248420dbd4f7265d063e0ef805282831a740c7408f8282500a006c00d011d05c600681ca82170034085412b801a0eca090c00d1dc504760068956803b003400e4113801a1dd2040c00d29a501be00683a480d700346474069801a322a033c00d2b9d0196006924080a3003463c404f801a30ea026c00d1145012e0068bf8806300340184023801a0202010c00d2a661c743ad875304b2183c64385290ec6002c31b80212286012c1ac402184b2002c11f823b004614441cc848903921334010807918ee5ad41dc404b85e20864b3740238a2215d2010c23529610036477800d034a04ac46f802300aa019c028802100960134035821b09d2347c3e58e3d1d1202d471285b0801b003409588df00460154033806500d201ac429806f1206044c277400da3ba01a40068065009e0b8409581210021013e011804f023a24ccbba852c825704ac00681b68243003414e4023822623bc0118021009601340dc81bd0a3604840b8974e824304840dec1b9001a1dc20dcc8df000223bc27588df00ce0194034806b04361f2c28e8b38836f044c3b8400d91de237c02681130019069e000874482df188c8c041618cea14c20a4d1670e9104d635f93828257013c02686cf071a0c7a08ec3850239048636783812519047618c8bfb04dd025e0b786b7012d044e027804d0d920cbc18e40e18c4a5c8a06ec6cb2f29035e36187612801033e16f93c9002103065068bbf06c22c7a05bc9fb141a28043578a02811f18740ab8237050d02269fb8a46810b219c469880909e9020e10682110ca901fe1dd873c80f70b7c008407190ce234c8a740618d921d9c484860d0b5a494c2ac839b25c1016636a924f03f219040fa823d07ae04ac9fd405783e2484a014c3fd22e9009697e8010802b580401e89b880270e4401c80490416018441388112e12119422f80132c3a1b5ca564011805242ec0089013216e14bc01980292176004480980251ed600547db8095216d005600a81128053005475b81ad004a35c401481a1095a381a014c0151d6e00440d190890022404c00a8eb7216e068c7db80e5004a066c7b54025810600560128fb7002a0044809960b1e2e00a406b819f1ed6011e4bd8da6802b42dc0089013217600a406b852f07ea0054019c49b05a500a60128fb70052067c7b540298022404c0128fb70052424c01990bb2c163c5c0c090a3192e0002019c0110066404a014c011202600947db80292c1642ec019d0b7026614bc1fa80550936048442b8148805300947db83210022404c09990bf1e2e3f8c01a81811952023c85187ad0f6242dc3d08d97005234f410889e321824c0c0e28be304e201e403a85572fb613a41d5962a8053010c02c807b037a0d52012c0112026011c02b8f6b01fa00940bb80290066428c83090930002082436b9618804b004480980571ed604cc06b81b700ae3dac00880252025015e55b804782b2004480980d71e2e422402387a10f82369a023cf170022404c09c8159211211bc00890131e2e056484480d71b4e112c78b8011202652bc0ac9089008e3dac07d8089017a1efc3db816109e6015c53390b680af12fc296936305923cccbed40478022404c02380258f7e1eac01240479e2e004480981592112035c6d340338022404c0bb80848053056400890131c5205dc17c90a2804b04cca26401183263dac0c6819703323edc75b90a701fa004483d8291004a1e5c3d787d9148232a40ff90931e2e0bcc8304025832e06347db8199214e004483d8eb7052200cc24540118052004403f90ba802300a401280110936064c7b5818d1f6e03f40cb8137093a42c40fc811d07c21ec43cc80468053009414281931ed606347db80fd032e3adc01490bb026e42dc712965a805301e49734025832e3adc0c68fb7004a00a485d807103f6158c03f840107fa015a03fc011093633f2038c0292176004424d81931ed606347db80fd032e3adc022802f03820714830803703ee60048588cfd0112100485b90af09620e449984057a16242dc8578391079100a60c68fb703263dac07e813729a2004424d81931ed61274858818d1f6e065c0128d710f32011c54f802903f6154c1ed40479d6e112ca1a80339c4a42da014c02f03ee0f7a008c18d1f6e065c75b808903263dac07e8199214e004485d829f0f621e6485b8e25096257ac24580c1216241ec142844b005200cc476818d1f6e064c7b580fd002242ec14f87b10f32065c75b90b7096242c47128199214e0224af5907b0916) (ReplayFast.packedGroup 6 0x4dc1fa813908961134871936321be04fc3d687b1250a1e6410280ab057e122a09fc0951fa2040c87780fb1ef604dca26413981f6279c7bd4103802602cc03c802919f902ce6308012812b57ec009402980263654a5d810303a1004e014801325e6281201cc00b007100a6014800b21e600e637d8501165100a60098fd1205603ec7bd90ef21d64bcc0598094802740ac07d8f7b008a36540a880130232582c0d090f3005a13ec25684ed005257f427390f51c5a437c36b8147026a00e47cc90c680272814815813502a203ec7bd81332c1600a47e890e3027213a41e783e5080a437c87590f50072004c83482f3218e084407e41399b2a12b40d040fb8326059497981a9033e3f44815815f1d86052c871813f1e5204e407d90eb09624e943cb414b829604b40b4c3fd09d104fe0cf8fd102be36540d48ec3062240ac863813f08de1134875416582be281206bd0c70412035c834415f956e067c3e540fd81fa011407294c2826b0394875404b80965c2a087d59d0fb607fa06bd0c71b2a080c10682112106428c87a83cb0545034628e82d2817f426401785728167126c02a406584460192027c215009d00161978004814f07f409e40a3810a056c186840d014e0d7453780a327921ffc1ba80be81470214053835d151229bc19c800b06be0d6c186842909e6028c2878250814f0214053810f0166189c2be8ac681670214053810f15a618c431993c90a562d8a053c40d02b606741868a890baa29ba051c22d0c4e10340ad8539061e2afa042c589141501c60dc815f2ca5018e03184290a2e018c507806313fa11844ff8713081618942fd864b159e4d5c88f8db7118e20b4446888f133610c4329865704920e8c2bf8773140e185c4eb406393fa118404280a3140e28142058625085a21d498689fe80b30164506807100b2192c0fa8a0513fa018c51b8b2114c5018e99196bf147e018c44e40a390f227fa038c071010b0164506407186b60164230807101a2290c9fb89fe80e328146f684e7148501664fe862508c21aa409a80590e7a1d143b0835b140a284438a80a32a460efc0538a0300e236dc04240a3881617ec41b883111a6227492394f901c228242bf94890145029e38a86250bf6029c2bf97b7047a157444e8a09226620c49188ec90cf20a3c89789dc814f0d6c354840b0bf6147450086bf23b605bc05187df1411028e2c489dd1fee028c4f84085881618942fd882d106e223444784311d92029c0704059940a04d435489fd081618942308059140e02cc508842d010a234c4f89247037228244fb89dc81671aa421487610e7e385c06b857f0b4e28244448a010a36143a02cc1350d5227f402c87610e7e385c06b857f06fa27fa02cc1350d5227f4205862508c2284402c89f102d208ac116822f02ca02cc19d8c0c82d31c542fd81f713fd0596508840b0bf627c405189dd045608bc05988d3260a491c50081c1141102ce20585fb105a223421894f90b26038202cc7150a72102c31285fb010a20b44468a7100b210c4070836d0492275a02cc05902ca275a042c8d3010a4c1450180b3140105962058625106e22340f685c713b9016602c8229169504d64fe861b0c26275c5038539026a284402c822b045227c44ee81650e765a120b2ca050852184c50385d713fa11844ff837d12f215fc2c082ad2e02282202cc715081618942fd84dd1126234c44f930517ca491c5e98a0106e6016450441358ec2186c32581350a32162400841358ec25282089c6c7275d042e6839489225e070411c839d2c65033e135937b10fa5a8431d82e8817f19fc33986790d02543205ec7170abd01a638b840f0645015e3b780ce802f005c5ba80bd06d65a140058b6d0c1a1d14089815902ca143c02b837326fa554c27589b700d2169405f863109062daa05fcae5093e2ba202bc00b06d618343a281130a1e02f45b6837f00160dac05f88d3111605642e68475026a0594b42871b26fa554c08589b700d20e842bf85a5077e15cc45280571831044e1b5920a817b2dec00b94a716e9005e00b96ef290a082c287401796da005cb988b6f02d21d845bb852b0a522d5c2e48b6a8107219c46991e909ed005e0418b6d048e096c5bd836b22e2192c5b7801702b22f7c05e837329ee07e205ec71b0b9a11d430f86c716d5005e311836b0016044c1a9835706e6089c2f385f104762f9408388d3002e1f944468b43020e188c53e8ac716d60a541498cc7187202f40f1857f16ae5a2ca16845c84b7020c5b842478c962dc41b581f58ee245c20b4c64b05be0044083c89b14f9020e0418b6d0a8a192c53e8b7b020e22340b48b771092331cb98892282d317dc29c876105b22b1c3138229198a2d0c30c9540820f219c30040838106234c1a1830681072dbc5b68083020e29f42c08b730d8a15fc31185f70a8a14e438d888d02d22d0c30c81f5158e08a43598b5706f6467412341f584760a841c1864103ea012c0ab4169911a20b42fb853908ca103466296d7049210c2083c5f7020e2274899923117ca0d0c35a837302d1091e38d836b00a505a60378b6a820f188ca7c86552f6e2d0c30c8a7d16ae0b0420a8823158d020e3118b772fda163c469888d29f22d0c30c84290bee14e431187150d6e5fb434f858f15b621ec46988cf185e134426c84d707462204445888d23e2))) (q (ReplayFast.packedGroup 6 0x117c205824714a653fc5b94191847a034410185210e360a04117893512622d945ab8b590d6e27f41248b4103222564a0d810b15890926290822f13fa002c128422f81a2080c1408bb50492002c117824d1516217c53c825180025dca126c281049208bca42836f0a160172117c20301a21484117949913ad09260688bb50406148400582492ee600044ff8a01141a4c1446888512f66021c5044249976a08bc4158b5116862d148e288d110a25ecc1264247881618bc38a8a01170629fc8af853b045618248b6423d8e3227c41018719047a2c7c2908b0f0c5e0344588954f0362006211ec5210e322c3c0688203003e142c04c8b11161a294c58942038406034211cc9b90549080e10185231421080e101851d0a462e2c00597730a162dec11c801f000108e62649485151e14845b4871b177a118c2fe853110ea21cc446885101c2021c9e4810b176d080e2918b550a422dec11c8bbd050217ec1018b6908be2e2c40b84c9175e08f45478cb70afe332a11ec4c9105508e65bd852116d22d541408b8b099208e44158a8e84730dbc02e422f93fa28344ff8b2113f5089e3b086c313c103de00c8771027a03da110c32f0d92002c38d93d3033a0bf44ef831d0c261be467242158ee20042109cb911596084611c81c10a59083e1a19247170508365ae8b5719da2d62083c10716e908261608ab2840f2724487901a80c7018c4fd420581462c72101c6250c462da20ffd73f160907f63608f88811f4b3c04741f9adde04f20fbc00126b5036e1af80da83eb05ac58641ed81fe00420f5c64523a107863a982168353024c751419d956e4cba0cdc6e9032f1c0c17e404b936e143c1d8804a83274fdc0c24191a7ee234446a887f0ef64a7c57185310a660fdc108846712d5062607082cb2f6d061635086b708f234d441f83210602210cb6e405980b228b20b7d56f092a21920b3c58f0d3e4a7c32788b1039a2114b6e830482ab2534482412381d228bc2938239062a2804092820111a903a63d48679017902360e2821319a2159c0f0406b884a00c2020c6590cbe055a01cc0391caa0d4201cc16700721c8402083570bce048c48c808d01d20bfa020c16702aa51c403a86f506a100e60b38155001600e4b0583570dea01ac15c40398072240c4c24039aa86002c390804100720d4c4e182068083010401c83568083550c17f823b0246023402085570116145a0b3d53324160c140aa9543001606949be9143227a0b742f38123011a010403c89192a0a155c0458cd100d659b428a801c82cb062404d415f8eca32c20aac2210b2d052e0a8801c828f18c431489dd0216282209fc76d06be002206dc3710011036623c883f115e210c35093f71a6a4a7c06d849304220bac3d3408f8bf2103c3128da908c60384be68451089e14c429a820f01b20fb404741398d7a44da09bc6a526ee1afc9828133119e4d243bc818127b504d646288d126e104ce4218847226623149b84131a15a42d40c28008823f298c510896f149d03ce93b825c81731afc23d883f117e1cac2e185c526b102de1008432804b0b7c012407780f201dc0798c42803702dc08f800b0e7a1834bdf948526a61c6c364832f16124a1c0d08abd22962bd40f0919d004e0c7405c801b03225d7c042411f816e002c39e860d290a5acc0008389010b0b7c0428010816f5accbdf948526a61c6c08e80b7000227ea05bc11f00165efca4293530e3602dc0e882a90262059c4814131a83e279205bc131023e1c6c9a99485023a5efc09980630a4202da099c00b0e7a183450541318e364d4ca42811d00025aca08fc71b26a652144c2811d8d924a1c0d08b2c822b002c08e40ff81fe2e12088c68d0069003634a800c8207088c04082e681fb1b244bb40fb8d220f12036c71700d9036e38b825681af554cb428eac812b4dec1744093835206b4049809481a70b3416a805081670e541b34095812a064c55b8ef0812b0254aed81ad290a537c0cb80190ee643c2055c13301f902560d681971f0a06a4049d4df0001013e03a8216808b1b1c72840358d22085a019c48d08562d0a009cb290a2100260048013026a40aa009c009032e3b0c06d90ea801300d48638033001243bc02784c925e6011476180fb1ef6004c79480f928ae00440c68199053e3f441cb90da806b004c004804f2ed600cc87784c921d60fd407d8f7b1e5203e401a832101ae21b2027c0fb1ef6004c79480f90262045407d8f7b00263ca46aa879e808b00cc004819725e500ce019800921de03ec7bd80131e5203e402295a9008a002487780fb1ef6004c79480f919fd011600490ef07ea43aa014c0db0915002607d8f7b00263ca401483fd080a438c8798ca921ea43ac07d8f7b00263ca409880350f5a1ec43d0804500120ddc10790c72146515c088804780721f2a022c0e501b640ac0cb8ec2805343ac07d8f7b00263ca407c8131006a0114014815519fa13c424d86d7023e1ecc3d887f7008e431c0499083009e0044073820d24720fa40f590e2808f03ec7bd80131e5204c401a8045009a1c1400890f501ce0fdc4ad4029808e3f44009802900723012014d0eb205603940144047a056004c794817321d6039407d819b1ef500a607d8f7b0026011c7944013a1d600a400980fb1ef602547e880b301a603cc07580ef00223b0c72d810321de) (q (ReplayFast.packedGroup 6 0x1ce0248a03001a1d8c3b08a0d140a126c26880510a5627f2006c049140600341b98a05093601cc92b8a090d82022450684d11f1227f4321946481130dcc9698a0b00b64a1a039c00d06e6156c508871b0152277408581470d7e0124501847b140a126c09288d111aa214403986e3011100360068058810f000c11c40618ece000c38d8b090b5a0472006c00d00c2022c04389f106d6230c1a94087940a0034030808b010e284421988550d7e02c43b38a0d01b227fa058ca110d7e281498489fb00061c6c4ff88972f9a45ac20489fd077e18e412e97c5260e5f3c22e8c9d2d4e0324032408ba3f610cc50880878ec64ac2030c00d00c2000c4eb822b045227c44ee836b2279018600189d7141617f438b800d00c2200445c84331422021c1ad836b13e25c4c29589fd081e18943c340878d9e002c1138a2313fe5cb45064061a3f628144ff92cf040227f435f852b142100364ff8a05001a1afc05b80598092280a006c38d1421000eb49805900060034024871b0ea20b5a001c0590c36000c54f8ecd06de018404382990c3601640018a9f1d9a0dbc030808727a2272c1804087866e515c03393d080c30dbc02c932f00060164284949306de2a7c30d89cb04fe09e40ef8061011652ec01683b88007034402c836f265e034c02c850906de521405880870d521b5c006824500921c6c29681ab035a035436482d727a60cbc941817f0006334408c966f0a1e18fca0782750416367c24782f71b550356a4280490e3606fa068c00d14020344626810d290a012428780590a120dbc0438a050e360b5c105933908ea29ac51d8a4d14be1afc41f86a710864d22069c0d1189a2adca6f805881a30cbc02c40b1a7b2016438d836f0335021e06a805980b20186024978080b30164000806100b200340248985010e06c49ec91dd176a02c40688b7d16da2e545c786bb08ee059c5c987632e8e2e646198aca81a3056cba18b6b264a0c92058cbb500922c645888b1f16262c540c2815502562c8a053c7510329021e043800d09ce016430d80490e360064005948527b204f40fc87530eae0ac45bf843704ea014a043c985001a2ed2030d48506de4f6465b8fc50cc6018202cd48506de4f6402c814f0092280c0068a0d27b201643b183150c9602241b78a050852021c0c28a10810f28cc47288e9147e28dc23d8c3902c2270434f883f025101660068a0d011204f402c806113fe0034500847b0d760dbc5028a0702ce282a030c13d290a0dbc005861b0e3632dc0ef95c31f8a088c89c8231281e1b2c10b830480b3003450086bb06de2814024871b16da293423b81670d9e063c52540518d7617249ce92b51f1228ec4328a650c7a0372006c61b0e3601640068157046e08cc0f4400d801a4f641b794850e3624bc0e886d505aa01440588f3f0cba573202cc6d5290a012402c871b06de034a006c36f0e361b1c00680d3290a012402cc41b0a1d003636393d90ece1d841b7948500161c6c16b832f125e079c053932f07125c8400682892ffe0b542b681fa8093147402c804914010166068820300b20124290871b05022d64231808700c22d1430c850b290a33e453f8b130bfa03dc10781b902162b2207bc8d311aa22343bd96c90a6215fcb8b4061810e034402c852100920a045ac84630bf603dc53f836f0016016403082030e8e1c6c19786c9014e0bf438683731a9103de290804905022d6410180d100b2018438d8245248620a44179133114e083c43180c5821603fa043c52100920a045ac82030e8e03440308771027a07dc53f8bb510562d1202cc04900c20a045c240498406031402c930511a2214407b8061009218bc35f80d10e362c7419786c916ea1324043921722d605245d8811b089a042c18e829715a503de1b18058818b012403080998a422d8a024c0590d520124bb9809904060344290836b161e26cc58840498936080c290818301a2118c04c82030d7e48c446a877b11a6223441b882d0c461c542908063018a102c8ae924319da2404217886329f210b40da81b300920f0408285c714e22dc2062c061161a07d41b592ad018a5a6c16f8de900be123a04cc20301a21afc91888d3111a20b4468805900c2148438d809901ee17f4031819101c2490c388810b07120b5c07d8b4c8323080c29080990936060a07bc0990936080c29080f7030708345a040f780c202642908b3700c6080c06886bf246223543bd88d3111a20b467b94790a6a2d0c49b893b09a6133c0da85fb10c653e4aa59161020a060c1a3409981ee02642858521290a29ea07bc09900b2080c06886bf2462234442888d30fca148419786c916ae485c08d94df063a0dcc1c481e3112a2b1204cc50b013203441019485136629f204cc0d100b2080c35f923111a62234468871b0bfa038416089b3158e042c1c482d701f62dca02cc1910132018410187470ee2016400d800100be140407b87ca80b3026403082030e8e148402c89fa8323080c068819108be18bc35f849b176a05220c8c52100c2026410187470ee2034424d84e717922cdc88d409980c2080c3a387712eb5018606882030a42064400f89ad0a1602640308b4116862d145a693050992072c46840618a42080c0688191003e142c04c890906de0d6c4d68767047a08bc5ab8b5913fa29ec4ac822b11a627140308b5e845f) (ReplayFast.packedGroup 6 0x2a2038c08700060b04539809500e22a3a05ec00d00060184aed8c7d011a005474b8fe91816030c8018463017a2e9c160828d0a5629cc19a8a8e81873a5c63e8015001a0a1405e8055962e09f402a40bd9fd23e7c005800d0092312c0d9846301861e5c3f98013080a003438d800105061b5c38293c1160d0236030800d0006576c00a8049121a2a044a38943171a2c543be828505860b1403f80a90e6e3e7c74b808d1fd102a67ca8fc91d1e02360d9846308d2511a03fc0030092576c005871b003601943b08b990c460cbc1c4810b2db6174436482d702da2e445be84750a5a077432383bf0241019600d800b002a00343b8838f0986069a014c01b001a06a4690904700521bfc3808469040e1e5c83b904c80c302a40468015001a000c0248061118201fc544406180c2003468f82ef000602f40ad807f018a2a3c0328000818b000c006815b066a2f7c1b991cd14fd02f6030800d1a3e0be41778e2b13c6005400180490e3606f4540894712862e3414280c5058a01fc05e8b99036605d4719958b02165b6c5c88b7d021e0f0c2b540a3802a000c024890d014637a2054c08d001a13ec0018a73011a005458e82c11566003468f80c501520002062c2ef00ca02ea05ec00d1a3e0be492440bb8002003205bc71b055d023600a800d00060124043808d151229cc540815b012a1dc4547807117be29bc0768a7e812b000c0248a81002a2a243b0852b151629eca978a7c811b021c00a8049011a1d842958095163e2c7458a8b0f0b9214a458940958ec2003404a815b0a521d840068ce100161c6c000875302fe45bc5da824e812b00540068049172a2e4c294805b16fa13440008b7e811b0034670800b002a000c024871b0ee202344868b991726188c364832f0712042cb6d960303425fd45c88b7d03c615fc92391eb0ad10236006809506ba023204ac0150ee200346708b23163a0b0404a8ab281532c8c04ac015163a002c38d86c9065e0e2408596db2c060684bfa820f1636078c2bf88b4811b00540068049011a2ef419a8c1108e608445d8408d802a1dc40068ce10e360254046833702220ada04ac00d02b6005467080030e360d24467809517be03141074095801a0054001804927922e2c192886b24aa21dc1b98ab7189d023600a8003011a5b6c9e4408d801a0cd41b991cc810f005400680030616015480180ed0ee101fe0068d1f09f60be459340658016385c658406189f6003202cc0030e3602ec8bd86190485007e354801500061c6c2dc969101e2040c30c930f019e1c3c75c8086802b5ea400a86d7001a000c38d8001003206c400f805900c2056c038819314fa2b1c1ae810b18222dca030c6d7130a01245b6954f0c5218c41094059801a1b5c000818d03320d4c0248b15001a1b5c000818d03320d4c0c98b10803f003400a86d7003200040c6819906a62c8c00686d72e8a06340d88049003e056c5cc401f801a1b5c00080030092007c5b6877d27ee3f2a00fc6d7130a2b845bd401580b2005400f87631781007e00680150c1a002c000873e802b1c6c0068003002a007c31b809510c21d9c361811512120aac024800b0c1a4b4c15a8d1e803f24243b3801500ca26b402c804900c2007c20c84c717322edc5b481fd17150196363803d0229018600a87670016000c96f92a700c100564848767002a4a1a00fc767003e012466f405980b21d9c484800b00061c6c364928725be0cbc030838903424a0c181801505ba023202cc00d00b201941ae8b1f255a2b54318835b00922e54054800d00b201941ae837f163d019603f806481530d4c0ac8483061101fe03f8b1f01170dac0c6819906a501fe0248b95001a1c6c0ad8c1100e22ecc0858ad480cb0064006405980b201242878003003e2a2a02cc00300b2550c3b38a8a80b3022c02c97a9000601fc541890906b61d9c4d680030936183400680a90d8202dc5508a7709920d240fe884f153645ac31c80f3082a4c1cbe783bf2ea23274b538cc900c902de23d800d000629f4539903b06920dcc42786e28153000c543408b800601fc10f8a7e80ff000c545405980060124540400d801a000c4eb400d93fe022c006807f0ec228043638059142202a41b581708153022c03f8767141617f43b08a110c4601640068a0113e208ac074852713f901fe045807f0c321aa439f800d05162802045c00d1402149c4fe8a0d00b24b3c8fd88d5238a2844502952f2f52282a03fc059009202a404586a90d9202dc1c087610a1e01fa05bc0b71421022e04580a8816f02a404580a913f6003436481d306e601bc50040a993e20034500822b140a02a44fd860908f21c6c50881d325da0dcc1ba91fb239a27740a388d5065e5fb409140a9940a003400180490e3602a43548761016e0744197931f008a12a430989de816f1d84bab876127aa000c058c2df03d902a60068a0113f602c405b80a90c12086c50540b7815214ec3048bb9163e188411580bd0ff102c636789fb081a11e427a8867016202a45dc8bb30c7a213491f40b1846a282c054c0490c1a1d8c98f408b8092143c0ff408983564f4c19786c913be0e240ec92830df2480a039c46308a2113c0c495e2801b28140398a11001a0224506876714160d0c46a86bf0092280c10089fe811301cc50886bf0092280c50284d113fe061406c836b13e1)))) (q (q (ReplayFast.packedGroup 6 0x76c19786c90c22002c55b831d005a085c01885ef0e3e01e416d89b904fe1444033801c805b000c0a8802d0e1a145c28882771ce500c6364832f156e0c7400382f903aa076c308800b042e020401185e30bde5fd401885551096336a016c14d0295001e001832f0d92002c1818035250e1c340af82bb0b5216cc003964925f600b42f7871f2f5a046428880750165001e0018035250e0cbc364800b0e1a19642da85a902be0aec24c83030c222adc18e919b2f5a001c16b81f302fe055c03a8bfd2cdd001e0018ab70e3e144459f8daf1ad6350c6dd85bb1a16370c678803701ce001a01ac32f06061b240a88169109600d408c8ab7007d00d6197830302a21b240d085e30c221554274403187fa5362014c00306bd00960018bbe803f000c5cb401b9292231c44688370bf2118ca9885c70cfe1aca00bc00301b500560018b1306c22e22007ca01142228144fe8a0912ca27ea006c0030ede0092001c049001e000c006850f10b100360d2800f000601240a14003801e0dac00580490c324c3c01481c9006a000c8a1875503ad000e01a8003002a003c1b5800d00525cc416f861919f2006c024823f048226dc00b801f115604040258030803f003c11f836b000600d44db80170052002c9878761130a007c5da8003002a003c1b5800d00525cc416f803509c258bc00f800b261e1d8427389850036403c6ce909c802f00d40ac800b001e0dac98780290ec25cc400f86190092005c00a800301fe24340b78c64806b003c0148619282a33e2014c003002a003c014823b06d6002c98782210ee100a6007836b06a1007e007836b00164c3c00f800f06fe01ba00fc0150d99006e045800f801e0664014800f003614a4a6f8015003d00a6096801b801e0ccc006800f05a62a7c0d8800b00921c6c9388035031a0004296801b0ea61d5c0dd8043176a309c299802910e247c4027846316b22d6c1928b0e809f3f9479b81791cd5010e0778058806b003c00a852b003f1dc400dc00d00160004987805e801f006c509800e80370034000801b0a52006c0078049014d006e024800b002a1dc4009923a801f003c00f80350036013c0218015000616e4005871b03c1006e006804f0006005416f86450e36058c00d404f8016005400687710e7e4c3c05684fa806b003c00f803500870054006800303ca3884beb40358006005400785b90e360444168401f801a000401a8015001e003400f858d28be2bd200fc035001e003439b801f1a3d00d6007800d00020b4400180150b72002c38d8034801f0054006800f0022010c10a804f0e6e59ec05b943d002a0154006404f801e005402182150022003438d8af3055e003c001800d091e00440218015042a2bcc02787332bb6002c55b8089035d013e00a80030ffa18646614043801e00440068043091e2bcc005871b0ea61d5c0278058808700343b08000805300540068003163a0d74544400f80c200a400680032bb60054024871b163a23045448b9306ba003c00d8fcd1d2a010c1468ad300021d845de8c1102162ec2021c01b002a00340248b93066a3f5c3ad8bbc801f00545cf800d00922e4c58e800315120d74115895d12c22304aed8c7d001e2b4c10280a3057e10e45ba80650e6e3f247478f9500863f1a032cc7d1f3e3a5c7f48fdf008706cc14683ef19d649b2007cc7d001a000c00a8a8906ba25744b08b9f050a010c7cf8fe9189600240d98001001e1b5c01e8ff52c7a31bc7e14043850a00544ae8961173e003439b8fc91f2a2aa40d9800f1f9e1bfc20287712e9e14a46b14029801a018400a8043010600a4032815b162e033c03f87370ee20e2400195db015101fe00680430006018404195db00160e2403f800109861cfa03fc32f00fd01960018061001a00a402180830092576c58a877d00ca002405d832f071201feb6d80a480cb000c0248a810bfa0b0c006877d171a250c4a3828500ca15fc03f85190a5614a45ca8b5b16fa1344479407f8e6e00543b88389036d019639b8c7d001a3d940d980650ca2118c234947d1d81019639b800d0e36308475e90e913a21e5c3c1839307ca290c15795668053010c041806100fe0034021801b010e000c03095db010601943b0815b164629cc16282c312522494142808d04da34840148b0f0dfe0d6c293801c811b1b5c00d800d02ee05cc0d9808d0f2e274474080b719e5023600687f30f060ca423490c91fda0bbc8734083802a00340018049121a056c038c20914e5010e006800300c20234021801b010e3e6c04a807114de2acc1ae8fcd0106000204acf9b0006576c00d806501073b847f386ff067d010e0468061001a000caed80bd010e1cdc062804301060254294835d00b62aa47e44083850a1cdc00a800d0ee2020c19a8373015306740d7408398fa00340018a8f12da25c406140438e6e010c0628285010e31f40058015001a000c38d892514e624a416180a90496033c3b88b2317be020c58986510d8e13947d0817f256d010e06280870afe010c0418b23019f14642958529163e2c3c2e48b128107000c53985fd0c462f7c0418b13111a5edc2938b0e80870a1400a800300860254547877117be1c04b6d8a7e808731f400a800d05860d747e48e8f08c62aa402186ff01521dc42958930818b021c63e800d000601c45378ab3122e246c061c2c306ba) (q (ReplayFast.packedGroup 6 0xa027c60f000501062d98002807b192c16f40358c961702018c66b000500b63348002803f1c841bf834505ad00760108152800b007401a838526fa0e14002801f0a562cdc016940d0e8e0ce4ab8803121f23b3c73680a906f100b61c28040803b007429585232816013a00ec52b0a46007402740058126502c002801d834600f2002c0932816000c1c2806f1c2e02f403286cf000a0074031832f29c10076049838506d201ba002c0930e4202f403286f3070a01bc00e808f0d9e071c0028109005a44c422040938a4614ac027c04f003e2b2c00185f9003e2b144f68ac6809f007c027408f8d9e0e1413481c300c601beb2181b700c900d6b7782de803f00d405185230006007c142806f0bf2400c01a81b105822a042958a7b08c601560289220806b0e0401a8055003d01ee46c88dd011e27f202ac00305820a1429585230a52067c1a9835b26fa000c0378a8114fe1ee453d4035806a010600185290346148c29580410096280450189fd016e1ee2020c5230092024a01ac003003e00d4ba7852900b60b4c016875d19e5007e00f80350006189c032852900b65c34029857f06b60a9a00fc3870a4614ac001830b0d9e09649be84750082007c02a92b50bfa07c201ac035070202ea01ac529050a5bbc2958003015a00d403d801120062e9c372810680ff0ccc000401dafbe007201ec38503d500d6367807e80072dd401e8b93000600d43528099177a54f45c2409988f2000c06080350d4a2ef409c93331762233c0e081b915a5000e00185291709000e01a8b9f0d4a030401e8b930a562d8c96791fb11921fb45448865108e0e3426491b703fa0e8c5d880030ce24dfc5d4403d85022e1401e8523177900f65cf80350132132423b86bf007a1a9409a8851094203e49bb937322b2039409b8364818300d45cf80c1177a030c5c985210a3a2d8c5c281371415030e01a80c1177a2c74352953d09d62e12060c035163a14ac2918b63172627b430396ef151102f63679206817714a405240b786b60d4a05ace552f3d02ce19797448163192c032406d8d9201aa031c25900b1014e1bf81b680a347c43bc97e92569003e0078a00807b1a940998492801f00f44f8804b1422003c4ee8051181e275a028c00f13ba27c4025803d14221afca0d88cf0ef2234443f937f140e32dc2bf8a0500a2167c08b8a0b195e2832028c1df009627c433b869d013e28341ad93d2801f012c01e8a11001e280c62b89fe801f00f424d8a0500a6018c13b823100a20b3c506800f0d8a0252031c02900b202c2029c521141600f4508804b13e227f40319305119e1de402989d72f2627fa029d30511a6222cb628a09194a2c040594051809609dc11889fb059e08944fe403d93e200f402886c31166277411680b50a56012c50589fd0bf2189c1c692570a462824501853b00d901461c680b50a56126c5028053177228b4268852300a22932029c04b140a14ac0298a2f0dca28f2029c04b0bf2281401e92570a561a7435d84d100a61c9c462887f0dba161c51586e5147102d601e975681675adc503403d8096281401e8765141a1aec268852b13fa148c501814103fa34542bf8255141100f629589fd140a012c50586e513fd004e363800b250e0cbc140803d05fa004c6e640b181221b2404ac09500b200a49978975265e0cbc95480a7079e068414080b2812b012c0588765016a0d6c03c809527a632bc5038281039a17fc3518a030e4a47dcae588bf13fa15fc89993e304a502d630880b10eca32bc05a809505020124197800b05da16a42d9857f050202c4197876513e202dc03e89a5082e286451b88db149502de19782f9156e1f8c18e837303c602dc2ff92d50e5e22fc1d1913322d20f4c5278a3f13da047c6ba8a30816f298c5f88a5c816b02c45028765016a1bcc37f8095265e0a040248981016606ea05ac0b10eca0254b868281032e02ce0248d8e8163005c022d2770016001c943832f008a0bf2029c029140a02c44fe8a030e3a0d6c367828100a628040ef86e5122628da058c69d0bf2252445f9225043227f4034d225081e4ad427c867f068201a2056c065016102a63cd89ce814f1aac2d697f4814705ec9be409580c2001c035409180d6002203dc06f00f5000e001979a811b000c09f408b8006044a02bc00300ad022600180c0810f000c15d40838006270a040c003188101fe001868680fb000c8314079800607ba037c00325f901ae001876c80cb000c3b9406180061dba02fc00317590166001837080ab000c546404f80062b5a025c003141d012600185108087000c62c404180062d9a01fc003171100de0018bc2806b000c5dd403380062de2018c0030a2d00b600186fa803b000c05a826b01225462003c64b048a00741978301000e09c4132802d025e00c403e86c9024e4b6c1c4831d19a218d44258453056500c6001832f0dae1c7c2888d7f1ad6325406f82f6805b001c197801d06020994138825f03aa32bc3648611001600b4386808100060cbc364800b0e1a16cc94380310e3e144420b8cd5192a370c6dd90950066368a018c0030b660cbc00582d7008200d42888417006100d61cf848700d500c61cf86c909124bbc0b680c9033203d2016c007065e0074180826503aa076c364861109d2031c2aa863b03f64a0a00ec003000e0be4163876503aa) (ReplayFast.packedGroup 5 0x46ac54f8ecd00ce008c5858025006200340c5933904fe004405485ef05c500c606b809b27a2005a016c1d5038a003418b401b85fe2a7c766802301d646ac033801b2de60764364801d00ed006e17f801b071a0e241bf802100d6007418e8cd1017600b2010c0311e7e005a00dc31b0136007405e401380fa347a008cc0b02fa42d2007c04b0022003c8ee89d70042181c066801b006e004400780210e8e01ac065953d14065dd44ee86312a6e05ac009835b016e066401c403780222802010c0111402006c008800f0042280c05c835b00a50086008801f001d0046008851d14050046275801b0026004450686b7006d006e00d8a110a52003a00dc0131422148c501802113f64e3c4ff40138096004c500801b12d227fa00dc013007e003a009c03d002600f400d91dd010a0144311801b009617e4b42835b075e2832028c01b007f0014508401b8036284402586df1419006e4f8804b0502149400d403d80160184002800f0162073c03080b10dae00140078a05009617e450189ff29aa231c45f88c9106e2234912877b0a4a01ea012c0610011006e29480250d3a006c01e898513465fca01ecb5b00370094294801b0d3a17e44c282630fde231446488470ef600f423c8493157614c4299846b027605741b2403d8fde23243bd88bf244a2314428897d17de050435d847b2ade12842cd859900d9006e012869d0bf214a4207862500360a144c2866f007e118c055952f00a2261c3f780552a621364419889f117e038c341922522d201a403993a88037261434e866f003654bc5724025804a14ac01e8c010a522e1c16986e516d900f6294803c807f17e402884632f7100f6012852b16ca00142fc80890f8a2e1a01dc52300d500b6032802c806f4dac4ff40338162005c01f8037004a134456d805f196e15fc04b80328023003c3638094801b0e34064800d07120dfc5598011019e2c4459186a501620cbc00580290bf20dcc9b287e90d7e231c446803b0afe022c5894011807a01c400840cf858229ca006c389071a0032064c38d0672018400b40ab8bf2038444f877900a2232c5b6406d8a6202ac299401d8d9e01b2001c01d000500163258004801b192c00640b5816a000a063d7f10005029e0538002808b011400140ad8c9602b204ac0950005001e0038002818b192c0de40398072000a045c64b011501de03b8002810b192c04240578c96015a010c0210005017602e80028033006400140c38af6000a060ce55000502f67bc8002817739cc00140a98c96304a051ccaf0005026632596468127192ca3f408fa552000a030c64b00c101be2d4800280cb18d400140638c22))) (q (ReplayFast.packedGroup 4 0xa40248afc802f02d400b401b801200341828301043a0cb4997801b0162261400b81df00222a7c0268067013204c2008c04712050026006830506024cbc0598011003602c400b80090c2a077c13380931bde06048564011801a0c040598305043a4cbc00c806b01221f2c30a80390052263c03181df01850036008800d0d920cbc0108061071a288a010c6c9250e005693b81a0801b004400d800d016226140048089004a005401184d1032a148c02d90510042020c81c4025802202c4006828100420124878402380f2022400a893d00650086008801b0162003459f80491975006e905922700a65a140b584eb000a056403580c5015a2f7c02b4011801a0064008805300d600e2008c00d003600442f6871f00ba012404e8b3f0889006606380188023003400c800b0d920cbc0d097f5014e03f4197800713b25b6c05d9720801b0034008801b809e0172008c00d0bbe0d4454f814d1d9a008c07591ab22fa176c00d801100c202c41c68326802346ac54f8ecd00ce2c2c1718025011a276499c80350022062c0b2400d829a008455b800c804305348d58a9f1d9a019c00d802d01820d44010402d865e0534005801d00d61c7410b401b829a2a7c766806723560cbc79a80b1002e57ec905400d80360034030838d1d55003617f801b005a) (q (ReplayFast.packedGroup 3 0x1c8400580010d920cbc00f80af25b605b48988217011e2cb2003c0190006002c02c806300121b2419780a3000e0114140812d05da4734b6d97210afe021c037804106e6078c05d8049005e009c01580811c460ee408c810d014201d42938f6d017e102444c847500060d6c0088bf1001a2c6c33e8335013e2be2008c00306b62e6427a886b0f7a05140c3400d97e21d3458d88cf066a1de402192d518a900260008003801a4cbc004801b0006006403580111309000e00d800d06024cbc54f804d002e0d44001806b0181005e0068301065a0c1410e8a9f00ce013400d932f002e00ec0c6805d00423d0c0248efc8043) (ReplayFast.packedGroup 2 0xf000213ac1bf8005014a0022000c005000601fc00086c9065e4a1c509801500250016003800300160184058801d0e3a0014291838d065e537c02c807f0eae067c0068af500fa020412f82730b1a0a6c2bc400d800e01841c694f70161001e001807f000e13ac1bf800306d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39752 : (runProg 6 (evenMask 217) (s39752,get4 s39752 0) p39752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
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
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h104 h106 h111 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s39752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7414,(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),Z5729,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z6753,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3780,Z7592,(R u68 Z174 68)⟩,⟨Z1127,(R (R Z5119 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),(R Z6897 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4042 u78 78),(R Z7803 u104 104),(R u65 Z418 65)⟩,⟨(R u90 (R Z1337 u89 89) 90),Z5299,(R u90 (R Z1337 u89 89) 90),(R u90 (R Z1337 u89 89) 90)⟩,⟨(R u111 Z2325 111),Z6262,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3096,(R Z7076 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z664,Z4520,Z664,Z664⟩,⟨(R u91 Z1592 91),(R (R Z5619 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2667,Z6526,Z2667,Z2667⟩,⟨Z3352,(R Z7272 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3642,Z7446,(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z4848 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R Z5766 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),Z6784,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z228,Z3828,Z7650,Z228⟩,⟨Z1161,(R Z5156 u106 106),Z1161,Z1161⟩,⟨(R Z2212 u47 47),Z6038,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2949 57),Z6941,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4231,(R (R Z7842 u64 64) u104 104),(R (R Z518 u15 15) u27 27)⟩,⟨Z1394,(R (R Z5519 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6322,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7131 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4598,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1706,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1706,Z1706⟩,⟨Z2691,(R Z6614 u46 46),Z2691,Z2691⟩,⟨Z3413,(R Z7314 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3696,(R Z7470 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4869 u78 78) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1972 u104 104),(R Z5798 u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2845 117),Z6824,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3874,(R Z7687 u64 64),(R Z303 u15 15)⟩,⟨Z1186,Z5233,Z1186,Z1186⟩,⟨(R u111 Z2234 111),Z6114,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3013 57),Z6999,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4434 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1455,(R (R Z5587 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6386 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3207,(R Z7166 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z811,Z4674,Z811,Z811⟩,⟨Z1770,(R (R Z5651 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2718,(R Z6674 u46 46),Z2718,Z2718⟩,⟨Z3470,(R Z7349 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,(R Z7511 u64 64),(R u4 Z158 4)⟩,⟨Z1108,(R Z4891 u78 78),Z1108,Z1108⟩,⟨Z2033,(R Z5843 u112 112),Z2033,Z2033⟩,⟨Z2900,(R Z6852 u46 46),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z347 4),(R Z4003 u78 78),(R Z7750 u46 46),(R u4 Z347 4)⟩,⟨Z1231,Z5265,Z1231,Z1231⟩,⟨Z2268,Z6186,Z2268,Z2268⟩,⟨(R Z3075 u64 64),Z7048,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4455 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1510,(R (R Z5603 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2611,Z6456,Z2611,Z2611⟩,⟨Z3291,(R Z7211 u46 46),Z3291,Z3291⟩⟩,⟨⟨Z913,(R Z4773 u78 78),Z913,Z913⟩,⟨Z1816,(R Z5691 u112 112),Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R Z6725 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3530,Z7378,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,Z7424,(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z5740,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z6767,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3787,(R (R Z7622 u64 64) u104 104),(R u1 Z186 1)⟩,⟨Z1134,(R (R Z5123 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z2131 u106 106),Z5990,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2931 121),(R Z6916 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4150 u106 106),Z7810,(R u65 Z431 65)⟩,⟨(R u91 Z1373 91),Z5308,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2346,(R Z6278 u46 46),Z2346,Z2346⟩,⟨Z3100,(R Z7081 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z732 79),(R Z4555 u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5623 u32 32) u96 96),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2672,(R Z6546 u104 104),Z2672,Z2672⟩,⟨Z3359,(R (R Z7279 u46 46) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,Z7451,(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z4853 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R (R Z5772 u106 106) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2817 53),Z6791,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z250,Z3835,(R Z7661 u104 104),Z250⟩,⟨Z1165,Z5168,Z1165,Z1165⟩,⟨Z2219,Z6062,Z2219,Z2219⟩,⟨(R u121 Z2973 121),Z6966,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4371 u32 32) u96 96),(R (R Z7851 u46 46) u64 64),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5528,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6336 u46 46),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7136 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4630,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1729,(R (R Z5639 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2697,(R Z6630 u104 104),Z2697,Z2697⟩,⟨Z3420,(R Z7326 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3712,(R Z7477 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1079,(R Z4875 u78 78),Z1079,Z1079⟩,⟨(R Z1976 u104 104),Z5811,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2857,Z6830,Z2857,Z2857⟩⟩,⟨⟨(R u79 Z316 79),Z3878,(R (R Z7719 u46 46) u104 104),(R u79 Z316 79)⟩,⟨Z1205,(R (R Z5238 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2243,Z6130,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7008 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1472,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1472,Z1472⟩,⟨Z2580,Z6402,Z2580,Z2580⟩,⟨(R (R Z3232 u47 47) u64 64),Z7179,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4686,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5663 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2726 53),(R Z6694 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3475,(R Z7356 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R Z7530 u64 64),(R u68 Z162 68)⟩,⟨Z1115,(R Z4898 u78 78),Z1115,Z1115⟩,⟨Z2047,(R Z5849 u112 112),Z2047,Z2047⟩,⟨(R Z2908 u104 104),(R Z6865 u46 46),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4011 u78 78) u106 106),(R Z7757 u104 104),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R Z5272 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6206,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3084,Z7057,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4462 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u90 Z1531 90),(R (R Z5607 u32 32) u96 96),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2635,(R Z6478 u46 46),Z2635,Z2635⟩,⟨(R Z3311 u112 112),Z7228,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z940,(R Z4778 u78 78),Z940,Z940⟩,⟨(R u4 Z1825 4),Z5699,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z6733,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3546,(R (R Z7387 u64 64) u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R Z7430 u46 46),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z5750,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2783 117),(R Z6773 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3801,(R Z7639 u46 46),(R u65 Z207 65)⟩,⟨Z1146,Z5129,Z1146,Z1146⟩,⟨(R Z2158 u46 46),Z6010,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2937 121),(R Z6926 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4175,(R Z7823 u46 46),(R Z461 u26 26)⟩,⟨(R u91 Z1377 91),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6292 u64 64),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3104,(R Z7112 u104 104),Z3104,Z3104⟩⟩,⟨⟨(R u79 Z737 79),(R Z4570 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u1 Z1663 1),(R (R Z5627 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,Z6562,Z2678,Z2678⟩,⟨Z3380,Z7295,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R Z7457 u46 46),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R Z4858 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1948 u46 46),(R Z5776 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2821 53),(R Z6802 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z264,Z3859,(R Z7672 u64 64),Z264⟩,⟨Z1176,Z5190,Z1176,Z1176⟩,⟨Z2223,Z6082,Z2223,Z2223⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z6976 u104 104),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4425 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1429 91),Z5540,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6350,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3197,(R Z7148 u46 46),Z3197,Z3197⟩⟩,⟨⟨Z758,(R Z4652 u112 112),Z758,Z758⟩,⟨Z1744,(R (R Z5643 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2706,Z6646,Z2706,Z2706⟩,⟨Z3427,(R Z7337 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,(R Z7482 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R Z4883 u78 78) u112 112),Z1093,Z1093⟩,⟨(R Z2001 u47 47),(R Z5817 u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2878,(R Z6838 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z330,Z3883,(R Z7728 u46 46),Z330⟩,⟨Z1209,(R (R Z5242 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2248,Z6150,Z2248,Z2248⟩,⟨(R u121 Z3039 121),(R (R Z7026 u64 64) u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4445 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1495 u89 89),(R (R Z5595 u32 32) u96 96),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2585,Z6422,Z2585,Z2585⟩,⟨(R Z3237 u47 47),(R Z7184 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z887,Z4714,Z887,Z887⟩,⟨Z1799,(R Z5669 u106 106),Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z6713,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3493,(R Z7361 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3759,(R Z7562 u46 46),(R u68 Z166 68)⟩,⟨Z1119,Z5067,Z1119,Z1119⟩,⟨Z2055,Z5865,Z2055,Z2055⟩,⟨(R u57 Z2914 57),(R Z6874 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4028 u78 78),(R Z7764 u46 46),(R u68 Z372 68)⟩,⟨(R u90 Z1327 90),Z5281,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6220 u46 46),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3088,(R Z7064 u46 46),Z3088,Z3088⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4467 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5611 u32 32) u96 96) u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2648,(R Z6492 u64 64),Z2648,Z2648⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7244 u46 46),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u91 Z952 91),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1833 4),(R (R Z5710 u106 106) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z6737,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3582,(R Z7393 u46 46),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7440 u46 46),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z4843 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),(R Z5756 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),Z6780,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3809,Z7645,(R u65 Z214 65)⟩,⟨Z1156,Z5145,Z1156,Z1156⟩,⟨(R Z2162 u46 46),(R Z6026 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R Z2945 u89 89) 121),Z6934,(R u121 (R Z2945 u89 89) 121),(R u121 (R Z2945 u89 89) 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4202 u32 32) u96 96),(R Z7835 u104 104),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5515 u32 32) u96 96),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u111 Z2438 111),Z6306,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7118,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4579 u106 106),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u65 Z1694 65),(R (R Z5631 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2683,(R Z6578 u104 104),Z2683,Z2683⟩,⟨Z3386,Z7302,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3689,(R Z7464 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R Z5783 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2835 117),(R Z6814 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3863,(R Z7678 u46 46),(R Z279 u78 78)⟩,⟨Z1180,Z5226,Z1180,Z1180⟩,⟨(R u111 Z2228 111),(R Z6100 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3001 57),(R Z6988 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,Z5556,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6370,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3203,(R (R Z7159 u46 46) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R Z780 u15 15),(R Z4659 u112 112),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1762 u106 106),(R (R Z5647 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2714,(R (R Z6658 u46 46) u104 104),Z2714,Z2714⟩,⟨Z3445,Z7343,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,Z7499,(R u4 Z153 4)⟩,⟨Z1103,(R (R Z4887 u78 78) u112 112),Z1103,Z1103⟩,⟨(R u111 Z2021 111),Z5830,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2890,(R Z6844 u46 46),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7737 u46 46),(R u4 Z340 4)⟩,⟨Z1221,(R (R Z5246 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2261,(R Z6166 u64 64),Z2261,Z2261⟩,⟨Z3062,(R Z7036 u64 64),Z3062,Z3062⟩⟩,⟨⟨Z599,(R (R Z4449 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1499 u89 89),(R (R Z5599 u32 32) u96 96),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2607,Z6442,Z2607,Z2607⟩,⟨Z3246,Z7195,Z3246,Z3246⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4761 u78 78) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1808,Z5676,Z1808,Z1808⟩,⟨(R u117 Z2738 117),Z6719,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3501,(R Z7369 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3763,(R Z7574 u46 46),(R u68 Z170 68)⟩,⟨Z1123,(R (R Z5115 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u57 Z2089 57),Z5954,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4036 u78 78),(R (R Z7783 u46 46) u104 104),(R u1 Z389 1)⟩,⟨(R u90 Z1331 90),Z5287,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6242,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3092,Z7070,Z3092,Z3092⟩⟩,⟨⟨Z657,Z4494,Z657,Z657⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R Z5615 u32 32) u96 96) u106 106),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2660,(R Z6510 u104 104),Z2660,Z2660⟩,⟨Z3331,(R Z7253 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z961 91),(R Z4825 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1838 4),Z5720,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z6743,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3587,Z7406,Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z7417 u104 104),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R Z5732 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z6755,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z175,Z3782,(R Z7596 u64 64),Z175⟩,⟨Z1128,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1128,Z1128⟩,⟨(R u121 Z2125 121),Z5978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),(R Z6900 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4046 u78 78),(R (R Z7804 u46 46) u104 104),(R u65 Z422 65)⟩,⟨(R u90 (R Z1338 u89 89) 90),Z5300,(R u90 (R Z1338 u89 89) 90),(R u90 (R Z1338 u89 89) 90)⟩,⟨(R u111 Z2332 111),Z6266,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3097,Z7077,Z3097,Z3097⟩⟩,⟨⟨Z666,Z4530,Z666,Z666⟩,⟨(R u79 Z1593 79),(R (R Z5620 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2668,(R Z6530 u64 64),Z2668,Z2668⟩,⟨Z3353,Z7273,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7447 u104 104),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R (R Z4849 u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),(R (R Z5768 u106 106) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),(R Z6787 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z236,Z3829,(R Z7651 u64 64),Z236⟩,⟨Z1162,Z5162,Z1162,Z1162⟩,⟨Z2213,Z6042,Z2213,Z2213⟩,⟨(R u57 Z2951 57),(R Z6942 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4243,(R Z7844 u46 46),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R Z5520 u32 32) u96 96),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6326 u104 104),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3158,Z7132,Z3158,Z3158⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4602,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1712,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1712,Z1712⟩,⟨Z2692,(R Z6616 u46 46),Z2692,Z2692⟩,⟨Z3415,Z7315,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3707,(R Z7473 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,(R Z4870 u78 78),Z1070,Z1070⟩,⟨(R Z1973 u104 104),(R Z5800 u112 112),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2846 117),(R Z6825 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3875,(R Z7691 u104 104),(R Z306 u15 15)⟩,⟨Z1195,(R (R Z5235 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨(R u121 Z3026 121),(R Z7000 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4437 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1458,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1458,Z1458⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6388 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3208,(R Z7168 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z814 1),Z4681,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z5652 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u53 Z2721 53),(R Z6676 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3471,(R Z7352 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3735,(R Z7518 u46 46),(R u68 Z159 68)⟩,⟨Z1110,(R Z4893 u78 78),Z1110,Z1110⟩,⟨Z2038,(R Z5844 u112 112),Z2038,Z2038⟩,⟨Z2903,(R Z6855 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z351 4),(R Z4008 u78 78),(R Z7753 u64 64),(R u4 Z351 4)⟩,⟨(R Z1232 u96 96),Z5266,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2276,Z6190,Z2276,Z2276⟩,⟨Z3076,(R Z7049 u46 46),Z3076,Z3076⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4456 u32 32) u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1520,(R (R Z5604 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2613,Z6462,Z2613,Z2613⟩,⟨Z3292,(R Z7214 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z917,(R Z4775 u78 78),Z917,Z917⟩,⟨Z1817,Z5693,Z1817,Z1817⟩,⟨(R u117 Z2743 117),Z6726,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3531,(R Z7379 u46 46),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3603,Z7425,(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),Z5744,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2780 117),Z6768,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3789,(R Z7623 u46 46),(R u1 Z193 1)⟩,⟨Z1135,(R (R Z5124 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2138,Z5998,Z2138,Z2138⟩,⟨(R u121 Z2932 121),Z6920,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4151 u106 106),(R Z7811 u64 64),(R Z436 u89 89)⟩,⟨(R u91 Z1374 91),Z5310,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2382,(R Z6280 u46 46),Z2382,Z2382⟩,⟨Z3101,Z7087,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4561 u106 106) u112 112),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u91 Z1597 91),(R (R Z5624 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2674,Z6550,Z2674,Z2674⟩,⟨Z3373,(R (R Z7282 u64 64) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R Z7452 u64 64),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z4854 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R (R Z5773 u106 106) u112 112),Z1937,Z1937⟩,⟨(R u53 Z2818 53),(R Z6792 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z251,Z3837,Z7662,Z251⟩,⟨Z1167,(R Z5176 u112 112),Z1167,Z1167⟩,⟨(R u111 Z2220 111),Z6070,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2974 121),(R Z6967 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4372 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z5535 u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6342,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7140,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4642,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1734,(R (R Z5640 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2698,Z6634,Z2698,Z2698⟩,⟨Z3422,Z7327,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3713,(R (R Z7478 u64 64) u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R Z4877 u78 78),Z1087,Z1087⟩,⟨Z1977,Z5812,Z1977,Z1977⟩,⟨Z2859,(R Z6833 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z321 79),Z3880,(R (R Z7722 u64 64) u104 104),(R u79 Z321 79)⟩,⟨(R Z1206 u32 32),(R (R Z5239 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2245,Z6138,Z2245,Z2245⟩,⟨(R u121 Z3036 121),(R Z7015 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,(R (R Z5592 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2581,Z6406,Z2581,Z2581⟩,⟨(R Z3233 u64 64),Z7181,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z859 u89 89),Z4693,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1789,(R (R Z5665 u106 106) u112 112),Z1789,Z1789⟩,⟨(R u53 Z2728 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3488,Z7357,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,(R Z7540 u104 104),(R u68 Z163 68)⟩,⟨Z1116,(R Z4900 u78 78),Z1116,Z1116⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨(R Z2909 u104 104),(R Z6869 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4016 u78 78),(R (R Z7758 u64 64) u104 104),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),(R Z5273 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6210 u104 104),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3085,Z7058,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4464 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2639,(R Z6480 u46 46),Z2639,Z2639⟩,⟨(R Z3312 u96 96),(R Z7237 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4779 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),Z5701,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z6734,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3547,(R Z7388 u46 46),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7433 u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R Z4838 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R Z5753 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2784 117),Z6774,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3803,(R Z7642 u64 64),(R u65 Z208 65)⟩,⟨Z1151,Z5135,Z1151,Z1151⟩,⟨(R Z2159 u46 46),(R Z6014 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2939 121),Z6927,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z462,Z4178,(R (R Z7829 u46 46) u64 64),Z462⟩,⟨(R u91 Z1385 91),(R (R Z5512 u32 32) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6294,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7113,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4571 u106 106),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u1 Z1668 1),(R (R Z5628 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2679,(R Z6566 u64 64),Z2679,Z2679⟩,⟨Z3382,Z7296,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3682,Z7459,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),(R Z5779 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2822 53),(R Z6805 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z270,Z3860,(R (R Z7674 u46 46) u104 104),Z270⟩,⟨Z1177,(R (R Z5222 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2224,(R Z6086 u46 46),Z2224,Z2224⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6977,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4426 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1430 91),(R (R Z5544 u106 106) u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6354,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3198,(R Z7151 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z771,(R Z4655 u112 112),Z771,Z771⟩,⟨Z1750,(R (R Z5644 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2709,(R Z6650 u64 64),Z2709,Z2709⟩,⟨Z3428,Z7338,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3721,(R Z7484 u46 46),(R u4 Z145 4)⟩,⟨Z1098,(R (R Z4884 u78 78) u112 112),Z1098,Z1098⟩,⟨(R u111 Z2014 111),(R Z5821 u112 112),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2880 u64 64),Z6839,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z334,Z3884,(R (R Z7729 u46 46) u64 64),Z334⟩,⟨Z1211,(R (R Z5243 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2249,(R Z6154 u46 46),Z2249,Z2249⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7027 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4446 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1496 u89 89),(R (R Z5596 u32 32) u96 96),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2599,(R Z6426 u104 104),Z2599,Z2599⟩,⟨(R u111 Z3243 111),Z7191,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R Z888 u26 26),Z4721,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1802,Z5672,Z1802,Z1802⟩,⟨(R u53 Z2735 53),Z6714,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3496,(R Z7364 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3760,(R (R Z7563 u46 46) u64 64),(R u68 Z167 68)⟩,⟨Z1120,(R (R Z5102 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2056,Z5866,Z2056,Z2056⟩,⟨(R u57 Z2916 57),Z6876,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4030 u78 78),(R (R Z7765 u46 46) u64 64),(R u68 Z377 68)⟩,⟨(R u90 Z1328 90),Z5282,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2295,Z6226,Z2295,Z2295⟩,⟨Z3089,Z7066,Z3089,Z3089⟩⟩,⟨⟨Z653,(R (R Z4468 u32 32) u96 96),Z653,Z653⟩,⟨Z1553,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1553,Z1553⟩,⟨Z2649,Z6494,Z2649,Z2649⟩,⟨(R (R Z3316 u96 96) u112 112),Z7246,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4815 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1834 4),(R Z5713 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),Z6738,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3583,(R (R Z7394 u46 46) u64 64),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z7443 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z4844 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z5757 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),Z6781,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R Z7646 u104 104),(R u65 Z218 65)⟩,⟨Z1157,Z5147,Z1157,Z1157⟩,⟨Z2189,(R Z6028 u64 64),Z2189,Z2189⟩,⟨Z2946,Z6936,Z2946,Z2946⟩⟩,⟨⟨Z493,(R (R Z4203 u32 32) u96 96),(R (R Z7836 u64 64) u104 104),Z493⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5516 u32 32) u96 96),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u111 Z2439 111),Z6310,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7124 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4582 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1698 65),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,Z6602,Z2684,Z2684⟩,⟨Z3388,(R Z7303 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3690,(R Z7467 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4864 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,(R Z5785 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2836 117),Z6818,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3866,(R Z7681 u64 64),(R Z280 u78 78)⟩,⟨Z1181,Z5229,Z1181,Z1181⟩,⟨Z2230,Z6102,Z2230,Z2230⟩,⟨(R u57 Z3002 57),(R Z6991 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1449,Z5557,Z1449,Z1449⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6374,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3204,(R (R Z7162 u64 64) u104 104),Z3204,Z3204⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4663 u112 112),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1763 u106 106),(R (R Z5648 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2715,(R (R Z6660 u46 46) u104 104),Z2715,Z2715⟩,⟨Z3446,Z7344,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3727,Z7502,(R u4 Z155 4)⟩,⟨Z1104,(R (R Z4888 u78 78) u112 112),Z1104,Z1104⟩,⟨(R u111 Z2023 111),Z5833,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2892,(R Z6847 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7740 u64 64),(R u4 Z341 4)⟩,⟨Z1224,Z5252,Z1224,Z1224⟩,⟨Z2264,Z6170,Z2264,Z2264⟩,⟨Z3072,Z7038,Z3072,Z3072⟩⟩,⟨⟨Z609,(R (R Z4450 u32 32) u96 96),Z609,Z609⟩,⟨Z1500,(R (R Z5600 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2608,(R Z6446 u64 64),Z2608,Z2608⟩,⟨(R u111 Z3247 111),Z7197,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u90 Z901 90),(R Z4764 u78 78),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1813,Z5677,Z1813,Z1813⟩,⟨(R u117 Z2739 117),Z6720,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3503,Z7372,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3775,(R Z7577 u64 64),(R u68 Z171 68)⟩,⟨Z1124,(R (R Z5116 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u57 Z2095 57),Z5958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),(R Z6883 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4038 u78 78),(R Z7787 u46 46),(R u1 Z392 1)⟩,⟨(R u90 Z1334 90),(R Z5293 u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2320 u46 46),Z6246,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3093,Z7072,Z3093,Z3093⟩⟩,⟨⟨Z658,Z4506,Z658,Z658⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z5616 u32 32) u96 96) u106 106),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2661,Z6514,Z2661,Z2661⟩,⟨Z3337,(R Z7256 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z966,(R (R (R Z4826 u32 32) u78 78) u96 96),Z966,Z966⟩,⟨(R u68 Z1848 68),Z5721,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),(R Z6744 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3589,(R Z7407 u46 46),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3599,Z7418,(R u1 Z7 1)⟩,⟨(R u4 Z980 4),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R Z5734 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R Z6760 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3784,(R Z7601 u46 46),(R u1 Z176 1)⟩,⟨Z1129,(R (R Z5121 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z5982,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),Z6901,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4138 u32 32) u96 96),(R Z7806 u104 104),(R u65 Z424 65)⟩,⟨(R u90 (R Z1339 u89 89) 90),Z5304,(R u90 (R Z1339 u89 89) 90),(R u90 (R Z1339 u89 89) 90)⟩,⟨(R u111 Z2334 111),(R Z6270 u104 104),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3098,(R Z7078 u46 46),Z3098,Z3098⟩⟩,⟨⟨Z669,Z4534,Z669,Z669⟩,⟨Z1594,(R (R Z5621 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2670,Z6538,Z2670,Z2670⟩,⟨Z3355,(R Z7274 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7448,(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z4850 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R (R Z5769 u106 106) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),Z6788,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z248,Z3830,(R Z7656 u46 46),Z248⟩,⟨Z1163,Z5163,Z1163,Z1163⟩,⟨(R Z2215 u47 47),Z6046,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2952 57),(R Z6945 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4369 u32 32) u96 96),(R (R Z7845 u46 46) u64 64),(R u91 Z522 91)⟩,⟨(R (R Z1418 u26 26) u27 27),Z5521,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u111 Z2444 111),Z6330,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7133 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4614,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1720,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1720,Z1720⟩,⟨Z2693,Z6622,Z2693,Z2693⟩,⟨Z3417,(R Z7316 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3708,(R Z7474 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z4871 u78 78),Z1076,Z1076⟩,⟨(R Z1974 u104 104),Z5804,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2847 117),(R Z6828 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z310,Z3876,Z7692,Z310⟩,⟨Z1198,(R (R Z5236 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2239,Z6122,Z2239,Z2239⟩,⟨(R u121 Z3027 121),Z7004,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4438 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,(R (R Z5589 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2560,Z6394,Z2560,Z2560⟩,⟨Z3209,(R (R Z7169 u46 46) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z840 65),Z4682,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5654,Z1782,Z1782⟩,⟨(R u53 Z2724 53),Z6682,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3472,Z7353,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,Z7526,(R u68 Z160 68)⟩,⟨Z1113,(R Z4894 u78 78),Z1113,Z1113⟩,⟨Z2044,(R Z5845 u112 112),Z2044,Z2044⟩,⟨(R Z2906 u104 104),(R Z6859 u46 46),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4009 u78 78) u106 106),(R Z7754 u104 104),(R u4 Z352 4)⟩,⟨(R Z1233 u96 96),(R Z5268 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2278,Z6194,Z2278,Z2278⟩,⟨(R Z3078 u64 64),Z7053,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4458 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5605 u32 32) u96 96),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2623,(R Z6470 u104 104),Z2623,Z2623⟩,⟨Z3295,Z7220,Z3295,Z3295⟩⟩,⟨⟨Z924,(R Z4776 u78 78),Z924,Z924⟩,⟨Z1818,Z5694,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z6727 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3540,(R Z7383 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,(R Z7428 u104 104),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z5748,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2781 117),Z6769,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3799,(R (R Z7629 u46 46) u64 64),(R u65 Z202 65)⟩,⟨Z1137,(R (R Z5125 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2151,Z6002,Z2151,Z2151⟩,⟨(R u121 Z2933 121),Z6921,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,Z4158,(R (R Z7814 u46 46) u64 64),Z440⟩,⟨(R u91 Z1375 91),(R (R Z5509 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6286,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3102,Z7097,Z3102,Z3102⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4563 u106 106) u112 112),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2675,(R Z6554 u46 46),Z2675,Z2675⟩,⟨Z3375,(R Z7286 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7454,(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z4855 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u46 46),(R Z5774 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2819 53),Z6799,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z254,Z3854,Z7665,Z254⟩,⟨Z1172,Z5179,Z1172,Z1172⟩,⟨(R u111 Z2221 111),Z6074,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u90 Z2976 90) 121),(R Z6970 u64 64),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4377,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 (R u90 Z1423 90) 91),Z5538,(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R (R u111 Z2448 111) u112 112),(R Z6346 u64 64),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨(R Z3183 u46 46),(R Z7141 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4646,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1735,(R (R Z5641 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2703,(R Z6638 u46 46),Z2703,Z2703⟩,⟨Z3424,Z7333,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3716,(R Z7479 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z4879 u78 78),Z1088,Z1088⟩,⟨Z1984,Z5813,Z1984,Z1984⟩,⟨Z2869,Z6834,Z2869,Z2869⟩⟩,⟨⟨(R u79 Z322 79),Z3881,(R Z7723 u46 46),(R u79 Z322 79)⟩,⟨(R Z1207 u32 32),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2246,Z6142,Z2246,Z2246⟩,⟨(R u121 Z3037 121),(R Z7021 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1476,(R (R Z5593 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2582,Z6410,Z2582,Z2582⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7182 u104 104),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z864,Z4694,Z864,Z864⟩,⟨Z1790,(R Z5666 u106 106),Z1790,Z1790⟩,⟨(R u53 Z2729 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3489,(R Z7358 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,Z7541,(R u68 Z164 68)⟩,⟨Z1117,(R Z4902 u78 78),Z1117,Z1117⟩,⟨Z2052,Z5861,Z2052,Z2052⟩,⟨(R Z2910 u104 104),(R (R Z6870 u46 46) u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4018 u78 78),(R Z7759 u46 46),(R u68 Z366 68)⟩,⟨(R u90 Z1325 90),(R Z5274 u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2292 u106 106),Z6214,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3086,(R Z7062 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z644,(R (R Z4465 u32 32) u96 96),Z644,Z644⟩,⟨Z1535,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1535,Z1535⟩,⟨Z2646,Z6486,Z2646,Z2646⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7242 u104 104),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4780 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1828 4),Z5704,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z6735,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3550,Z7390,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,Z7434,(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R (R Z5754 u106 106) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),(R Z6775 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3806,Z7643,(R u65 Z212 65)⟩,⟨Z1153,Z5139,Z1153,Z1153⟩,⟨Z2160,(R Z6016 u46 46),Z2160,Z2160⟩,⟨(R u121 Z2940 121),(R Z6928 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4182,(R Z7832 u64 64),(R Z464 u26 26)⟩,⟨(R u91 Z1387 91),(R (R Z5513 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6298,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4574 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1689 65),(R (R Z5629 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R Z6568 u64 64),Z2680,Z2680⟩,⟨Z3384,Z7297,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3683,(R Z7462 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,(R Z5780 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2833 117),Z6808,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3861,(R Z7676 u104 104),(R Z275 u78 78)⟩,⟨Z1178,Z5224,Z1178,Z1178⟩,⟨Z2225,Z6094,Z2225,Z2225⟩,⟨Z2999,(R Z6978 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4427 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u90 Z1435 90),(R Z5552 u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6358,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3199,(R Z7154 u46 46),Z3199,Z3199⟩⟩,⟨⟨Z773,(R Z4656 u112 112),Z773,Z773⟩,⟨(R Z1760 u106 106),(R (R Z5645 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2710,(R Z6654 u104 104),Z2710,Z2710⟩,⟨Z3430,(R Z7339 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3722,(R (R Z7485 u46 46) u64 64),(R u4 Z149 4)⟩,⟨Z1100,(R (R Z4885 u78 78) u112 112),Z1100,Z1100⟩,⟨(R u111 Z2018 111),Z5823,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2881 u64 64),(R Z6842 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R Z7735 u104 104),(R u4 Z335 4)⟩,⟨Z1212,(R (R Z5244 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2254,(R Z6156 u46 46),Z2254,Z2254⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7030 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4447 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R (R Z5597 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2600,Z6430,Z2600,Z2600⟩,⟨Z3244,Z7192,Z3244,Z3244⟩⟩,⟨⟨(R u90 Z895 90),Z4722,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1803,Z5674,Z1803,Z1803⟩,⟨(R u53 Z2736 53),Z6715,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3498,Z7365,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3761,(R Z7566 u64 64),(R u68 Z168 68)⟩,⟨Z1121,(R Z5108 u112 112),Z1121,Z1121⟩,⟨Z2083,Z5867,Z2083,Z2083⟩,⟨(R u57 Z2917 57),(R Z6877 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4031 u78 78),(R Z7768 u64 64),(R Z384 u104 104)⟩,⟨(R u90 Z1329 90),Z5283,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6234,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3090,(R Z7067 u64 64),Z3090,Z3090⟩⟩,⟨⟨Z654,Z4478,Z654,Z654⟩,⟨Z1568,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1568,Z1568⟩,⟨Z2658,Z6502,Z2658,Z2658⟩,⟨Z3319,(R Z7251 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z956,(R (R Z4816 u78 78) u106 106),Z956,Z956⟩,⟨(R u4 Z1836 4),(R Z5714 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z6739,Z2753,Z2753⟩,⟨Z3585,(R Z7397 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7444,(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z4845 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),(R Z5758 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2789 117),Z6782,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3826,Z7647,(R u65 Z219 65)⟩,⟨Z1158,(R Z5148 u106 106),Z1158,Z1158⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z6937,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4204 u32 32) u96 96),(R (R Z7838 u46 46) u104 104),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5517 u32 32) u96 96),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6314,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7127 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4595 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1700 65),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2689,(R Z6606 u104 104),Z2689,Z2689⟩,⟨Z3390,Z7305,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,(R Z7468 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4865 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1970,(R Z5796 u112 112),Z1970,Z1970⟩,⟨(R u117 Z2843 117),Z6819,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,Z3868,(R Z7683 u46 46),Z281⟩,⟨Z1182,Z5231,Z1182,Z1182⟩,⟨(R u111 Z2232 111),Z6106,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3010 57),(R Z6995 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1450,(R Z5568 u112 112),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6378 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3205,(R Z7163 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R Z784 u32 32),(R Z4665 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1764 u106 106),(R (R Z5649 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2716,(R Z6666 u104 104),Z2716,Z2716⟩,⟨Z3458,(R Z7347 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3729,Z7507,(R u4 Z156 4)⟩,⟨Z1105,(R Z4889 u78 78),Z1105,Z1105⟩,⟨(R Z2026 u104 104),(R Z5838 u112 112),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2894,(R Z6850 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7744 u46 46),(R u4 Z345 4)⟩,⟨(R Z1229 u96 96),Z5255,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2266,Z6174,Z2266,Z2266⟩,⟨(R Z3073 u64 64),Z7044,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4453 u32 32) u96 96),Z618,Z618⟩,⟨Z1508,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1508,Z1508⟩,⟨Z2609,Z6450,Z2609,Z2609⟩,⟨(R u111 Z3254 111),(R Z7198 u46 46),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u90 Z905 90),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1814,Z5679,Z1814,Z1814⟩,⟨(R u117 Z2740 117),Z6721,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3505,(R Z7373 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3776,(R Z7587 u64 64),(R u68 Z172 68)⟩,⟨Z1125,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1125,Z1125⟩,⟨(R u57 Z2100 57),Z5966,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2922 57),Z6886,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4039 u78 78),(R (R Z7793 u46 46) u64 64),(R u1 Z398 1)⟩,⟨(R u90 (R Z1335 u89 89) 90),(R Z5294 u112 112),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨(R u111 Z2322 111),Z6250,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3094,Z7073,Z3094,Z3094⟩⟩,⟨⟨Z660,(R Z4513 u106 106),Z660,Z660⟩,⟨(R u91 Z1590 91),(R (R Z5617 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2665,(R Z6518 u46 46),Z2665,Z2665⟩,⟨Z3341,(R Z7261 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z970,(R (R (R Z4827 u32 32) u78 78) u96 96),Z970,Z970⟩,⟨(R u68 Z1853 68),Z5722,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R Z6747 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3591,(R Z7410 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3601,(R Z7422 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1865 u104 104),(R Z5736 u112 112),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2762 53),Z6764,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3786,(R Z7604 u64 64),(R u1 Z180 1)⟩,⟨Z1132,(R (R Z5122 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),Z6910,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4140 u32 32) u96 96),(R Z7808 u46 46),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),Z5305,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2336 111),Z6274,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3099,Z7080,Z3099,Z3099⟩⟩,⟨⟨(R Z677 u46 46),(R Z4553 u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u79 Z1595 79),(R (R Z5622 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2671,Z6542,Z2671,Z2671⟩,⟨Z3357,(R Z7277 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7449 u46 46),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4852 u78 78) u112 112),Z1023,Z1023⟩,⟨Z1919,(R (R Z5770 u106 106) u112 112),Z1919,Z1919⟩,⟨(R u53 Z2810 53),(R Z6789 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z249,Z3831,(R Z7659 u64 64),Z249⟩,⟨Z1164,(R Z5165 u112 112),Z1164,Z1164⟩,⟨(R u111 Z2216 111),Z6050,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2954 57),(R Z6958 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4370 u32 32) u96 96),(R Z7848 u64 64),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5525 u112 112),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6334 u46 46),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R Z3180 u64 64),Z7135,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4624 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1726,(R (R Z5638 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2694,(R Z6626 u64 64),Z2694,Z2694⟩,⟨Z3418,(R Z7319 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3710,(R (R Z7475 u46 46) u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1077,(R Z4873 u78 78),Z1077,Z1077⟩,⟨Z1975,Z5808,Z1975,Z1975⟩,⟨(R u117 Z2848 117),Z6829,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3877,(R Z7696 u64 64),(R u79 Z315 79)⟩,⟨(R Z1203 u32 32),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z6126,Z2242,Z2242⟩,⟨(R u121 Z3028 121),(R Z7005 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4439 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1471,(R (R Z5590 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2576,(R Z6398 u64 64),Z2576,Z2576⟩,⟨Z3211,(R Z7172 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),Z4683,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5657,Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z6686 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3473,Z7354,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,(R Z7527 u46 46),(R u68 Z161 68)⟩,⟨Z1114,(R Z4895 u78 78),Z1114,Z1114⟩,⟨Z2045,(R Z5848 u112 112),Z2045,Z2045⟩,⟨Z2907,(R Z6862 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4010 u78 78) u106 106),(R (R Z7755 u46 46) u104 104),(R u4 Z353 4)⟩,⟨(R Z1234 u96 96),(R (R Z5270 u106 106) u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6202,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3083,Z7056,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4461 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z5606 u32 32) u96 96),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2634,Z6474,Z2634,Z2634⟩,⟨Z3301,Z7227,Z3301,Z3301⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4777 u78 78) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),Z5695,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z6732,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3545,(R (R Z7384 u46 46) u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,Z7429,(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z5749,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2782 117),Z6770,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3800,Z7633,(R u65 Z206 65)⟩,⟨Z1143,(R (R Z5126 u32 32) u96 96),Z1143,Z1143⟩,⟨(R Z2157 u46 46),(R Z6006 u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2936 121),Z6922,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z453,Z4166,(R (R Z7822 u64 64) u104 104),Z453⟩,⟨(R u91 Z1376 91),(R (R Z5510 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6290 u64 64),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3103,Z7108,Z3103,Z3103⟩⟩,⟨⟨(R u79 Z736 79),(R Z4566 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u79 Z1599 79),(R (R Z5626 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2677,(R Z6556 u46 46),Z2677,Z2677⟩,⟨Z3376,(R (R Z7289 u46 46) u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,Z7456,(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R Z4856 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1947,(R Z5775 u106 106),Z1947,Z1947⟩,⟨(R u53 Z2820 53),Z6801,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z257,Z3858,(R Z7666 u64 64),Z257⟩,⟨Z1174,Z5183,Z1174,Z1174⟩,⟨(R u111 Z2222 111),(R Z6078 u104 104),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2977 121),Z6972,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,(R (R Z4422 u32 32) u96 96),Z546,Z546⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5539,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2472,(R Z6348 u64 64),Z2472,Z2472⟩,⟨Z3196,(R Z7144 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z752 79),(R Z4651 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1738,(R (R Z5642 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2704,(R Z6640 u46 46),Z2704,Z2704⟩,⟨Z3425,Z7334,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3718,Z7481,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R Z4882 u78 78),Z1090,Z1090⟩,⟨(R Z1998 u47 47),Z5814,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2871,(R Z6835 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z327 79),Z3882,(R Z7726 u64 64),(R u79 Z327 79)⟩,⟨(R Z1208 u32 32),(R (R Z5241 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2247,(R Z6146 u104 104),Z2247,Z2247⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7023 u46 46) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1481,(R (R Z5594 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2584,Z6418,Z2584,Z2584⟩,⟨(R (R Z3235 u47 47) u64 64),Z7183,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z885 u26 26),Z4702,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1796,(R Z5667 u106 106),Z1796,Z1796⟩,⟨(R u53 Z2731 53),(R Z6710 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3491,Z7360,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3758,(R Z7557 u46 46),(R u68 Z165 68)⟩,⟨Z1118,(R (R Z5060 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2053,Z5864,Z2053,Z2053⟩,⟨(R Z2911 u104 104),(R (R Z6873 u64 64) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4027 u78 78),(R Z7762 u64 64),(R u68 Z371 68)⟩,⟨(R u90 Z1326 90),(R Z5278 u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2293 u112 112),(R Z6218 u46 46),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3087,Z7063,Z3087,Z3087⟩⟩,⟨⟨Z645,(R (R Z4466 u32 32) u96 96),Z645,Z645⟩,⟨(R u90 Z1544 90),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2647,(R Z6490 u64 64),Z2647,Z2647⟩,⟨(R (R Z3314 u96 96) u112 112),Z7243,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4781 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1831 4),(R Z5708 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z6736,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3581,(R Z7391 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,Z7439,(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),(R (R Z4842 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z5755 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),(R Z6778 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3808,Z7644,(R u65 Z213 65)⟩,⟨Z1155,Z5140,Z1155,Z1155⟩,⟨(R Z2161 u46 46),Z6022,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2942 121),(R Z6931 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4201 u32 32) u96 96),(R (R Z7833 u46 46) u104 104),(R Z466 u26 26)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6302,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4578 u106 106),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u65 Z1692 65),(R (R Z5630 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,Z6570,Z2681,Z2681⟩,⟨Z3385,(R Z7301 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,Z7463,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4862 u78 78) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,(R Z5781 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2834 117),Z6809,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3862,(R (R Z7677 u64 64) u104 104),(R Z276 u78 78)⟩,⟨Z1179,(R Z5225 u106 106),Z1179,Z1179⟩,⟨(R u111 Z2226 111),(R Z6098 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3000 57),(R Z6981 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u90 Z1436 90),Z5555,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2507,Z6362,Z2507,Z2507⟩,⟨Z3200,(R Z7158 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4657 u112 112),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1761,(R (R Z5646 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2713,(R (R Z6657 u46 46) u104 104),Z2713,Z2713⟩,⟨Z3441,(R Z7342 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,(R Z7488 u64 64),(R u4 Z152 4)⟩,⟨Z1101,(R (R Z4886 u78 78) u112 112),Z1101,Z1101⟩,⟨(R u111 Z2020 111),Z5824,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2883 u64 64),Z6843,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,Z7736,(R u4 Z339 4)⟩,⟨Z1218,(R (R Z5245 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2259,Z6162,Z2259,Z2259⟩,⟨Z3052,(R (R Z7033 u46 46) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4448 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1498 u89 89),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2602,(R Z6434 u46 46),Z2602,Z2602⟩,⟨(R u111 Z3245 111),Z7193,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z897,(R (R (R Z4755 u32 32) u78 78) u96 96),Z897,Z897⟩,⟨Z1805,Z5675,Z1805,Z1805⟩,⟨(R u117 Z2737 117),Z6716,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3500,(R Z7366 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3762,Z7568,(R u68 Z169 68)⟩,⟨Z1122,Z5114,Z1122,Z1122⟩,⟨(R u57 Z2086 57),Z5871,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),(R Z6879 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,(R Z4032 u78 78),(R Z7778 u46 46),Z387⟩,⟨(R u90 Z1330 90),Z5286,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6238,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3091,Z7069,Z3091,Z3091⟩⟩,⟨⟨Z655,Z4490,Z655,Z655⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z5614 u32 32) u96 96) u106 106),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2659,Z6506,Z2659,Z2659⟩,⟨Z3325,Z7252,Z3325,Z3325⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4819 u78 78) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1837 4),Z5719,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),(R Z6742 u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3586,Z7403,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7445,(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z4846 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1911 117),(R (R Z5761 u106 106) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2806,Z6783,Z2806,Z2806⟩⟩,⟨⟨Z225,Z3827,(R Z7648 u46 46),Z225⟩,⟨Z1160,(R Z5154 u106 106),Z1160,Z1160⟩,⟨(R Z2210 u47 47),Z6034,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2948 57),(R Z6940 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4228 u112 112),(R (R (R Z7839 u46 46) u64 64) u104 104),(R Z515 u15 15)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5518 u32 32) u96 96),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u111 Z2441 111),Z6318,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7128,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4596 u112 112),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u65 Z1703 65),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2690,Z6610,Z2690,Z2690⟩,⟨Z3412,(R Z7306 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3692,Z7469,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4867 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u104 104),(R Z5797 u112 112),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2844 117),Z6820,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3873,(R (R Z7684 u46 46) u64 64),(R Z302 u15 15)⟩,⟨Z1183,Z5232,Z1183,Z1183⟩,⟨(R u111 Z2233 111),Z6110,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3011 57),Z6996,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4433 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1453,(R Z5570 u112 112),Z1453,Z1453⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6382,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3206,Z7165,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4667 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1765,(R (R Z5650 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2717,(R (R Z6670 u64 64) u104 104),Z2717,Z2717⟩,⟨Z3469,Z7348,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3732,(R Z7508 u46 46),(R u4 Z157 4)⟩,⟨Z1107,(R Z4890 u78 78),Z1107,Z1107⟩,⟨Z2032,(R Z5839 u112 112),Z2032,Z2032⟩,⟨Z2896,Z6851,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7747 u64 64),(R u4 Z346 4)⟩,⟨(R Z1230 u96 96),Z5264,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2267,Z6178,Z2267,Z2267⟩,⟨(R Z3074 u64 64),Z7046,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4454 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1509,(R (R Z5602 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2610,Z6454,Z2610,Z2610⟩,⟨Z3259,(R Z7201 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u90 Z908 90),(R Z4772 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1815,(R Z5687 u112 112),Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z6722,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3527,(R Z7376 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3778,(R Z7591 u104 104),(R u68 Z173 68)⟩,⟨Z1126,(R (R Z5118 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u121 Z2121 121),Z5970,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),Z6891,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4040 u78 78),Z7798,(R u65 Z415 65)⟩,⟨(R u90 (R Z1336 u89 89) 90),(R Z5296 u112 112),(R u90 (R Z1336 u89 89) 90),(R u90 (R Z1336 u89 89) 90)⟩,⟨(R u111 Z2323 111),Z6254,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3095,Z7074,Z3095,Z3095⟩⟩,⟨⟨Z663,(R Z4515 u106 106),Z663,Z663⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2666,(R Z6520 u46 46),Z2666,Z2666⟩,⟨Z3351,(R Z7271 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z5723,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z6750,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3594,Z7413,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39752 ok39752)
