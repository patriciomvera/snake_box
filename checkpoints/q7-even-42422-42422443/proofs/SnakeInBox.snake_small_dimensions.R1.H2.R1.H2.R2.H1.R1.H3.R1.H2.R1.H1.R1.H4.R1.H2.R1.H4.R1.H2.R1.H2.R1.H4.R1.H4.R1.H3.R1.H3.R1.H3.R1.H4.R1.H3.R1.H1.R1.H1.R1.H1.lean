import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s13198 : Store4 := (node (node (node (node (node (lf 155659) (lf 12550824091) (lf 132506990543024) (lf 9298239994716249522262)) (node (lf 14026940557) (lf 14698520779) (lf 114852565098911132447113276) (lf 1022431474689376278)) (node (lf 12013887651) (lf 122610110881991) (lf 3522875) (lf 124807858159686)) (node (lf 97318524477583) (lf 66527500755045) (lf 136353133035596) (lf 7674566193072293806102))) (node (node (lf 1253521) (lf 2089135) (lf 1728691) (lf 124803965157388)) (node (lf 151736094490645) (lf 8707800064226900869260) (lf 3547567) (lf 1022418281220735008)) (node (lf 1035927981531660455) (lf 52233044189211) (lf 3473755) (lf 6789077437138304417806)) (node (lf 16174686353) (lf 1941675) (lf 2064508) (lf 999881587628425238))) (node (node (lf 11476885643) (lf 1613893) (lf 7986667575) (lf 1022399588314824718)) (node (lf 3825475609) (lf 8781650092566125265038) (lf 3244321) (lf 1022435873675477028)) (node (lf 11879653541) (lf 16980353243) (lf 3252619) (lf 7674566188674247294990)) (node (lf 33538661720085) (lf 16175177933) (lf 131952938975276) (lf 8117504225823265783834))) (node (node (lf 1187857) (lf 7047028807) (lf 16712122552) (lf 124805575901204)) (node (lf 2214813719) (lf 6107619411) (lf 3309873) (lf 1022424879901212728)) (node (lf 103915728511141) (lf 139652943757518) (lf 1409068) (lf 693636807732150292)) (node (lf 12282388631) (lf 16175194287) (lf 131953475846196) (lf 12282388631)))) (node (node (node (lf 1335435) (lf 68723570860077) (lf 974931) (lf 126459138850916)) (node (lf 7674638256168252850316) (lf 13893197963) (lf 2089087) (lf 1022407285701640218)) (node (lf 10773348927599102173218) (lf 9076798002144061571270) (lf 3227975) (lf 124808529248336)) (node (lf 1450033) (lf 108807751456828358694338600) (lf 126457662455886) (lf 6789140491931134230550))) (node (node (lf 1646745) (lf 1548449) (lf 8389566565) (lf 1022407284762116108)) (node (lf 100065759912082) (lf 1695823) (lf 3293449) (lf 1022431475360464928)) (node (lf 3288670247) (lf 104576584825607806998102042) (lf 3318163) (lf 8191029986742780477454)) (node (lf 3959857203) (lf 1958059) (lf 136354743648356) (lf 7674566195271317061658))) (node (node (lf 1206988890464952330) (lf 1026932878649893058) (lf 16712130743) (lf 1022408384407977998)) (node (lf 12416393367) (lf 12396576851988690042896) (lf 3260709) (lf 1022425978204897318)) (node (lf 3959791659) (lf 69825364451415) (lf 3375485) (lf 7674638246268285353998)) (node (lf 101167217918116) (lf 15906676909) (lf 100067235512366) (lf 8191147090228696973344))) (node (node (lf 2214731789) (lf 7047094345) (lf 1024123) (lf 124807186710548)) (node (lf 6375612439) (lf 14698569923) (lf 3424567) (lf 1022424880169648188)) (node (lf 6936768500368374268044) (lf 1892579) (lf 131953073193006) (lf 828750296124751892)) (node (lf 11511025036863824265240) (lf 16040714415) (lf 117659958689846) (lf 11511025036863824265240)))) (node (node (node (lf 1597603) (lf 16980091061) (lf 2056439) (lf 138554572243056)) (node (lf 10403111059) (lf 121509793849485) (lf 17114718431) (lf 1022424877887946778)) (node (lf 1368103) (lf 1549287205854838808) (lf 3342673) (lf 7674485122781442850828)) (node (lf 11216124826914795094032) (lf 811083) (lf 139652339056726) (lf 8117360108436166410262))) (node (node (lf 1006739467) (lf 12685090993) (lf 8523817079) (lf 1022420478901846028)) (node (lf 117659959222418) (lf 100949364644900102929465358) (lf 3326221) (lf 124805308022816)) (node (lf 3825541157) (lf 9224371956933029675162) (lf 3457383) (lf 6789095451536813932558)) (node (lf 12148170915) (lf 9224444023323630321834) (lf 136355548954736) (lf 7674638252865355120666))) (node (node (lf 94567664820362) (lf 963883583378350274) (lf 16577650871) (lf 1022425976594284558)) (node (lf 14564139161) (lf 114912858316945) (lf 3309863) (lf 1022418282294476848)) (node (lf 1417261) (lf 6376054863) (lf 3383707) (lf 6936804512115580141582)) (node (lf 11437512781245968695334) (lf 7584211047) (lf 9298239972726016966702) (lf 936836690403262496))) (node (node (lf 5436088337) (lf 14564270279) (lf 2072827) (lf 124809065988116)) (node (lf 6375563279) (lf 14832836805) (lf 3227961) (lf 1022425980218163268)) (node (lf 8707709976289488437388) (lf 107598678076773038304280612) (lf 126455917625396) (lf 6936669408524805292054)) (node (lf 16711622839) (lf 7584161841) (lf 138550679928886) (lf 16711622839)))) (node (node (node (lf 598033) (lf 1532079) (lf 2056419) (lf 9298194966416557129828)) (node (lf 14161240211) (lf 121510062301325) (lf 8523817073) (lf 124804905369626)) (node (lf 10847144912192706764834) (lf 136903762043033) (lf 3277145) (lf 693632409685622798)) (node (lf 11879686313) (lf 1958125) (lf 1867876) (lf 8191183113528157863958))) (node (node (lf 10403029131) (lf 103366442483872) (lf 8523800663) (lf 1022435872064864268)) (node (lf 3825410071) (lf 8781650092566125297862) (lf 3293461) (lf 1022420480512458788)) (node (lf 7046897705) (lf 68725718605901) (lf 3539307) (lf 693632414920163342)) (node (lf 1482805) (lf 8389500973) (lf 98967589650476) (lf 7674692296060883664922))) (node (node (lf 95667176464522) (lf 1646665) (lf 8121032761) (lf 124804100063246)) (node (lf 119859250946194) (lf 8855378520966094717072) (lf 3457327) (lf 1022435874480783408)) (node (lf 33538124849165) (lf 140202699579599) (lf 3539327) (lf 8117504219226196017166)) (node (lf 12416639143) (lf 8523735087) (lf 7896134304032744914996) (lf 999895881279586352))) (node (node (lf 11879456911) (lf 5302231115) (lf 2072701) (lf 1022408384944848918)) (node (lf 10805772432) (lf 1761367) (lf 3391803) (lf 124807723941956)) (node (lf 11142328842871013457934) (lf 108203214782563847118798886) (lf 125356808634426) (lf 693636812966674454)) (node (lf 11585104750433446281258) (lf 132507124990128) (lf 131955220676686) (lf 11585104750433446281258))))) (node (node (node (node (lf 286731) (lf 1548349) (lf 974965) (lf 131956025983066)) (node (lf 11879587985) (lf 13758980235) (lf 139105000063196) (lf 1022435872735952918)) (node (lf 1351717) (lf 122610110881943) (lf 3350935) (lf 1022435876628267088)) (node (lf 11879702671) (lf 57731273498697) (lf 117661569302606) (lf 8117288050842128351254))) (node (node (lf 1384593) (lf 139650460467374) (lf 1126035161941164210) (lf 1022399588180606988)) (node (lf 1237015) (lf 8707854109071898132620) (lf 3211529) (lf 1022420480244023328)) (node (lf 1035927981531652258) (lf 104576584825608357357961290) (lf 3490139) (lf 6936651389728249266190)) (node (lf 8855234388183685070992) (lf 1958115) (lf 2080894) (lf 6493974574551758274586))) (node (node (lf 13624369291) (lf 1459221259681833026) (lf 17114800375) (lf 1022401787338113038)) (node (lf 5972959257) (lf 8781650092016033906830) (lf 3277089) (lf 124805576458276)) (node (lf 12416524453) (lf 16980353229) (lf 3449251) (lf 8117288046444081840142)) (node (lf 93091568025198314593337380) (lf 16175177901) (lf 138550008840236) (lf 936833391868379162))) (node (node (lf 1140973581) (lf 5436416069) (lf 136905708208312) (lf 124805710135316)) (node (lf 2214813711) (lf 1761491) (lf 3375413) (lf 1022431476971077688)) (node (lf 97318390243469) (lf 827491) (lf 126455380754476) (lf 720658405899026452)) (node (lf 9076626847213796245654) (lf 17114718439) (lf 138550545711156) (lf 9076626847213796245654)))) (node (node (node (lf 1597579) (lf 68723570810925) (lf 811091) (lf 131956697071716)) (node (lf 1204243) (lf 14698504387) (lf 14093884496544902529118) (lf 1022408385213284378)) (node (lf 1026915284316102818) (lf 9076798002144061571222) (lf 3457359) (lf 124809066119256)) (node (lf 62125695688749) (lf 892971) (lf 131955220676686) (lf 6936714444521079078934))) (node (node (lf 1646761) (lf 1515697) (lf 8389566517) (lf 1022408384273760268)) (node (lf 117657945956498) (lf 44535523106831) (lf 3195149) (lf 1022435873407041568)) (node (lf 3825541159) (lf 122610379350171) (lf 3375461) (lf 675618016410648590)) (node (lf 3959873587) (lf 1859787) (lf 139653278580836) (lf 8117288053041151606810))) (node (node (lf 1207006482650996746) (lf 1630279) (lf 17114783975) (lf 1022413881966198798)) (node (lf 14563877015) (lf 12396716465226540187664) (lf 3309861) (lf 1022431475763118118)) (node (lf 3959808043) (lf 6376087639) (lf 3391869) (lf 8117360104038119899150)) (node (lf 103366241173668) (lf 16980484301) (lf 117659421818926) (lf 792721502327144480))) (node (node (lf 3288473613) (lf 7047159881) (lf 1040507) (lf 124807723646996)) (node (lf 6375612431) (lf 14698569875) (lf 3473719) (lf 1022425979681292348)) (node (lf 8707655931444491223180) (lf 1859779) (lf 102266661453876) (lf 5903651740395191353366)) (node (lf 94300641405253634983526424) (lf 1974385) (lf 119858981978166) (lf 94300641405253634983526424)))) (node (node (node (lf 106663500726410) (lf 16980091053) (lf 2023651) (lf 139654083887216)) (node (lf 12013723795) (lf 121510062301381) (lf 1148555360443678942) (lf 1022425977399590938)) (node (lf 56628540203047) (lf 1549304248486395928) (lf 3408215) (lf 5903651734897633214476)) (node (lf 11216124826914660876304) (lf 811051) (lf 1785946) (lf 8191147084731138834454))) (node (node (lf 1812045835) (lf 12685090977) (lf 8121147495) (lf 1022424876948422668)) (node (lf 1253401) (lf 122609573945543) (lf 3195157) (lf 1022408385884373028)) (node (lf 7046766629) (lf 9224362949183415074970) (lf 3539303) (lf 6936669404126758780942)) (node (lf 12148170899) (lf 1941613) (lf 6641611587432091074604) (lf 8117360110635189665818))) (node (node (lf 112159850864778) (lf 1035941177416278210) (lf 2039929) (lf 1022431474152505358)) (node (lf 1269787) (lf 132505178595473) (lf 3457325) (lf 1022420481317765168)) (node (lf 33538393350181) (lf 8523604055) (lf 3408255) (lf 8191183109130111352846)) (node (lf 11437512781245968695318) (lf 7584210991) (lf 100067638165556) (lf 999887085186564128))) (node (node (lf 5436219409) (lf 14027399365) (lf 2089211) (lf 15234564116)) (node (lf 6375530511) (lf 14765719762) (lf 3277113) (lf 1022431477776384068)) (node (lf 1433647) (lf 129757741859012) (lf 136351522422836) (lf 7674539171474529533974)) (node (lf 16711622837) (lf 62129454063665) (lf 8486529194683838267446) (lf 16711622837)))) (node (node (node (lf 335897) (lf 2089147) (lf 2056403) (lf 9298276031209849946212)) (node (lf 945853788618670227) (lf 121509793800333) (lf 8389599345) (lf 1022407286104293408)) (node (lf 819750800968704162) (lf 16711885001) (lf 3293529) (lf 720654007852498958)) (node (lf 11879686289) (lf 1941731) (lf 1884262) (lf 7674692293861860409366))) (node (node (lf 10403045515) (lf 4765294659) (lf 8523800631) (lf 1022439170599796748)) (node (lf 2214797333) (lf 8191291231262545068174) (lf 3326229) (lf 1022424878559035428)) (node (lf 11342766245) (lf 191321265094732) (lf 3285391) (lf 6493974567954688507918)) (node (lf 33538930286629) (lf 7315497005) (lf 100067101294636) (lf 7969840201240773361690))) (node (node (lf 113259362508938) (lf 4899528773) (lf 8120901689) (lf 124804636262420)) (node (lf 119859250946186) (lf 1080978823360118928) (lf 3522863) (lf 1022439173015715888)) (node (lf 90673421238059478307651620) (lf 122610177982670) (lf 98967589650476) (lf 936826794798612494)) (node (lf 12416639127) (lf 7449731119) (lf 113261777895476) (lf 990906274210873424))) (node (node (lf 14026940559) (lf 6107537483) (lf 8389566525) (lf 1022413882503069718)) (node (lf 2617548835) (lf 48934106488855) (lf 3440955) (lf 1022431477910601798)) (node (lf 11142328842320922066958) (lf 1108016365720846534) (lf 136351925076026) (lf 6493974572352735019030)) (node (lf 11585104750433446215706) (lf 1085498367919390896) (lf 119861129461846) (lf 11585104750433446215706))))) (node (node (node (node (lf 286739) (lf 33539064504365) (lf 958547) (lf 139652607492186)) (node (lf 14027071633) (lf 13893198019) (lf 139105000063164) (lf 124804636934166)) (node (lf 55528894341157) (lf 119311441649815) (lf 3547567) (lf 1022438075651555408)) (node (lf 11745452175) (lf 66528037642343) (lf 1687630) (lf 8191075027137100775446))) (node (node (lf 1646737) (lf 1548473) (lf 8389599349) (lf 1022401787203895308)) (node (lf 5838921751) (lf 8707854107422429315212) (lf 3227913) (lf 1022424878290599968)) (node (lf 1384489) (lf 104576584825608357357895706) (lf 3539291) (lf 7674521152677973508110)) (node (lf 1466419) (lf 2056431) (lf 126459138850916) (lf 6789122479731647971354))) (node (node (lf 7453250302387237781643) (lf 13758931139) (lf 16712130791) (lf 1022405085873045518)) (node (lf 5973155865) (lf 1712209) (lf 3326241) (lf 1022413883576811558)) (node (lf 12416589993) (lf 138553297944780) (lf 3187075) (lf 8191075022739054264334)) (node (lf 846777897163571364) (lf 16980484325) (lf 9298239971626505338924) (lf 999883786651680794))) (node (node (lf 2214731791) (lf 7047028805) (lf 136905708208312) (lf 124806381305876)) (node (lf 6375612443) (lf 1794259) (lf 3424565) (lf 1022435875017654328)) (node (lf 103915728511117) (lf 843875) (lf 136350985551916) (lf 828744798566531092)) (node (lf 1515577) (lf 17114718415) (lf 112162400469046) (lf 1515577)))) (node (node (node (lf 1335443) (lf 12685107381) (lf 679987) (lf 131956831289446)) (node (lf 1543675923) (lf 14698504331) (lf 17114783983) (lf 1022413882771505178)) (node (lf 1026919682362613922) (lf 9076770979996205891734) (lf 3244369) (lf 124809468772446)) (node (lf 11215841098488869093392) (lf 909387) (lf 1753174) (lf 6789149499130388987926))) (node (node (lf 109962438312080) (lf 1515681) (lf 7852564533) (lf 1022413881831981068)) (node (lf 963870386017198226) (lf 52232238784527) (lf 3244301) (lf 1022438072430329888)) (node (lf 7046766631) (lf 122610245066907) (lf 3457381) (lf 5903651735997144842254)) (node (lf 12282405043) (lf 1859755) (lf 131956831289446) (lf 8191075029336124031002))) (node (node (lf 1207006484530044938) (lf 56630687948871) (lf 17114783959) (lf 1022418280012775438)) (node (lf 12416458905) (lf 12396716465226405969936) (lf 3162407) (lf 1022435873809694758)) (node (lf 11745468587) (lf 6376087631) (lf 3416479) (lf 8191147080333092323342)) (node (lf 1499191) (lf 16980484269) (lf 126455514972206) (lf 6936804522011184791584))) (node (node (lf 5435957261) (lf 13490512069) (lf 1007707) (lf 124807857881108)) (node (lf 1812127759) (lf 14832836819) (lf 3522871) (lf 1022431477239513148)) (node (lf 8707709976289488486540) (lf 1859747) (lf 1474612) (lf 6493947550754970746902)) (node (lf 11511308765289616048152) (lf 62129856913457) (lf 126456051843126) (lf 11511308765289616048152)))) (node (node (node (lf 204817) (lf 1135011022429913260) (lf 2023635) (lf 139654889193596)) (node (lf 14161207443) (lf 130306155323589) (lf 8523849849) (lf 1022431474957811738)) (node (lf 10846928735012546469922) (lf 16711885015) (lf 3424599) (lf 7674566187574735667212)) (node (lf 132503030849709) (lf 614443) (lf 131956025983066) (lf 792716004769005590))) (node (node (lf 1812062219) (lf 12685025441) (lf 8121147447) (lf 1022425976460066828)) (node (lf 1677910037) (lf 114912858267791) (lf 3227925) (lf 1022413883442593828)) (node (lf 3825606697) (lf 9224371956382669815962) (lf 3309929) (lf 7674539167076483022862)) (node (lf 12550856883) (lf 8389501029) (lf 7600869300864496861228) (lf 792718203792261146))) (node (node (lf 1171471) (lf 1035945575462789314) (lf 8121131097) (lf 1022435872199081998)) (node (lf 6107389979) (lf 1080978823360118984) (lf 3408175) (lf 1022424879364341808)) (node (lf 26941055082509) (lf 140202699612375) (lf 3441023) (lf 7969840194643703595022)) (node (lf 11437512780695877238806) (lf 8523735143) (lf 7600896326860307644468) (lf 8117504237917893689392))) (node (node (lf 9731956877) (lf 14564270277) (lf 2056411) (lf 1022401787874983958)) (node (lf 1288081172219478030) (lf 14497235140) (lf 3309881) (lf 1022435875822960708)) (node (lf 26941189316623) (lf 129757741858980) (lf 1490998) (lf 8117261029244364079126)) (node (lf 16711622825) (lf 7583965233) (lf 138550948364346) (lf 16711622825)))) (node (node (node (lf 598057) (lf 1499311) (lf 1859795) (lf 9298276032309361573990)) (node (lf 1243022086067363858) (lf 130306960629901) (lf 3416479) (lf 1022408385615937568)) (node (lf 1035923583082487970) (lf 16711884953) (lf 3391835) (lf 5903633721598635327502)) (node (lf 16174686381) (lf 2056429) (lf 1966192) (lf 8117504223624242528278))) (node (node (lf 11476787339) (lf 13356277955) (lf 7986798679) (lf 124803965845516)) (node (lf 3825410069) (lf 8781587041621250719886) (lf 3408159) (lf 1022425978070679588)) (node (lf 11879653543) (lf 191323345494092) (lf 3482023) (lf 6789122473134578204686)) (node (lf 33538930286613) (lf 16175177957) (lf 102266124582956) (lf 8191201130125690634266))) (node (node (lf 113261375783055) (lf 5436416071) (lf 136905775325369) (lf 124804904730644)) (node (lf 981886983751221386) (lf 1080978823360086160) (lf 3211569) (lf 124806381764656)) (node (lf 90673421238059478307651596) (lf 139652943790294) (lf 102266124582956) (lf 8191327224318187470862)) (node (lf 16577405111) (lf 16175194343) (lf 8486430114392524308532) (lf 16577405111))) (node (node (lf 10805715085) (lf 6107553867) (lf 8389500989) (lf 1022424877619511318)) (node (lf 11208532131) (lf 103367511432038939215151126) (lf 3473723) (lf 1022435875957178438)) (node (lf 11879702699) (lf 1108016365720846502) (lf 1671244) (lf 6789122477532624715798)) (node (lf 11585104749883086422042) (lf 1085498367919390896) (lf 131955757547606) (lf 11585104749883086422042))))) (node (node (node (node (lf 1204363) (lf 68723570860085) (lf 958515) (lf 9298239996915272777818)) (node (lf 14027202705) (lf 14698537163) (lf 139104999932092) (lf 1022405086678351898)) (node (lf 10773132750418941878306) (lf 122609976533143) (lf 3293509) (lf 1022439175163199568)) (node (lf 8781442908838841073806) (lf 66528037642341) (lf 125358150811726) (lf 720658410730946582))) (node (node (lf 1384601) (lf 1548465) (lf 8121131061) (lf 1022405085738827788)) (node (lf 118209782145171) (lf 8707854109071898083468) (lf 3260681) (lf 1022425977802244128)) (node (lf 2751782949) (lf 104576584816600607743361050) (lf 3342685) (lf 8117243010447808053262)) (node (lf 3691421747) (lf 1958091) (lf 131956697071716) (lf 6936696432321592819738))) (node (node (lf 1155085) (lf 15369609413) (lf 16712130775) (lf 1022407284896333838)) (node (lf 10805780631) (lf 62127843434573) (lf 3195173) (lf 1022424878693253158)) (node (lf 3154485291) (lf 1826911) (lf 3219847) (lf 720654012684435470)) (node (lf 103366442524850) (lf 15906676941) (lf 98967723868206) (lf 7674638256163890004000))) (node (node (lf 5435957263) (lf 5973352521) (lf 16711876792) (lf 124806918242324)) (node (lf 2214780943) (lf 14698602707) (lf 3408183) (lf 124806918635576)) (node (lf 103915460010125) (lf 1876195) (lf 1425454) (lf 720660604922314772)) (node (lf 66524279136309) (lf 17114718383) (lf 113261912113206) (lf 66524279136309)))) (node (node (node (lf 1597587) (lf 16980091067) (lf 111830139851395718072385586) (lf 136355548954736)) (node (lf 1812111379) (lf 1679437) (lf 17114783967) (lf 1022418280818081818)) (node (lf 1026919682631049378) (lf 1777753) (lf 3293521) (lf 5903597691702104670220)) (node (lf 91882494582086001678942224) (lf 909355) (lf 131955757547606) (lf 7674638250666331865110))) (node (node (lf 1138699) (lf 1450145) (lf 2023543) (lf 1022418279878557708)) (node (lf 117659959230615) (lf 52232104501263) (lf 3260685) (lf 1022439171941974048)) (node (lf 3288670245) (lf 9224371956933029675210) (lf 3424615) (lf 6493947546356924235790)) (node (lf 12550840499) (lf 2056395) (lf 136354877866086) (lf 720660609754202138))) (node (node (lf 1207006484530069517) (lf 12027736550504854519879) (lf 17114783927) (lf 1022424877082640398)) (node (lf 14563942553) (lf 132505178595533) (lf 3227943) (lf 124805710676006)) (node (lf 6862972516324592599178) (lf 8523604059) (lf 3539325) (lf 792711606722494478)) (node (lf 31339772698647) (lf 15906480301) (lf 131953073193006) (lf 8191183119025716002848))) (node (node (lf 3288604689) (lf 14027399367) (lf 1007675) (lf 124808529051668)) (node (lf 6375563287) (lf 14564352197) (lf 3178809) (lf 124807187071036)) (node (lf 8707709974640019669132) (lf 57731139018789) (lf 125356405981236) (lf 6789095455934860443670)) (node (lf 136901614297269) (lf 7584161873) (lf 131953610063926) (lf 136901614297269)))) (node (node (node (lf 335889) (lf 1532087) (lf 2023603) (lf 9150621013826612281444)) (node (lf 12013756563) (lf 114912724033677) (lf 8523849841) (lf 1022435873004388378)) (node (lf 10847144907794660253730) (lf 136903762043081) (lf 3227993) (lf 675618010907705358)) (node (lf 16174686383) (lf 109412288176133264657432618) (lf 136354072559706) (lf 6936804516513626652694))) (node (node (lf 9597722763) (lf 12416589985) (lf 8523800679) (lf 1022431474018287628)) (node (lf 2214797335) (lf 122609573945487) (lf 3277077) (lf 1022418281489170468)) (node (lf 7046832169) (lf 1810525) (lf 3457387) (lf 8117261024846317568014)) (node (lf 6863008549520194945170) (lf 7315693613) (lf 7896017206044386557996) (lf 6936804518712649908250))) (node (node (lf 5301985295) (lf 1035945575865450695) (lf 8121032793) (lf 1022439170734014478)) (node (lf 102264984453258) (lf 941365585509941392) (lf 3440943) (lf 1022431476434206768)) (node (lf 33538393350157) (lf 140202699612367) (lf 3473791) (lf 8191246159524894654478)) (node (lf 12416639155) (lf 7449927727) (lf 102266661453876) (lf 990888682024828976))) (node (node (lf 10805715087) (lf 14564335817) (lf 2056379) (lf 1022405086409916438)) (node (lf 158331889188880) (lf 14765670596) (lf 3359035) (lf 1022439174357893188)) (node (lf 11142328842871013457958) (lf 57731273252903) (lf 1523770) (lf 8191048005539336503318)) (node (lf 16711622809) (lf 132507124990160) (lf 9150548944137946316878) (lf 16711622809)))) (node (node (node (lf 1188989886728962064) (lf 2089143) (lf 1859763) (lf 1022395190134030348)) (node (lf 151734215417874) (lf 8117504253868195217548) (lf 3514795) (lf 1022413883174158368)) (node (lf 1035927981128999074) (lf 1117012018962432152) (lf 3440987) (lf 6493929531958414721038)) (node (lf 16174686377) (lf 1941707) (lf 2031736) (lf 936831192845123606))) (node (node (lf 13624270987) (lf 8338874188302428700867) (lf 7986798647) (lf 124804099375118)) (node (lf 5972893717) (lf 8781650092566125297806) (lf 3211553) (lf 1022431475628900388)) (node (lf 12416524455) (lf 14832853197) (lf 3424627) (lf 6936696425724523053070)) (node (lf 31339638464533) (lf 16980517101) (lf 125355869110316) (lf 846761399320805402))) (node (node (lf 113261375774858) (lf 5973286983) (lf 16712122584) (lf 124805307432980)) (node (lf 981886983751221386) (lf 1080978823225868432) (lf 3260721) (lf 1022420481854636088)) (node (lf 103915460059277) (lf 139652943790286) (lf 119858310889516) (lf 999877189581914126)) (node (lf 101717107859607) (lf 17114734831) (lf 9298086853637220974644) (lf 101717107859607))) (node (node (lf 11879456909) (lf 13893214411) (lf 8389369917) (lf 1022425977131155478)) (node (lf 12013838499) (lf 103367511432038389123694614) (lf 3506491) (lf 1022439174492110918)) (node (lf 11879702695) (lf 62129454243941) (lf 131955086458956) (lf 6936696430122569564182)) (node (lf 12685107355) (lf 132507124760752) (lf 139652339056726) (lf 12685107355))))))
set_option maxRecDepth 524288 in
private def p13198 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x142224c2f505360bca200c2e308450ffe200839907fd101e2528820836b112423b81b4880b01ac0c6804908221372201c3df0a5d0bf6108848683a7101c201840509d214540e982fd03ca0c3c23148a18292204207ec0fd0235227e41681130a6613b40ea489d85aa0b7c03d82c2913706fc08340ad815a025604a80930845217e01b807500a2014c02d805904fe0fa442f42a787320e9c150429f854e0e7c14f4899853a0a441d8411786ee045a164c0710a1a0b24154805a912f01a428bc08d05831204259809e8577023c04f401d803a006c00b85170621063e15d82c0803f007c266818e912b009c18f489380420c7a3c1c08105b90a06140878291230e641d382a290bf0f3c42f488f8056008c16e488d84c2129200ac0fb002a005c26584f5095204640f583810211222e1778422812f025c2114889811a027a443c09d00020122442c03900a5016e01b807500b5078e20f841303c5220e0a0810c9103050c085487f867215f243ec2670e1121ee0ed80ae90f3052c0bc423d84da08f243bc0fb020d058e0b1810a90eb031c057487380ee0172438c3d908d521be25784b690db0244055486b834e074a0dac1b5084521a6082842d06e1219e1ca81fc90cb081c284486384221212430c14b0a690e2e1c58468829b05340b6485f829a0ec242ec1131019216e10681af0fd5184e22181f308c5183e30784950c25216618a844708bd204e0a482091025215e02b83db02f121560f287aa900702942208802856309f402b83db0561214e06580ae824304fc09048518046009c07c484f804a0922426c02105bd1f763ee839f0ff9212e22583e3092515362a682fc909300240db43c5878a120a423c03b00b1211618d8462908706dc00480d6908300ec02f4835803e13340c84529827204ac294436184420d823f4c03b00b51f8e1f387df8886124a3c1c33f05b5091e1e3824706e5151603d805c87970f2c242454387ca14ba2a0c3cb0686120a29ec19b033200b20c9c01f099a064a29dc4430a730f94249453780f2017215dc3a7057508f611e82548447083c11144e3885a138a280c46f0a0103d623780f488eb11d43ef453588de1fa2294c3651069149e23a87828a1311bc3f141fb88de07ea0bbc3d302ed0de61b28378899314ec26444af8a7612ba26fc53b09bd133e2a084ce896b150425a45058a821422276c50509d9144629e853689cb150c27245038a06149a270c5030a2113462948534899b14a427044cb8a521342254c5290995128e2a284cc872f14e41cb401f8952007a240c4a3003d07f623781fc88d311a4240432588da0c92194c46d06510c8e2368322864f11b4193437186c60dc2405c4711015152e239854a8a5f11cc29747f780fe1fda3f9c13b0fe5124e2398492866311d4198433588ea0cd2197c475065d0cce23a83328fbb11d43ee448788e2121a11fc36b047d0dd61b3837486fb0da41be437b86d20dea242c4710909120e2388482901311d4404480f88ea203a41fc21b01b120f62218460807f20a40bd403d80b200f401f83b090770cac06c48398846026c41bc3ad0756011426d483587aa0de2419c41308bd056e1db810502b51eae223831508c51e0e17284228e871eac3c180ed0e850ff616783fc90630c6c22f482f882e1182416c36507ae10fc089837889c7138c0e181e508c1122e1b4848a89a714f426947e382961f8a245c4450915142e29e850a905706dc21141f988de052c0fc482989b213f2413c1270d9d208e411801e89170f741be446b88d6122a412c3e1032e0fe20f8c1f108921182296c53d0a5912962a084a5003d205e00f8817020d151e18e846282ff05fc08e44b38a8e12ca28bc51701ed16f610385bc904710442514821898203da3fac0cb015112ae3fa84aa89d3150c274453f885a103e2a1853f081d145e28b85410981207e29884fc8823151c25543a5874a0fe4208881d8456118240dc27708bd2066042802c902f131c25145198fca139a253c01f094e1462185c07b00590686068802c81b70c5418540d981b6001c06c419f8342067c01641fb829208240fd450183f60ca428085050a492036220880c8ffb11d43fe45158a8614523eec2e50fb9205628285008a6314f4298454989ee1522409c1ab102311bc0fc480f87561074199480d814a0752405c3bf0909202614082e5067e0cca403c4a7003d201626084f18a8213c228dc51b09eb14a427a480385c20bf229bc537072d152e1ef8492893b12742a5454d8a9a1452400c025005203e22a6c5430aa914be226849289af0efc26b452386d20db408e449f893e148a28ec54d0a39136e1b5836d0025135e23b820f0909128625084da8317135c2a1852e82ef051c0c581768fff052c0d581fc8ffb0d0424147d987ea0fbc3ec44d98a7a1362253c53b094d1fee11e82528ff304ec07e810c8fef059402847f58a8e12fa3f9c0fd02151fc609f802c8fa30fc41fa87d089f30da4239844b0845131e2a384c6897b05fc09e812081eb07f407a84f90a9a12f23f7c471078a12120fbc1f503ee00b22a8c46b0876122a27bc55109ed0b6e23a82e5065d0b5616a802505b51f7e3ef83348fdb11c41e6821309090dce1b383728fd707cc0e347e981aa07f23f3c5530fcb153427c47e3835207e23f0c46d01aa07ea3efc2e905d6004a3eec341065d) (ReplayFast.packedGroup 6 0xbca307c6a50c661a4403480bb104513ae000887a89cb22b42cf446b812222a21c7c60f0b3d0c2e13b830a85d3036406b82e500120ba2101c28704050ae6138827705710d2640684eb02f503d60d580f484070f9416141fd86920b8410184e503fa154c1c7846a8fc309bc12a4519814a146221bc43708d510260a5885710521f821e8c2e107210f0e3a880e70f2d0d36204846a865300e4009427d88de0d3406a827d07a213f42908861081a0ca20a6c3c3029921a610c8566900b030407b880503d10f460a583d081eb029407a42d9810e0b6230dc38506fe186a433c3e50571219615c832f84e2095206fc28706ae0cba01dc03b01bd0a9e17882a681b70b8c06d46cf824e1b3a054c0af0152111c04a416584ea01e40d0405182ca0142411c823110d144613d8510876f0edc434482d877e218a2acc0bb0581147e0a5851f10c915260a5851f03f114761dc854883f306ac0fc44e58fca1474272452d896a2222272c8670651125612482f6884f0e9c152438d84ea0bda081c10306eb12542d04371833a14b2081c4990206202c2ce42138fda1702101c8150ab213fc24f82e1069211ac1c683288207125408185a083871fec17a41038422040c213856c820712642ce8203042608442b683bf0ac2079c0d588d509f60dc427281c302060dd42cc4395877e1ff21b8c105076e0dc21c9c1e710d50c9e0d5846d01aa0e4c193839490570d5c14388a10899152610488130a9211a21dec3dd077918561cc8891054a09cc16e40218042068a307c60f119a1852408c0cd01f1003600680d6893b0254058438b8fca12741c58810903f0e141d2881f1059183e229849b0c1d0e561ca81fc872706ac06a83928f9f12642d140418082035a295c3b7035208141d7810506e110b627b852a872303542378861072613ec1c8832887a309f41e842e985d210b4197440386aa100a173c2e7074e10ca2fdc3530bf514be24c859c889b0d5c29c443386aa14ba1e0c3c1059e1f3a184c44d06110dee222837a87a30f6c2884177822605da1bcc3d1070a10cc1bc440f801e0044415432789f60c9c1c8c391081d14961f1844b06f9147e4148856872711bc28f8525081e20541c981fc8a03035428042c9894a0b223a3c7d30e8e03cc3c348cf8016003c06b47cf84fe0a8a3ccc7990f9e1df4079873c8f33233c3cc80eb0e411876075871e870f0e1c30e48a1882a0cd2275c4d909d50f8629481c6832b0f840ca852d87860fe2216c28d00250ba6174828b065d0ebe0d4820511410dc621684fd09f614b4272837108b2070a189c0bb080d0316062831280870ebc0214897816e225a44fc43f113d23560d588a0919302f446a48bd817a22f244dc28b119121de093887690f702ec04f4117825a045a436c1311135151615b85448fff033c436416f873605ba0b1c14102c514a6064887a87d310dc294417f827a05fa1d2c46f0ffd04ee03a83e881fb04ec07e439d873a0e923fdc26d0ff5010e04b804301bd233e07380e90ea506ce0d988ce829b06540a642b1869a0ac22a5c4430a9506860a281a087d300dc02d83e900b10dce1b9810a8fd301ec15b87e880a301fc02848d780f2211a46ac1bf014112ae25580f691a7020414c888491a3033c07c4041808601041d848cf8362004a16bc2b700f60b5a40cc0c7103114660d581d50a322042449c26f04a50f9e23983e70926104c1d843d3804a224a0bcc3d302f1233624c861085d70bac19748cb841215da173c2e706aa0cba464c00b001e0ba406b833280a300e402848c7892e1672444c0b51111076e06481db01510e860188063009505c6138802c82d3033c03ec07d01f102660b483a102e1025e04c8096918b03dc34784be80a70a6c02948c38066012a1b0c2e5066501761b0805c877b0ef41fc48c181a21fc245fc4b303bb12fc07b41d783ba075c211433185ca0cc2436c277063d1a3e208868e857702ec15d451b860621b2189c3130a3607b219ec47f067921b6065886c9147063c13f82b911220fa4451454386b2150a45ec08f037e027245dc12701f6042245cc2e3062a0bd217dc2fb0d0922de034804e915300ec26d46df915216620b7c3ad02dd07be0f7860c837706ec35b86df0382199a413c0650ca505be0b7866902d9205e20e824105e917761bb85dc84c7205c37c82630e111ace35988270d8521de0e08876916b030c05d8670916701d4451c03700b1221e034888380660122334c36706da220a1a1c343049106ee443866903761982443c1bd037e1ae2359c133025a1aca40bc26904ca1bca367c0fb102d1b1603480710c6d182e305859e8d1f12cc443401f87e6007a2d8c5b10dba04a436745b1826e04b4362430184e20c022d3c36706d216c42d385a5870a0e1c2d2460d86ce0db4451460b86ce0da42cd83810b3118263058609070e1832305c381070a182a344c68f0d1206fc32e48b1856a094a457c36f0d4922b6456845708b21b92456c6e708b61c2a2d3c36706d216b41c085a6872b0e5419348ab856e016a180c36906d60c0412a401f82ea007a149c29304e609221e6c3cd090516c61b383690b5f16a42d8837f0b5d22a62cd837f0b39229e38483f50db92296068802d028a050c0b5481b8826206a451c1430219129e350869b037e197a188c4a706210f261e48372904304fc08f44dd80fe)) (q (ReplayFast.packedGroup 6 0xa8a086c2ad055e1bea084c45f020f115c2cf4005800a19aa066c47f0b4102761b383690c11023643f85a0803f0da41b587e0800b001406686e1026a04c436a81e90d75001608686f3019a1b8405e80050cfa023408386330212027425b801f099201cc26e86d50d8e078c4504109819a1b841b3836d037206fc0de86bb0dd2059c0874107800a19f4046810d0de6033437080bd06ce0db4036801f013a06e40df86bb03d2043c36a86f904c605441f98192803f033437080bd096e098c4034005821a1bcc06686e1017a107c1b48145031a13cc25b812b0902131c00f86bb039206fc45e809d0d22022c00281070212012431981550daa15c408a838103d501261b6836b0651007e08686f30256051406686e1017a05bc32784810822063425b83a3075a0d9c1cd836d06d607a436a801f037202740458001011e004c34880390c6601240a887f30df20fec363818707e605d42b4401f819a07a436a86e1017a0d9c1b687f9021e1b1c37c8151003d05be08686f30256063425b8145019a1b8405e836706da07b436a82310d7611ac348808f013a06e40de87f9021e1ba436386f902a2059c46c8633082205ba118c18d096e033437088bd08d61a420f6c0cd0dc207a435d88bd0d2207960c188d6825701cc038812b0da9063608686f309920634039806709ba1b5432786c7030304f40c08522831b04343798145019a1b8405e8806828b0964133825d09461bd2086c0cd021a107c0e38237028a1a4404780cd0dc204340dc841f039202f404e84b3097e07a436a806f01ed04360a28691011e033437080bd021a027425c84f5046207b20b7c03300d60122086c1450d2203343708231017a104c20e841f08320d9c1b4836d06d606fc0de86bb0dd207a4086810f02ce1b5401586f902a218cc0358883095a129444684ef0de222c441c4145819a1b840b781bf0d7607a40a2416f819a107c0f2863304661aec0e4818d0dd205bc0ac855a831b033420f8233039207940c686a5046a1aec31983ad07361b540b581550ab508ce0c686a503ca18cc11980cd0dc208c405e836706d20db4129810f0df2054434784810ae20e0c2b74253819a107c0e3818d046f08a4352423380d608bc36a41e5883a07920c6c18d00ca193c3f4846b0dee03a433e423182721be20c6c0cd0dc202f40c680f683cb234c17b418d819a1b8405e84c1098613c426f81e50d7607a436a8135031a06e40f6418d819a1b840f486d5026a02f41b3836906da0dac08787f9021a1be40a886c7005622340c686f102ea094c15a864e83cb12fc25988c8828b104c1d1839b0df211841fc85a6819b22bc20882cb019a1b5411686a500de051437c83a307360fe42d3881b03ed054e09b888c828b020403d86330c9e22040188048819b033445784b306ce0db40a286330072058c02886bb0dd2070411b86a50176027404584da828b22bc20881e5028a193c018804902a2050411886ba828b07940a988af028a1aec11b86a501761a3c118c1590fed079603481e482a706e430686bb03821fda066c1530d4a22bc2088691019a18cc11882370da908c603588811105054e34880cd0c6622bc20880bb110e054c44082310dd10336348860f046e1b5406688db02a7023c45784b3013a06e40e0860d0d75033606682cb010222bc26380bf016a1bd433e82770fe2206436381430d7608cc374815310ed08c611886d48c1f1a94348860f01c6193a307c6a50d220b2c45580e50ded0b2e45784c711aa1b1c26e822b0daa04a411686a5017620d40b981750c9e22cc165822d11aa1b1c11586d50252098c31988810c1d0b2e11586d511aa1b1c45784c709ba04a411686a501761bcc131883502ea193c0b983f5094a143442082a9059520d637983f504c620d246dc2330dd122061b3836d02a2055444086ba8fef08c43744145828a22bc208836706da1834085816303720544319868f110602d4348846b0cf91376379836706da01cc033806d0daa193c31987f702c6137437486bb02a221da457c8af11ab076441048af8d8e22bc33e80b511aa2374240822b11b61b5246ec67d06d20dac12c82630df20984378825305660ad437b80f30c9d22be457822b0da922be45788db80de236a457c6c7025222bc24080bb11b708b435248d5802e04a446a86d491b304b424048d5897e03dc0f2c2370d49045633581cd11421b1c20f836903ca04540f481130d760724466c1bf0ae104ae11786a4822b07940f48115039e19f409588af89de1be2095c1e503d208bc35288cd0cd61aec0df80bd0256201c27981ed915e07b2466c06500d2193c3198829830600dc030805887030e0437c44ef84b220a413084a3860a1bc20f4c41f02c2071c33441158cd602f409586bb01f606fc08a84a309de07a226ec03709b922be22c86f88fef00dc3fb464b80ca01bc32548ad81ce190a454c0e101c61902450c36906da04f408f469d8d3a1a9a43ec41d05e509ae43e826b04d21c0a43ec87d0e150a4e1b3836b05251a7634e83770d6120a6132826b0de920861b4836d104110b641486b0876f0edc21683ae82830d9c1b6814086870eac1b3839b06d60d0c15182489123189c34f81550d3521ae209846090c30a5c124430586d20dac182825483c70da41b6817f03c520a6457869a82c30d9c1b6816102830504085482384ea) (q (ReplayFast.packedGroup 6 0xbc40c9828f00060e8445b815102821acc0c0864680a302ec255404d80d20aec43788c2802b0134028836d06ce058c0028145003a0bc40c9828f0006107420f80c300e2013c382866f0d7e1a5401b818102ca0aec26d86cb0dc612e425d809b037e140c065833b06421c1c3848303002a073405740c3809a014400181070cba030c1b6836702c6001400e81070cc20514337804d00a20bc40c9828f04ea000c20e841f006e06040b284db0cc6199c04d812701820c14336825d0591041e03f8107009a014403f836d06ce058c0028145003a09d400181a10212042c071867506da0d9c0b18005003a01fc13a81a1009a014434481450d2a107c0e483a307560da40658305005a0af409e868b0d261a6415585dc8217000c05d8005003a09d432686430ca6191c3208131060a194412e808e8213000c05188a91159013603f8005003a09d40d08005000601fc0a2804d009e041e01b805583060162026c04d000602ec1b6836702c606ec45f80a0809b001400e807f028a09d4001866f00e201340658305034200b43368667024a0974029c0c1080d01360018005028a19bc038836d06ce058c330865b009a078c0dd8667114204c433181cf10090136002801d00fe09d40d0401d86ce0da41b6805500a6049400e870b020e04dc09686d90d9a058c4108109023900760298055003a23541b3836d0b62058c359401d80a6007409680550006013446a805482130d9c1b6810b02c207bc0a685a6809b01342d8867901c21a2c07381e50c91013600d8017024a0d9c1b682330cc618ac359860d021606e40a888c4803b014c00d8017024a0154001836706da19cc084860d021606e40a8801d118a18f200ec00310fa0154029800502120d9c1b6836b0536058c12485b104da208400e81df0099042646a86b2820f1c2c09986c080a7014c3388003116a001443e82930e0601c4135808f0d2e041c08a8638820f014c001800510fa0a4c13588b50ce21c0c0388055090212cc44b887b0d06022c0ed40c381c618fa029c00510fa0a4c001805310fa0014149826b0006030c25284c101ee000a029c061009e1b1401b805280ab001443e829304d6000c1b3836b00aa043408481070e161c2431e8071053619cc124826d0622120402684b300920aec34c408f811e0b02086c10d026e04e409986d103d21ada086c6e7026a04c436e81e90d8504260018069000a21f4149826b02120c4c339410988261194305410788261194002887d05260e8c1cd83f70b4d02ce1b38369059e1b7a03ec1d9023d01ce03780690c59015606180c10dc9013e0388826809b1c2c17d8700806b1a14130867e800700d4002841d00aa191403982730526051403d800305e601343588413075a0e6c452807c809b1ac4209836706da042c0a1807c800701cc358827300f60514209841f0d360424001889102ca1a8423084a7039211642b940038cbe0d9c1b58249051e189c05984b7095e1324027804d00d6000c34f886d02ca1a82059c65f075a0e6c1b48889119219dc3508305019622943f8869d0ac501ce354841307460eac1cd836d06d61ac408483f707de09d4178865f03260a8c03a80370026022c039869f02ca01f6350846108b2167a039c28f0d521ac4134836900e60b3428684b5013e222405980bd0cee00b43508305027e1a742d64055800a01f402a40c787de229a05fc22d08c1029e15a87fa80fb01f4178816680ab015403b88331022139202ac6591066041c32a4035800a05bc0c6800503fe0da415487fb021a04ac20e807d05e6104c1b3836b100221441248449067e0d6c1af830d0452031c07c8061010600d410d883a806b0db41b3839b075a05b4085836905521fec20e8413061a015441b80a7023e02fc15586950d961b5c3768637006a04a40ab823182ea101205fc6350dfa19b436486bd04621bac13380bf03820564367407d86ce0dac13a807d049107fe11a8004831b0da415487fb06ce0dac35382ab055e1aa43578273052605141248627051e0e8425684b50756107432f82f3111219dc181851b06660d6a0b7c00502de063435381ff06ce0dac136824906d208f43fd805507460eac20e82bf06020c1c33b8449051e189c1d084ad0a5a197a0ffc36706d61a9c1368249051e0da43fd8293028a0acc35686270d5e0e8407880f309621a1c33b850301220ba40ff833d0d4506360028235000a01541d183ab04960af438083a306ce0e6c1b4818c84970e8c1d5841d06ce0e6c1b4836b0ff609b411e82bf04920d64180844906860fdc419838e846301541d183ab083a0d9c1b4836b0df61fec136823d057e09241808307051e1a043378449111218dc25b84af074105be02a800507460eac1b3839b06d2092c0b78231046a0af4384818d8b1206342c34237816a145a11ac29302cd08c61b3836b0d5209cc0a282490c4e0a3c0188063009612b425a85050d62098432f88890cee08c435080bd02721292118c2310467077c41042318d620984125869d049e0be429441ed841211a20f5c5d50bbe08242da4193883a0d9c1b58823049106361bf83f70b1505be1d5824b0746015416282bd0b09059e04288d110f905161b3836b04e62182095c70705561bfa08ac36706d600e414d884f00a50126048804880fb0eac1cd82f1019e01f2084c6b10d56104c084407d80fa) (ReplayFast.packedGroup 6 0xecc3f78125035208140a483af09fa134c2cc8363076e01340ad810b088a0fb41ea85ac827f035419240fb81f615b209cc3cb0af903fe07f810e809b081402640dd9092037209bc7ed0ac104d61a785fa81f707cc07d41338afa0b1c2c241318356052429a412d82b204ae1b785be804b009401581a281b7111c06d412982520fd41f887c282531ec41f787b4824f10ec0e8412590160efc024882503e2088a007c00f002206da024c80b044e012208fc2250f5500fe08983d7029606ac01f8534823b086c2d140298052213208dc38d05e5046608c81c50362046a08cc1ad0389045e2228460822b1114418410d87aa10da085c46d0a2104262218462820f00e406b410586a602942a683530aa103ee41787ea819f107420a841b0939023e067808e818f0b1406340c3877207b2059c34b100502be1ab8202814f0e9c30a40438756010a04fc0e30e4d0276181885281370a94151827300f60b72048c1ad08a21002047c801063d01f60d0846080e7015c052872480df0d2c1e8406185c20c9a02ac49b0b3d014e1c881d309f50146221804f844a1182026c10509c613dc1d74049877e0f7c1fc403787ba0dea01ac1f308c100be1b1853e803b03c4076878480331d14077871c802f105417b40158002090400e4005902e0002001c00500d2000c31186c500ca187c00a80e10c4900563f480e90c75000e034800500ca187c2358069000a000c032861f0d8a18940c1854501ca18ea002c005000620a4027400586da000c1b4817f00ca001400b8655002a194400080030cb20db41b381630c8e0dbc20983690c920ddc00c845f0c2d006622b8658802f019400280150ca20004001865906da0d9c0b1864706de01841b48277002e1904017864906ee06840f1864d039e17ca00bc2770002019400280150ca208ec001865906da0d9c0b1864706de006403080cb034200b4326813d0c920ddc00b85070485005e07d8019002e132c25484d1023222ec0f38388805f22840d081e2802b01940028015056600bc000826f0482107418282f4805f195c0748640803b107417b401b887606ac0fe401586d20dac4494005806e000c0308054800701bc039864b00e21b5c00180e900b60adc36d40038cf60124455868d01ca1b6a000c003002a02ec0008005003a0bc40c9828f00360514039804d00a200d425f84c1005e18b40a98634806b000c002801b028a0004039803480a3013400d8005003a0bc40c983690ff608f416783150b4d01360018005003a0bc400d8145000201cc00a80bb03260a3c31e81dd005f104425984eb0095006e0008005003a0bc40c983ab07360a8c017805100361c2436e808f026a1b9a00dc0510002006c0298139026e1b4200dc00506d209a4130804d0df6130400d87fa80a700bc00a8313000501461d1839b00020fec0178005003a0bc40c983ab05460144029807d0b4e023e048825d011d01f6000836906da049403e85b0811f000c00a80bb011e08dc34c80490d090246002801d04ea000c3808301060a030a029c05107460e6c00083fb0b4e1c22028c02f002a0004002801d00060da418a823d00a21b5c38486fb026e0984189405187360e8c00083fb018e1672026c02f000600d600a80bb01ed00be000800300e201bc36b401b896a0e6c002801d05e2064c1d582a30006005405d83a306020afc01b84db0116027a00ac005003a0da400a823d062a0bc42cf87fb0002064c1d1839b0ce60ff404e4015800a00741788193051e000c000866500de19b400a866f04ba00bc16684e1098a143c266839b07560a8c07b801b016e064432d81730092197407188b30c7d00be00083f50cc9005633980010cca0e8c1d68369005e199c46a80150cc601ec1bb81870c7e05d42e6402f84c200043328137000601bc02940158002001400e8665028a188413a83ad07360da406887f10cc60ddc00a863f061622940a1866102aa158a00ac005003a09d406887f10cc6188417880010cca064c14783a102ea12b4267802d022e050c07d86608003001400e82f1032609d41d5839b002a0a8c04380010ce600bc3368035027204b433388c10cc500be00a8005003a00041cd82f103260eac151800306d2029c01780e70c7d00d60018001006a199c06080150c4201a43398261080d00d600a8005003a09d41cd82f103260eac151808703410006002801d07360bc40c983ab002a0a8c001841f06d2000403480650c7a187c053818102ca18d431581e9039218bc1bb88cd0c5100060008051000500be002801d04ea0e6c17881930756005415183690ff608f418282cf062a169c34240018736001400e82f103260eac00a82a306d2041c05780010c6a02cc3fd4001820e02bc04d80030176001400e827507360bc40c983ab002a0a8c147804d0742012c0178001058204240748035060a136c0488692806b0da401a80a70c81042600e800506d2042c05381090d25042e32883010cad04261b480a70fd21bfa083c005003a0e6c178819307560054151828f000618f402683a10d3219643f4846b01871c340748684815f000c05d839b000a00741788193075600541518087051e09d4130809b09020b0425980010142012c0dc86690c520684464862e81370e6c002801d05e2064c1d580150546021c13a8139026604b404d862f118218aa04dc005003a)))) (q (q (ReplayFast.packedGroup 6 0x8e011888f00e500ee239821f01b900d61d1888b009900ae01287df0746110c239802b007600d41768145084500ee012802b08861f7c1d18473012e00d417684230402035c10f8006806b1f7c1d382db107d00ae01287df00560bb41d38335009500ae01287df0732120c198853b07d60b54046821b0266042c3e04025807600d410d802b08e60104247821f01b220ec19682fd078a0bdc08d80248083054c01dc02b0076110c1f58040809b108c17680648083124410d80d910760cb41ab801505ee0b5414a804080870804083403b8886118401d802b08e6086c11580c7012e041a01dc101088600ac239846103e207cc01d832d06560bdc00a888b012e086c421403b888611840fa802b08e60d6c1f2821b045600ec0638165011100ee230804301a205c415e81e50076031c04b404b81f60d12018c5e700ae1722015c031005600d62a08152806300ac404835b00620b4418d848f03ee1182018c48f005620241ad8083043e214c01a821b04420c6c24788090a82027c018807d021604a2018c21b04420c6c13f83e5101211cc0a68085083e001c02683b1078e03fc018805900f2019a018c21b051e018c053822b00da042c03480a1096e12cc25784bf01ee1c4c018804a814f08e404481f6813f09fc1f28473042a0f3c04288b302be04e41d84085879e059c17882a08107123c05f4073854e029a032c399084d01760b0805d01c6054202ec73501c21c92017c02f00c9014602a85f0805f0fc4076879e80570fac042802f00520f4c015805100ba20ac1a2821f0fda214c03382210345017601783d307d600a40998221043e01740394051811e00be042805107d60c74110802f068a0d5c16a80830266027c09f821f00e7214c039409f847214a4033408387d60b5411080f9010601dc06380ab0266087c039c5850ace15d4039858c810b0214028848702a50216028848707d6110c18d831d044202141ab8361101e0b54099828d0196017c05f809f02c203343cd80e10f710216221808d010a207402882390a5202d40924085845e023410f80f910ea021403b814f07ea1f043ce80ed0eb1053e3a5879101da1eca080c443017d02d616b809e80fb01fc03e4067829e04a407080b507ea019a05ac14f016a0fc40804051844e01420acc21f10a501460ac811f07d601440148129041e042a014c27700520c7a0acc05102a701542d0412582ea05ba038c071030e04940ac815282eb0fd40ba418d84ee0b7a080c1010251061e1fa807083031d241f8875a82eb0fbc3eb416f8faa0fc43ed415981c603841fa8724824b0fd40b04071824a01c40ac80ed0e7505863c0874101da1ea2080c0e10f3d027e0c08101013e1d0a063c8a7018e0fc436b414f8fa205820a6c16f05da0bc40a68422807b0f9423980bd007a01641cf800b05720cbc0ba40e9829e03a43954045850601120b7c01502dd0236046859283070cac1a240ef8f0e1f4c07787ae81d303a43af418182021dd2065c0cb015500ae015889482ff08f400b417587ca22744334139860204e2055c4730156214c2278094816f0fac0ba406d816e01b2020c473012e01020bac5a50b5d05ce138825682df222c14f4167879e0a8a032c7b100ca1d22012c2ef004a092205cc61b070e1862036c06d0ec602e43b44165812e00ea072c16501c203943d041658ef203a43e240bd831e09c405e412d885a22442df40998002026431686d30dba04b435a402586d6103a010c02500420c7a0abc14f0e71028644480a0817b0f9415f818f050a0952050c0bd014102de05d80b6817b02f43c481c10f2d02f60de81bf0f1502d63e387b101c21e3a038c12501c20562034c06902ad01b605e80bb016a1df2034c06901c6038438b40698ec603b438d406787de1e52032c0ed0f1d018e032806300da019c38740638e2a018c3a0406580d201c403287108183039c074874c816f030405b876482c7007409241618f8e0fbc3e5415b8e761dec07987c882b31dec071871e82af1c643b380e70ec1054e39a815181ce1dca095c1550255053e07580e70f41020604082de829b0e6c1d582a0820b10e4082414784f6140200ec019003a038407287288033051c00e8018828f1cb43b580f30f5900c601980310e59051620b80348037035400d414181f6167a06fc2e50682037a09fc1830a6d04e61d583a3057904d62f7802783ce167a00ec0e3003900860138020824b1cbc3d180e70ed9001e004800681f71504017820f03e203ec1a082e5024a0f1444d813508ce0c6c24a413588ba0bca07dc02f00a203ea080c0a30e860384073873681f700bc10780d901f60d740808135021607c407d802f0eee08944298466826b03ec0f88575014a1632092c7fd07360d041e28541005e08441078527001e04944188248824b0b9417b411f86821ff41cf836081bb025c06e410b8aee03542c94101826a17fc1a5860481f7047c017404d8202053c003c007036d00be24383410b2604dc0268363090a00bc10c811d02720ecc243833701f6159c13d83d9028e042c2908557069a0c8a07dc02f069e0472026c7ef0b3100be3f7802f0af200bc0928137027209ec07d84850732121c19b87ef075e13fc24f85ab0fbe0d1c09f402f824a04dc23680fb0aee06a41d7804d09f610bc2218447005e0b842c84125826e15dc07d8139090a) (ReplayFast.packedGroup 6 0x116c3f2875503f6214c026406b8552015c12685370eba05cc3ab4059843e001c2f84049843e014201dc443002e118a01ac443002500ce09e80588027151c422819e8013111c019400780920aa401d806b10960d6c225821f043611c4172811f068213e44678009006a0bf4003801280931614035844b089a04dc10f81410aea00ec2c6806b0442159c0348049086a06ac42583470b260b8405984550721012628987e50262164a01dc21b0aee150c2c280490b3a01c406a82210ace052c10f8575074a00ec27e407180d60f8c219859280d701ac2cd406d84fa164a035c06b043e15d2035c06b0442159a035c06b00d203ec2cf811302960f5c0d5806d103e0de41c28533113e1284076817a80db0124109406b887e0d94034846f009203ec0a482210ace0f5c089854100da0eec2cf806b00e20e5c13d82790b2a037c2c5407183561284276881502f6075407683a480d7044c035406d822615fc2c0806b86f2062c0bb4069843615da02dc14b087a044c28c405981fa0462027c0eb00b500fe0f282388077015c26c850b05620fd40bc4039886a0e4a005c82b0a86212c110821b108e002c12a80ae8017233c00540018002024201ac001012d00ce00084008057000404a40258002149a010c00105c611dc3d580db01920082008c057029603d2005c00b00220a2c23a401f80761574103855a802b126c2cb400580b20f82001c0390b3d00061cd8003090a000c000841f00560014012803e8007089c000c00308260e8c1cd84930002121400f400187360e8c1fc80030826124c00080330fda218c10785a7002900ce1cd83a3003f0fe400f401586ce00542cc85610ada14ac2bb401580020d9c2d48565006a15ca001c003002a107c019803f838e07a40dd856c8067000c0198005004b021c0124033802a0e6c242802b80020e8c1cd83f702a61672012c2770341005611380038736005400182290909000e00a800507460e6c1fc80010fda0c041b3839b06da169c01586730dba1ac405d8863021e1b0c0978002803f00041c7401580020e8c1cd815307f21672001c003080d0006435822d082611841158015009e08e402783ad07360004038829902da107c1b38069090a026403681cb007d000600a800508261184038827711aa0e6c1d183f9009e1214000824107560eb41b4836b05aa0094040816d00d222e4197801f0056060c019404f8826013a019c6b3000209041d183ad06ce0e6c035816b07f204b401288370116156431086610cba1994331863f00660554118407187460e6c1fb80c70b3901b600083670c621ae409586ee80d7000c34f806b0c4d01a6000824107360db40a1837280a301442f7402f805e01a439e80ed0ef901a607180e10e41019e22c87be80cb0f0c3e6402d86320c5c016406385c6070c184405f843a159a006c00d0a11007e1d1801f058501760ce804a80b71cfc07887a680b3024c0f080b0809b038c0708722807f00fc2d0404b8b42010e46585608083168446385a2807f15b41058560807b00fc01e820b0b7900fe2f185d7041216e201ec5c3040a17d201dc209041615aa01cc575020615da01ac3b70af500be3b7873101ce1e92015c00104ca096c380402980ae00fa006c7e710e10026004800c804b01ec0c640238b460d3c2c9401982420062010c1b5015100762d184970b41006607e81230362071200bc159003a00940108023002e00a414c829d052200bc459801904360cfc06c4017803a008c03f8025109600a401580170a7100ae010802b004a212c0148023027e00ea014c02b003a008c010802507d600a403f802507d604fc01a8885003100a629c8413109600a4110803c805f05f41f3402b88862074011c021003a0fac0118039005e0094239802b00b604ec03a88b30a7206142098899110a019a015c025005500e6012801d004211cc00a885f0055005e01c8297002d00e60bf88a2805f0a640144023804a14ec00e84430fbe0e8c23983eb004600e401782ed012e010c211403985320b52017c0250a76007402d802100e1008e01287df074e14ec00e805b00420fac10d802300e209dc3c140238072036417580d6804305a400ec025003a214c22784930746032a00ec0250442007442580210a82091c011804107a6211c02a80b9005d01060118021003a0094425803b848e02dc0224023804200941408221003a212c3ff803b10e6086c11780d9004500860ac801d07d600a4012884b003a0884010853908260fac01ec3d3007900ee1f287ff017a01dc02c800b05122192010c01d0076010402583eb004a04fc110884b00420bc43f683c900aa02e4022404b87d600ec110801d00420f340a94041845e00ee01d8025003a0fac014806704360102015c02b07e201160748746808303643ee815280770074047403584ee0b62017c0e501dd008e0948023005e0602015c15b018218743c9402387de0fd43ec879501e61d3a00cc01900ba0fbc072401d804a1f7c425853b02e6110c23983eb063a00ac1408035003a06bc06c802308420e9c1d4839900820bc4150823f061600ea020c3a707520e64152809b048a00ee02281b2803b00943ef802b08e6110c01a828107460074100803a803b009429d87df005611cc221803508420c741d187e3043620f40eb822d045602b4003805f003a00640b183f102ad)) (q (ReplayFast.packedGroup 5 0x4e26b852e802300441ca859c8023167c00387ce80170c5400b4005805a01a41158221000a110c07d87ab0a8e211400981090a7a0c3c00b800b0a7611341a380110b8217f440984fb0a2a02cc30140118356171430085d10c0e04c422080a505c2014a005c0fb031218442e785f90b8208242a44005800e168402a8015043e002c00282e7019e214c1794005843601a401680050016004419b801f004e14742128572804f086c008801f0bc206742ad401f866e028c034802d035610ac1c584e70072167a008c59d033a007a005c015005a01a411582270442087c10d822f0016212c25e803f006a100c2ce400b800a005401680690456089c110821f043608bc0c4835506ae14dc0058011040e1782008c065026a00aa005c3470312067400580d300220194013802b8bb615242e3401188f2081c104803103d600442db400b88f200bc01e802b014a002c2a485ca80571dc4026877e801717640f385f6800b08841178227045600540058537043e11cc019849107c612342cf803b000a00ac031403b8f3211640224033844208bc113822b002a002c10f8033005a01a410d8433006b06ac2b3814b006a07e4021819d0b3900d60c484fd09f6136427488570b062174292858880170f941ab800a802b01a401d80350412011c00a8594808f06742af40358436042c01a403b80d200b4110803b008e01240d5859f00aa10d421285fd00de173a024c1890a8601542fc84090b9d011e01d802d00d2088423f847b08fa011c2a1859f00aa17e421a85cf04fa102c193404780d200b423f847b008e00ec23c81530b1d011e2208060807711e410d805d00d2035401ac22b044e087c117859f006a20fc3d387b70e66013c22d80e70f7a1eec04e8770806b079403387b68063081c10485b2805b00b4018805900d2088410f8189006a06742f5859f0b9216ec06a8425029608241dc81fb081213f440a85e709a6153c0ae80c3008e0cdc19c83c10bc900d6016805908f20122015c02b0fe900b6018805900d208ac110821f006a17bc0c485eb0b9200ec10382090ba616ec309819b033200b400b403b8812179c2a1803a80630164034822b0442087c03880310a9614ec2f780730f56005a018c07100b211e411582270442087c117803f00a2212c29b85ed0b92167c2f485e700620d443a9845b00d500fe1f2800b90560a1c01f82bf0586021c137800a80a3100c028407180b211e40348221043e0d541ab80710bde005c02880738312184c2e485e70a3e174a038c48f0456004c0ce822106ae14dc1aa805900d208ac113821f045e06242e4859f0b76179c01883db041221e439f875109aa) (q (ReplayFast.packedGroup 4 0x15d4005857703560f7c001814b0002166c425844b068e00141de8599085200342c6844107a2164c226858507b6015c1a4811106f9003600180010b3600242d18005077a16641da8363001615dc1ef8543086601b42c24001801615dc00485a3043e15d41ef8001001a16342a184330b0a00a42c9400d87be016c1b8804a80170474004c4890002168c1ba859f0012163442c859e8013168c1a982f900020104004857703e215d40d5801b001a164c2b381970016111408a8037022e00941ff81f303ee003c16982508017000c2cd8195021a15842a987e5102500262d1801100120d1c1a980210b19002610b857508760e7422982190ace0f640058871001a155c2aa840d034a069c2988515001200942b6858d088a07cc10680a5020a0bfc2cd801907c21e3412f83e9018900462d182170aea008c42d856d034e21a4006c43b001621c42aa84e9101a049c42a858c80170444089848b0b35001e00380010039001e003800b0886117a003c00102a5000e2d0800181f6001c2cf85a3002603ec3f6856100021634008859305c215042be80070046168c2cf8577000615b424c882d0b39000e0a48205028d00060038001068e1f740114001802a15dc07d87ed0ac211c400385a3000600042b682050b3e10c4006805e802b03ec00385a30b3e) (ReplayFast.packedGroup 0 0x80070b39000600180010acd000e00482210b45000600485a3043e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13198 : (runProg 6 (evenMask 217) (s13198,get4 s13198 0) p13198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h14 h48 h64 h74 h78 h79 h95 h96 h106 h112 h116 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4021 u14 14) u48 48) u78 78) u112 112)
  have u66 := (R (R (R (R Z4022 u14 14) u48 48) u78 78) u112 112)
  have u3 := (R (R (R (R Z4023 u14 14) u48 48) u78 78) u112 112)
  have u67 := (R (R (R (R Z4024 u14 14) u48 48) u78 78) u112 112)
  have u15 := (R (R (R (R (R Z4744 u14 14) u48 48) u78 78) u79 79) u112 112)
  have good : Claims4 f s13198 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u95 Z1485 95),(R (R Z2911 u116 116) u128 128),Z5812⟩,⟨(R u68 Z373 68),(R u117 Z1905 117),Z3183,Z6210⟩,⟨(R u65 Z854 65),Z2220,Z3596,(R Z6646 u116 116)⟩,⟨Z1161,Z2668,(R (R Z4846 u14 14) u78 78),Z7196⟩⟩,⟨⟨(R u68 Z168 68),(R u96 (R u95 Z1588 95) 96),(R u121 Z2944 121),(R Z5958 u74 74)⟩,⟨(R (R (R Z466 u2 2) u14 14) u42 42),Z1973,Z3339,Z6306⟩,⟨(R Z968 u67 67),Z2299,Z3738,Z6906⟩,⟨(R u96 Z1228 96),(R u117 Z2741 117),(R (R (R (R Z4887 u14 14) u48 48) u78 78) u112 112),(R Z7290 u116 116)⟩⟩,⟨⟨(R u65 Z218 65),Z1712,(R u57 Z3015 57),Z6034⟩,⟨(R u4 Z563 4),Z2028,Z3471,Z6382⟩,⟨(R u68 Z1008 68),(R u106 Z2380 106),Z3854,Z6940⟩,⟨Z1305,(R u117 Z2782 117),(R (R Z5174 u48 48) u112 112),Z7384⟩⟩,⟨⟨Z334,(R u4 Z1828 4),(R (R (R Z3100 u116 116) u122 122) u128 128),(R Z6114 u74 74)⟩,⟨(R u15 Z706 15),(R u57 Z2095 57),Z3550,Z6502⟩,⟨Z1113,(R (R Z2452 u79 79) u112 112),(R (R (R (R Z4761 u14 14) u48 48) u78 78) u112 112),(R Z7037 u74 74)⟩,⟨(R u95 Z1379 95),(R u117 Z2836 117),(R (R Z5399 u48 48) u112 112),(R u95 Z1379 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1509,(R u57 Z2921 57),(R (R Z5838 u48 48) u112 112)⟩,⟨Z384,(R u117 Z1913 117),Z3211,Z6238⟩,⟨(R Z888 u2 2),Z2236,Z3645,(R Z6666 u116 116)⟩,⟨Z1182,Z2690,(R (R Z4854 u14 14) u78 78),Z7204⟩⟩,⟨⟨(R u68 Z172 68),(R u96 (R u95 Z1635 95) 96),(R u57 Z2951 57),Z5974⟩,⟨(R (R Z540 u67 67) u79 79),Z1977,Z3357,Z6326⟩,⟨(R u4 Z976 4),Z2321,Z3756,Z6914⟩,⟨(R u57 Z1242 57),(R u117 Z2745 117),(R (R Z4891 u14 14) u78 78),Z7301⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),(R Z1761 u66 66),(R u121 Z3029 121),Z6050⟩,⟨(R u68 Z580 68),(R Z2052 u48 48),Z3493,Z6422⟩,⟨(R u53 Z1032 53),Z2413,Z3873,Z6976⟩,⟨(R (R Z1338 u74 74) u122 122),(R u117 Z2786 117),(R (R Z5215 u48 48) u112 112),Z7431⟩⟩,⟨⟨(R u4 Z345 4),(R u4 Z1837 4),(R u57 (R u53 Z3110 53) 57),(R Z6130 u74 74)⟩,⟨(R u15 Z712 15),(R u121 Z2126 121),Z3575,Z6538⟩,⟨Z1123,(R u121 (R u117 Z2544 117) 121),(R (R Z4780 u14 14) u78 78),(R Z7071 u74 74)⟩,⟨(R Z1415 u32 32),(R u117 Z2848 117),(R (R Z5474 u48 48) u112 112),(R Z1415 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z1539 96),(R u121 Z2935 121),(R (R Z5848 u48 48) u112 112)⟩,⟨(R u65 Z424 65),Z1959,(R u95 Z3257 95),Z6262⟩,⟨Z917,(R (R Z2264 u42 42) u48 48),Z3696,Z6725⟩,⟨(R Z1207 u32 32),(R u53 Z2731 53),(R (R Z4875 u14 14) u78 78),Z7234⟩⟩,⟨⟨(R u1 Z176 1),(R u96 Z1643 96),(R u57 Z3000 57),Z5990⟩,⟨(R (R Z545 u67 67) u79 79),Z2001,Z3380,(R Z6342 u116 116)⟩,⟨(R u4 Z984 4),Z2344,Z3789,Z6921⟩,⟨(R u121 Z1270 121),(R u117 Z2752 117),(R (R Z4898 u14 14) u78 78),Z7337⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R Z1813 u67 67),(R u121 Z3041 121),Z6074⟩,⟨(R u68 Z592 68),Z2060,Z3505,Z6450⟩,⟨Z1076,(R u15 Z2419 15),Z3881,Z6982⟩,⟨(R Z1363 u31 31),(R u53 Z2807 53),Z5308,(R Z7477 u116 116)⟩⟩,⟨⟨(R u4 Z352 4),(R u68 Z1853 68),(R u121 (R u117 Z3136 117) 121),(R Z6150 u74 74)⟩,⟨(R u15 Z720 15),(R u106 Z2173 106),Z3583,Z6602⟩,⟨Z1128,Z2582,(R (R Z4794 u14 14) u78 78),Z7178⟩,⟨(R u96 Z1427 96),(R u64 Z2877 64),(R (R Z5492 u48 48) u112 112),(R u96 Z1427 96)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u96 (R u95 Z1581 95) 96),(R u121 Z2939 121),Z5855⟩,⟨(R u65 Z431 65),Z1965,(R u64 Z3269 64),(R Z6286 u116 116)⟩,⟨(R Z941 u3 3),Z2278,Z3729,(R Z6885 u74 74)⟩,⟨(R u96 Z1219 96),(R u117 Z2737 117),(R (R (R (R Z4883 u14 14) u48 48) u78 78) u112 112),Z7245⟩⟩,⟨⟨(R u65 Z206 65),(R (R u96 Z1658 96) u128 128),(R u57 Z3011 57),Z6010⟩,⟨(R u4 Z554 4),Z2024,Z3418,Z6362⟩,⟨(R u4 Z990 4),Z2356,Z3809,(R Z6930 u116 116)⟩,⟨Z1288,(R u53 Z2762 53),(R (R Z5081 u48 48) u112 112),Z7356⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),Z1818,(R u64 Z3070 64),(R Z6094 u116 116)⟩,⟨(R (R Z648 u78 78) u79 79),Z2079,Z3540,Z6474⟩,⟨Z1093,Z2444,Z3886,Z7023⟩,⟨(R u95 Z1372 95),(R u53 Z2821 53),Z5364,(R Z7685 u116 116)⟩⟩,⟨⟨(R u68 Z366 68),(R u53 Z1874 53),Z3158,Z6182⟩,⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z2189,Z3591,(R Z6622 u116 116)⟩,⟨(R Z1153 u31 31),Z2635,(R (R Z4820 u14 14) u78 78),(R Z7186 u116 116)⟩,⟨(R Z1469 u31 31),(R (R Z2907 u116 116) u128 128),(R (R Z5734 u48 48) u112 112),(R Z1469 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z1500,(R u57 Z2914 57),(R (R Z5819 u48 48) u112 112)⟩,⟨(R u68 Z377 68),(R u117 Z1907 117),(R (R Z3205 u122 122) u128 128),Z6214⟩,⟨Z864,Z2222,Z3613,Z6654⟩,⟨(R u95 Z1163 95),Z2669,(R (R Z4850 u14 14) u78 78),Z7198⟩⟩,⟨⟨(R u68 Z169 68),(R u95 (R Z1605 u79 79) 95),(R (R u121 Z2945 121) u122 122),Z5962⟩,⟨Z493,Z1974,Z3352,Z6310⟩,⟨(R Z969 u67 67),Z2316,Z3739,Z6907⟩,⟨Z1231,(R u117 Z2742 117),(R (R (R (R Z4888 u14 14) u48 48) u78 78) u112 112),Z7295⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z1736 u2 2) u42 42),(R u121 Z3026 121),Z6038⟩,⟨(R u4 Z564 4),Z2029,Z3472,(R Z6394 u116 116)⟩,⟨(R u68 Z1010 68),(R u106 Z2391 106),Z3861,Z6942⟩,⟨Z1310,(R u117 Z2783 117),(R (R Z5176 u48 48) u112 112),(R Z7386 u116 116)⟩⟩,⟨⟨(R u4 Z335 4),(R u4 Z1831 4),(R (R Z3101 u122 122) u128 128),(R Z6118 u74 74)⟩,⟨(R u15 Z707 15),(R u121 (R u106 Z2112 106) 121),Z3563,Z6510⟩,⟨Z1114,(R u57 (R u53 Z2512 53) 57),(R (R Z4763 u14 14) u78 78),(R Z7038 u74 74)⟩,⟨Z1391,(R u117 Z2843 117),(R (R Z5401 u48 48) u112 112),Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1518,(R u57 Z2926 57),(R (R Z5839 u48 48) u112 112)⟩,⟨Z387,(R u117 Z1914 117),(R Z3237 u31 31),Z6242⟩,⟨(R Z913 u66 66),Z2238,Z3684,(R Z6682 u116 116)⟩,⟨Z1186,(R u53 Z2725 53),(R (R Z4855 u14 14) u78 78),Z7205⟩⟩,⟨⟨(R u68 Z173 68),(R u96 (R u95 Z1637 95) 96),(R u57 Z2953 57),Z5978⟩,⟨(R (R Z541 u67 67) u79 79),Z1984,Z3373,Z6330⟩,⟨(R u4 Z978 4),Z2325,Z3775,(R Z6915 u116 116)⟩,⟨(R u57 Z1248 57),(R u117 Z2747 117),(R (R Z4893 u14 14) u78 78),Z7303⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),Z1765,(R u121 Z3036 121),Z6054⟩,⟨(R u68 Z581 68),(R Z2055 u48 48),Z3495,Z6426⟩,⟨(R u53 Z1038 53),(R u15 Z2414 15),Z3874,Z6978⟩,⟨(R (R Z1339 u74 74) u122 122),(R u117 Z2787 117),(R (R Z5278 u48 48) u112 112),(R Z7432 u116 116)⟩⟩,⟨⟨(R u4 Z346 4),(R u4 Z1838 4),(R u57 (R u53 Z3116 53) 57),(R Z6138 u74 74)⟩,⟨(R u15 Z714 15),(R u121 Z2128 121),Z3577,Z6542⟩,⟨Z1125,(R u121 (R u117 Z2550 117) 121),(R (R Z4785 u14 14) u78 78),Z7173⟩,⟨Z1418,Z2859,(R (R Z5481 u48 48) u112 112),Z1418⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u96 Z1541 96),(R u121 Z2936 121),(R (R Z5849 u48 48) u112 112)⟩,⟨(R u65 Z427 65),Z1961,(R Z3258 u128 128),Z6266⟩,⟨Z935,(R (R Z2268 u42 42) u48 48),Z3718,Z6764⟩,⟨(R Z1208 u32 32),(R u53 Z2732 53),(R (R (R (R Z4876 u14 14) u48 48) u78 78) u112 112),Z7235⟩⟩,⟨⟨(R u1 Z180 1),(R u96 Z1644 96),(R u57 Z3001 57),Z5998⟩,⟨Z546,Z2008,Z3413,Z6350⟩,⟨(R u4 Z986 4),Z2346,Z3792,Z6922⟩,⟨(R u121 Z1271 121),Z2753,Z5057,Z7339⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z1814 u67 67),Z3052,Z6078⟩,⟨Z599,Z2066,Z3531,Z6454⟩,⟨Z1087,(R u15 Z2420 15),Z3882,Z6989⟩,⟨(R Z1364 u31 31),(R u53 Z2810 53),(R (R Z5320 u48 48) u112 112),(R Z7486 u116 116)⟩⟩,⟨⟨(R u4 Z353 4),(R u68 Z1857 68),(R u121 (R u117 Z3142 117) 121),(R (R Z6162 u74 74) u116 116)⟩,⟨(R u15 Z723 15),(R (R u106 (R Z2185 u74 74) 106) u122 122),Z3585,Z6606⟩,⟨Z1129,(R (R Z2607 u116 116) u122 122),(R (R Z4796 u14 14) u78 78),Z7182⟩,⟨(R u96 Z1433 96),Z2878,Z5494,(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u96 (R u95 Z1583 95) 96),(R u121 Z2940 121),Z5860⟩,⟨(R Z436 u74 74),Z1968,(R u64 Z3275 64),Z6294⟩,⟨(R Z964 u67 67),(R u106 Z2282 106),Z3730,(R Z6886 u74 74)⟩,⟨(R u96 Z1222 96),(R u117 Z2738 117),(R (R (R (R Z4884 u14 14) u48 48) u78 78) u112 112),Z7251⟩⟩,⟨⟨(R u65 Z212 65),(R u1 Z1663 1),(R u57 Z3012 57),Z6018⟩,⟨(R u4 Z557 4),Z2025,Z3420,Z6370⟩,⟨(R u68 Z999 68),(R (R (R Z2370 u14 14) u42 42) u48 48),Z3823,Z6934⟩,⟨Z1299,(R u53 Z2763 53),(R (R Z5095 u48 48) u112 112),Z7357⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),(R u4 Z1822 4),(R u64 Z3071 64),(R Z6102 u74 74)⟩,⟨(R (R Z649 u78 78) u79 79),(R Z2080 u112 112),Z3543,Z6482⟩,⟨Z1098,(R (R Z2449 u79 79) u112 112),(R (R Z4752 u14 14) u78 78),(R Z7025 u116 116)⟩,⟨(R u95 Z1373 95),(R u53 Z2822 53),(R (R Z5366 u48 48) u112 112),(R Z7838 u116 116)⟩⟩,⟨⟨(R u68 Z367 68),(R u53 Z1879 53),(R u64 Z3171 64),Z6186⟩,⟨(R u1 Z814 1),Z2198,Z3593,Z6630⟩,⟨(R Z1155 u31 31),(R Z2660 u116 116),(R (R Z4823 u14 14) u78 78),Z7190⟩,⟨(R Z1471 u31 31),(R Z2908 u116 116),(R (R Z5789 u48 48) u112 112),(R Z1471 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1505,(R u57 Z2917 57),(R (R Z5822 u48 48) u112 112)⟩,⟨(R u68 Z378 68),(R u117 Z1909 117),(R (R Z3206 u122 122) u128 128),(R Z6226 u116 116)⟩,⟨Z882,Z2224,Z3620,Z6658⟩,⟨(R u95 Z1169 95),Z2671,(R (R (R (R Z4852 u14 14) u48 48) u78 78) u112 112),Z7199⟩⟩,⟨⟨(R u68 Z170 68),(R u96 (R u95 Z1633 95) 96),(R u57 Z2947 57),Z5966⟩,⟨(R u15 Z512 15),Z1975,Z3353,Z6318⟩,⟨Z970,Z2319,Z3741,Z6911⟩,⟨Z1235,(R u117 Z2743 117),(R (R Z4889 u14 14) u78 78),Z7296⟩⟩,⟨⟨Z225,(R u106 Z1743 106),(R u121 Z3027 121),Z6042⟩,⟨(R u4 Z566 4),Z2030,Z3475,Z6402⟩,⟨(R u68 Z1013 68),(R (R Z2398 u78 78) u112 112),Z3866,Z6943⟩,⟨(R Z1336 u122 122),(R u117 Z2784 117),Z5188,(R Z7395 u116 116)⟩⟩,⟨⟨(R u4 Z339 4),(R u4 Z1834 4),(R (R Z3102 u116 116) u122 122),(R Z6122 u74 74)⟩,⟨(R u15 Z709 15),(R u121 (R u106 Z2115 106) 121),Z3566,Z6514⟩,⟨Z1116,(R u57 (R u53 Z2518 53) 57),(R (R Z4765 u14 14) u78 78),(R Z7042 u74 74)⟩,⟨Z1394,(R u117 Z2846 117),(R (R Z5447 u48 48) u112 112),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1527 96),(R u57 Z2928 57),(R (R Z5843 u48 48) u112 112)⟩,⟨(R u1 Z389 1),(R u117 Z1917 117),(R u95 Z3255 95),Z6246⟩,⟨(R Z914 u66 66),Z2239,Z3691,(R Z6702 u116 116)⟩,⟨(R Z1203 u32 32),(R u53 Z2728 53),(R (R (R (R Z4869 u14 14) u48 48) u78 78) u112 112),Z7216⟩⟩,⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R u96 (R u95 Z1638 95) 96),(R u57 Z2955 57),Z5982⟩,⟨(R Z543 u67 67),Z1986,Z3375,Z6334⟩,⟨(R u4 Z980 4),Z2334,Z3780,Z6917⟩,⟨(R u121 Z1265 121),(R u117 Z2748 117),(R (R Z4894 u14 14) u78 78),Z7304⟩⟩,⟨⟨(R (R Z253 u2 2) u14 14),Z1782,(R u121 Z3037 121),Z6058⟩,⟨(R u68 Z589 68),(R Z2056 u48 48),Z3498,Z6430⟩,⟨(R u117 Z1053 117),(R u15 Z2416 15),Z3875,Z6979⟩,⟨Z1341,(R u117 Z2788 117),(R (R Z5293 u48 48) u112 112),Z7434⟩⟩,⟨⟨(R u4 Z347 4),(R u68 Z1848 68),(R u57 (R u53 Z3122 53) 57),(R Z6142 u74 74)⟩,⟨(R u15 Z716 15),(R u106 Z2163 106),Z3579,Z6546⟩,⟨Z1126,(R u121 (R u117 Z2551 117) 121),(R (R (R (R Z4792 u14 14) u48 48) u78 78) u112 112),Z7176⟩,⟨(R Z1420 u32 32),Z2866,(R (R Z5489 u48 48) u112 112),(R Z1420 u32 32)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z1551 u78 78),(R u121 Z2937 121),(R (R Z5852 u48 48) u112 112)⟩,⟨(R u65 Z428 65),Z1962,(R u64 Z3265 64),Z6270⟩,⟨(R Z938 u3 3),(R u106 Z2271 106),Z3719,Z6787⟩,⟨Z1212,(R u53 Z2735 53),(R (R Z4879 u14 14) u78 78),(R Z7236 u116 116)⟩⟩,⟨⟨(R u1 Z186 1),(R u96 Z1646 96),(R u57 Z3003 57),Z6002⟩,⟨(R u4 Z548 4),Z2010,Z3415,Z6354⟩,⟨(R u4 Z987 4),Z2347,Z3799,Z6926⟩,⟨(R u121 Z1274 121),(R u53 Z2758 53),Z5077,(R Z7341 u116 116)⟩⟩,⟨⟨Z281,(R Z1815 u67 67),(R u64 Z3064 64),Z6082⟩,⟨(R u15 Z615 15),(R Z2077 u112 112),Z3538,Z6462⟩,⟨Z1088,Z2439,Z3883,Z6996⟩,⟨(R Z1367 u31 31),(R u53 Z2817 53),Z5329,Z7674⟩⟩,⟨⟨(R u68 Z361 68),(R u68 Z1859 68),(R u121 (R u117 Z3148 117) 121),Z6170⟩,⟨(R (R u15 Z731 15) u31 31),(R (R u106 (R Z2186 u74 74) 106) u122 122),Z3586,Z6610⟩,⟨Z1135,(R (R Z2608 u116 116) u122 122),(R (R (R (R Z4806 u14 14) u48 48) u78 78) u112 112),Z7184⟩,⟨(R u96 Z1438 96),(R u64 Z2879 64),(R (R Z5570 u48 48) u112 112),(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u96 (R u95 Z1584 95) 96),(R u121 Z2942 121),Z5866⟩,⟨(R (R Z461 u2 2) u14 14),Z1970,Z3331,Z6298⟩,⟨(R Z966 u67 67),(R u106 Z2284 106),Z3735,Z6902⟩,⟨(R u96 Z1223 96),(R u117 Z2739 117),(R (R (R (R Z4885 u14 14) u48 48) u78 78) u112 112),Z7279⟩⟩,⟨⟨(R u65 Z213 65),(R u65 Z1689 65),(R u57 Z3013 57),(R Z6022 u116 116)⟩,⟨(R u4 Z560 4),Z2026,Z3462,Z6374⟩,⟨(R u68 Z1002 68),(R (R (R Z2374 u14 14) u42 42) u48 48),Z3830,Z6935⟩,⟨Z1300,(R u117 Z2780 117),(R (R Z5108 u48 48) u112 112),Z7359⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),(R u4 Z1825 4),Z3088,(R Z6106 u74 74)⟩,⟨(R Z650 u78 78),(R Z2081 u112 112),Z3546,(R Z6486 u116 116)⟩,⟨Z1100,(R (R Z2450 u79 79) u112 112),(R (R Z4754 u14 14) u78 78),Z7028⟩,⟨(R u95 Z1374 95),(R u117 Z2833 117),Z5368,(R u95 Z1374 95)⟩⟩,⟨⟨(R u68 Z371 68),(R u53 Z1885 53),(R u64 Z3173 64),Z6202⟩,⟨(R u65 Z840 65),Z2212,Z3594,Z6634⟩,⟨(R u95 Z1157 95),(R Z2661 u116 116),(R (R (R (R Z4842 u14 14) u48 48) u78 78) u112 112),Z7191⟩,⟨(R Z1473 u31 31),(R Z2909 u128 128),(R (R Z5798 u48 48) u112 112),(R Z1473 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1507,(R u57 Z2918 57),Z5833⟩,⟨(R u68 Z379 68),(R u117 Z1911 117),(R (R Z3207 u122 122) u128 128),Z6234⟩,⟨(R Z885 u2 2),Z2233,Z3639,Z6662⟩,⟨Z1178,Z2677,(R (R Z4853 u14 14) u78 78),(R Z7200 u116 116)⟩⟩,⟨⟨(R u68 Z171 68),(R u96 (R u95 Z1634 95) 96),(R u57 Z2950 57),Z5970⟩,⟨Z535,Z1976,Z3355,Z6322⟩,⟨(R u4 Z973 4),Z2320,Z3749,Z6913⟩,⟨(R u57 Z1239 57),(R u117 Z2744 117),(R (R Z4890 u14 14) u78 78),Z7297⟩⟩,⟨⟨Z228,(R u106 Z1755 106),(R u121 Z3028 121),Z6046⟩,⟨(R u68 Z577 68),Z2033,Z3489,Z6418⟩,⟨(R u53 Z1027 53),Z2401,Z3868,(R Z6944 u116 116)⟩,⟨(R (R Z1337 u74 74) u122 122),(R u117 Z2785 117),(R (R Z5201 u48 48) u112 112),Z7428⟩⟩,⟨⟨(R u4 Z341 4),(R u4 Z1836 4),(R (R (R Z3104 u116 116) u122 122) u128 128),(R Z6126 u74 74)⟩,⟨(R u15 Z710 15),(R u121 Z2121 121),Z3574,(R Z6526 u116 116)⟩,⟨Z1119,(R u121 (R u117 Z2538 117) 121),(R (R (R (R Z4777 u14 14) u48 48) u78 78) u112 112),(R Z7053 u74 74)⟩,⟨Z1398,(R u117 Z2847 117),(R (R Z5457 u48 48) u112 112),Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1530 96),(R u57 Z2929 57),(R (R Z5847 u48 48) u112 112)⟩,⟨(R u1 Z392 1),Z1924,(R u95 Z3256 95),Z6250⟩,⟨(R Z915 u66 66),Z2242,Z3694,Z6716⟩,⟨Z1205,(R u53 Z2729 53),(R (R Z4872 u14 14) u78 78),Z7232⟩⟩,⟨⟨Z175,(R u96 (R u95 Z1640 95) 96),Z2999,Z5986⟩,⟨(R (R Z544 u67 67) u79 79),Z1995,Z3376,Z6338⟩,⟨(R u4 Z982 4),Z2342,Z3787,Z6920⟩,⟨(R u121 Z1268 121),(R u117 Z2749 117),(R (R Z4895 u14 14) u78 78),(R Z7305 u116 116)⟩⟩,⟨⟨(R (R Z254 u2 2) u14 14),(R Z1790 u3 3),(R u121 Z3038 121),Z6070⟩,⟨(R u68 Z590 68),Z2059,Z3501,(R Z6442 u116 116)⟩,⟨Z1070,(R u15 Z2417 15),Z3879,(R Z6980 u116 116)⟩,⟨Z1349,(R u117 Z2789 117),(R (R Z5294 u48 48) u112 112),Z7441⟩⟩,⟨⟨(R u4 Z351 4),(R u68 Z1851 68),(R u57 (R u53 Z3123 53) 57),(R Z6146 u74 74)⟩,⟨(R u15 Z718 15),(R u106 Z2164 106),Z3581,(R Z6562 u116 116)⟩,⟨Z1127,Z2576,(R (R Z4793 u14 14) u78 78),Z7177⟩,⟨Z1424,(R u64 Z2876 64),(R (R Z5490 u48 48) u112 112),Z1424⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u96 (R u95 Z1580 95) 96),(R u121 Z2938 121),Z5854⟩,⟨(R u65 Z430 65),Z1963,(R u64 Z3266 64),Z6274⟩,⟨(R Z940 u3 3),Z2276,Z3727,(R Z6884 u74 74)⟩,⟨(R u96 Z1217 96),(R u53 Z2736 53),(R (R Z4880 u14 14) u78 78),Z7238⟩⟩,⟨⟨(R u65 Z202 65),(R u96 Z1649 96),(R u57 Z3010 57),Z6006⟩,⟨(R u4 Z551 4),Z2012,Z3417,Z6358⟩,⟨(R u4 Z989 4),Z2348,Z3806,Z6928⟩,⟨Z1282,(R u53 Z2760 53),Z5079,Z7343⟩⟩,⟨⟨(R u15 Z301 15),(R Z1816 u67 67),(R u64 Z3069 64),Z6090⟩,⟨(R (R Z646 u78 78) u79 79),(R Z2078 u112 112),Z3539,Z6470⟩,⟨Z1090,Z2441,Z3884,Z7019⟩,⟨(R u95 Z1368 95),(R u53 Z2819 53),(R (R Z5333 u48 48) u112 112),(R Z7683 u116 116)⟩⟩,⟨⟨(R u68 Z365 68),(R u68 Z1862 68),(R u121 (R u117 Z3149 117) 121),Z6174⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R u106 (R Z2187 u74 74) 106) u122 122),Z3589,Z6618⟩,⟨(R Z1151 u31 31),Z2623,(R (R (R (R Z4819 u14 14) u48 48) u78 78) u112 112),Z7185⟩,⟨(R u96 Z1439 96),(R (R Z2906 u116 116) u128 128),Z5722,(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R u96 (R u95 Z1586 95) 96),(R u121 Z2943 121),Z5954⟩,⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z1972,Z3337,Z6302⟩,⟨(R Z967 u67 67),(R Z2293 u112 112),Z3737,Z6905⟩,⟨(R u96 Z1226 96),(R u117 Z2740 117),(R (R (R (R Z4886 u14 14) u48 48) u78 78) u112 112),(R Z7281 u116 116)⟩⟩,⟨⟨(R u65 Z214 65),Z1706,(R u57 Z3014 57),(R Z6030 u74 74)⟩,⟨(R u4 Z561 4),Z2027,Z3470,Z6378⟩,⟨(R u68 Z1004 68),(R u106 Z2379 106),Z3837,Z6936⟩,⟨Z1302,(R u117 Z2781 117),(R (R Z5172 u48 48) u112 112),(R Z7360 u116 116)⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),(R u4 Z1827 4),(R (R (R Z3099 u116 116) u122 122) u128 128),(R Z6110 u74 74)⟩,⟨(R Z651 u79 79),(R Z2082 u112 112),Z3548,Z6494⟩,⟨Z1110,(R (R Z2451 u79 79) u112 112),(R (R Z4760 u14 14) u78 78),(R Z7034 u116 116)⟩,⟨Z1375,(R u117 Z2834 117),Z5371,Z1375⟩⟩,⟨⟨(R u68 Z372 68),(R u117 Z1900 117),(R u64 Z3174 64),Z6206⟩,⟨(R u65 Z845 65),Z2215,Z3595,Z6642⟩,⟨(R u95 Z1160 95),Z2667,(R (R Z4845 u14 14) u78 78),Z7192⟩,⟨(R u95 Z1476 95),(R (R Z2910 u116 116) u128 128),(R (R Z5801 u48 48) u112 112),(R u95 Z1476 95)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13198 ok13198)
