import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s25714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 6641602569237720039448) (lf 26940786647049) (lf 26940786647049)) (node (lf 1144019871287656606) (lf 116008409235476) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8121131093) (lf 90163711967268) (lf 8121131093) (lf 8121131093))) (node (node (lf 756688309476966532) (lf 89620801339422) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8707709974640019669132) (lf 819754091852234780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 679955) (lf 116011093688376) (lf 679955) (lf 679955)) (node (lf 8523800687) (lf 8707746011679214305340) (lf 8523800687) (lf 8523800687))) (node (node (lf 117110136283269) (lf 139648178307096) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 819747495050919976) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820749) (lf 765699906978791436) (lf 6241820749) (lf 6241820749)) (lf 3326245)) (node (node (lf 105014166282383) (lf 139650057355316) (lf 105014166282383) (lf 105014166282383)) (node (lf 94298575369917379513745432) (lf 864790088797077556) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16577798375) (lf 9002866869972572291086) (lf 16577798375) (lf 16577798375)) (lf 3539279))) (node (node (node (lf 1335435) (lf 17047249022) (lf 1335435) (lf 1335435)) (node (lf 127554691580040) (lf 810731501045317656) (lf 127554691580040) (lf 127554691580040)) (node (lf 12953567392) (lf 950350791846445092) (lf 12953567392) (lf 12953567392)) (node (lf 9150688575524852891828) (lf 91263223595046) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10403045515) (lf 94568939372588) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 954868679756480540) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002018649834406036) (lf 1062965523287736382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3187075)) (node (node (lf 12282175639) (lf 94568603549726) (lf 12282175639) (lf 12282175639)) (node (lf 134702859460773) (lf 6715398563727063498796) (lf 134702859460773) (lf 134702859460773)) (node (lf 942181) (lf 8707601870102859120652) (lf 942181) (lf 942181)) (lf 3326257)) (node (node (lf 1400995) (lf 12885491776) (lf 1400995) (lf 1400995)) (node (lf 4362575931) (lf 139646433067066) (lf 4362575931) (lf 4362575931)) (node (lf 16712016101) (lf 6936777493816350752788) (lf 16712016101) (lf 16712016101)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 878307490654584856) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 9150449835259330035736) (lf 1417261) (lf 1417261)) (node (lf 1026937276495052932) (lf 950362886608748582) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2039929) (lf 7231970447087142141994) (lf 2039929) (lf 2039929))) (node (node (lf 11543879818) (lf 100066497347638) (lf 11543879818) (lf 11543879818)) (node (lf 11215908654132681343016) (lf 7822194193255813709854) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2023635) (lf 8707493781512778776584) (lf 2023635) (lf 2023635)) (lf 3195149)) (node (node (lf 88520954929301) (lf 116559507521576) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104730989123407855654) (lf 954857684640153644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925315) (lf 882782497342357516) (lf 1925315) (lf 1925315)) (lf 3277113)) (node (node (lf 8412490009117514285188) (lf 16643981390) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685050028) (lf 950350789967396872) (lf 12685050028) (lf 12685050028)) (node (lf 15772246187) (lf 91270202916902) (lf 15772246187) (lf 15772246187)) (lf 3342701))) (node (node (node (lf 11208302727) (lf 105564055535644) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 1116985074618007580) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132458639373) (lf 1098994318964588586) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905708339416) (lf 1099008059235991600) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10403094675) (lf 1117009268907638868) (lf 10403094675) (lf 10403094675)) (node (lf 1089970077883973778) (lf 86866519343134) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1007709) (lf 1044909887320358920) (lf 1007709) (lf 1007709)) (lf 3391773)) (node (node (lf 15944730714125) (lf 11677417518) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772813337) (lf 7822230230848925761582) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443580645) (lf 8707718963693170966540) (lf 16443580645) (lf 16443580645)) (lf 3260741)) (node (node (lf 8486322024707362447522) (lf 6641539518842936737816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 34638307647519) (lf 950350790370050062) (lf 34638307647519) (lf 34638307647519)) (node (lf 17114718383) (lf 134151156957232) (lf 17114718383) (lf 17114718383)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 12886237248) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 774702704026288152) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 950363984912433172) (lf 1581121) (lf 1581121)) (node (lf 7852433461) (lf 1062939679261065252) (lf 7852433461) (lf 7852433461))) (node (node (lf 92369178402948) (lf 89620801503262) (lf 92369178402948) (lf 92369178402948)) (node (lf 34637904994347) (lf 1144013269854748700) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728659) (lf 127557509644344) (lf 1728659) (lf 1728659)) (lf 140204578889919)) (node (node (lf 954862087049461892) (lf 11677319196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524299813) (lf 864783491727310888) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241755165) (lf 846764700271607820) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 855771350710796430) (lf 12214435894) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94300641436780481642561560) (lf 1116991671688069172) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16040911015) (lf 882793497827508244) (lf 16040911015) (lf 16040911015)) (lf 3473749))) (node (node (node (lf 7158066364012550996100) (lf 878288798956634136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 819738698957897752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630403) (lf 116009483042852) (lf 1630403) (lf 1630403)) (node (lf 8121147447) (lf 1044926379994841126) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 1116987273641484332) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 5235114012) (lf 96218744414351) (lf 96218744414351)) (node (lf 974937) (lf 1071972722945146948) (lf 974937) (lf 974937)) (lf 3285391)) (node (node (lf 12282159239) (lf 105563719991326) (lf 12282159239) (lf 12282159239)) (node (lf 1098981675319574692) (lf 810742496027377708) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 942187) (lf 765688905688498188) (lf 942187) (lf 942187)) (lf 3277107)) (node (node (lf 88255274414894044227608610) (lf 136352327729216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094124077) (lf 9150539929242110165056) (lf 4094124077) (lf 4094124077)) (node (lf 1117020816129425576) (lf 882786895388934164) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195235))) (node (node (node (lf 10000375941) (lf 107212584878104) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 819741997224149020) (lf 59926672416811) (lf 59926672416811)) (node (lf 126457193447558) (lf 1062965521677123622) (lf 126457193447558) (lf 126457193447558)) (node (lf 66528440295481) (lf 103358120001584) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 43433863536647) (lf 105564055535674) (lf 43433863536647) (lf 43433863536647)) (node (lf 1369129474381414440) (lf 783713200473751582) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5973385289) (lf 7231790284410349322248) (lf 5973385289) (lf 5973385289)) (lf 3293455)) (node (node (lf 972865490711134356) (lf 98967589650476) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642841239) (lf 94563235069996) (lf 105015642841239) (lf 105015642841239)) (node (lf 8929278100447367282850) (lf 1098955282677366796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 30239724216359) (lf 139654620758136) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244527) (lf 116007603994632) (lf 35738356244527) (lf 35738356244527)) (node (lf 7315497005) (lf 846770199171924010) (lf 7315497005) (lf 7315497005)) (lf 3178869))) (node (node (node (lf 11208417415) (lf 13086851100) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723149) (lf 819749693805658140) (lf 59927477723149) (lf 59927477723149)) (node (lf 12249124504285601153036) (lf 116011093688368) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007675) (lf 8707709977384637136946) (lf 1007675) (lf 1007675))) (node (node (lf 46730922074131) (lf 92369177608216) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339638579237) (lf 1116979577060130846) (lf 31339638579237) (lf 31339638579237)) (node (lf 614427) (lf 1098953083654176776) (lf 614427) (lf 614427)) (lf 3522845)) (node (node (lf 10478164998020038606868) (lf 11677581358) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 66524816023607) (lf 9150404811357684154414) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906676933) (lf 9003074034455920082956) (lf 15906676933) (lf 15906676933)) (lf 3408201)) (node (node (lf 1384489) (lf 711652309242986520) (lf 1384489) (lf 1384489)) (node (lf 106115691372719) (lf 116008006647822) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040960233) (lf 1062952876890751036) (lf 16040960233) (lf 16040960233)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 1335372) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 6641611576436974796824) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592305) (lf 1071972719723921428) (lf 4362592305) (lf 4362592305)) (node (lf 134706483601589) (lf 846766893926121508) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2885787659) (lf 92369915953192) (lf 2885787659) (lf 2885787659)) (node (lf 26941189316623) (lf 954863182198259740) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 134154579509304) (lf 64327135043605) (lf 64327135043605)) (lf 140204511707326)) (node (node (lf 2080579607) (lf 12885426204) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593222676) (lf 7822284270745919422504) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1040479) (lf 1071944681640542220) (lf 1040479) (lf 1040479)) (lf 3195179)) (node (node (lf 12953329817) (lf 139650191573046) (lf 12953329817) (lf 12953329817)) (node (lf 34638576115755) (lf 1144014369366425654) (lf 34638576115755) (lf 34638576115755)) (node (lf 1908841) (lf 7010501419716539875348) (lf 1908841) (lf 1908841)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 878297595049787416) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664843) (lf 864774695634288664) (lf 96218878664843) (lf 96218878664843)) (node (lf 55530505183301) (lf 1044951123033391140) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114800375) (lf 93462246850602) (lf 17114800375) (lf 17114800375))) (node (node (lf 42334217805837) (lf 954870335063883822) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 1117009263874179100) (lf 131403384971407) (lf 131403384971407)) (node (lf 778263) (lf 1099005866588143720) (lf 778263) (lf 778263)) (lf 3547567)) (node (node (lf 31337759301641) (lf 116558836432926) (lf 31337759301641) (lf 31337759301641)) (node (lf 1499191) (lf 819749695013699628) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 7010528436916257636364) (lf 1892581) (lf 1892581)) (lf 3506485)) (node (node (lf 99517413531813) (lf 14227767368) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221912093) (lf 116009483362340) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449960491) (lf 8707709960891962720276) (lf 7449960491) (lf 7449960491)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 89620801110044) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898317) (lf 783718697226534940) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259970569) (lf 950357389318963242) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528305946681) (lf 855787287454646320) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 96217938911367) (lf 105564055633984) (lf 96217938911367) (lf 96217938911367)) (node (lf 92487031319406406334308386) (lf 9150395795362336374814) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5973286937) (lf 87970057486344) (lf 5973286937) (lf 5973286937)) (lf 3277077)) (node (node (lf 2080612379) (lf 11543314476) (lf 2080612379) (lf 2080612379)) (node (lf 855784546461073558) (lf 954857684640301100) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7047258181) (lf 1062926485121597452) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 810731499300290584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956087) (lf 950367282642059272) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307833233580) (lf 1071950180540858410) (lf 130307833233580) (lf 130307833233580)) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 756694358199435294) (lf 22541666164743) (lf 22541666164743)) (node (lf 103915460010125) (lf 94563234840604) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 950362887414054962) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114816747) (lf 882808885621522488) (lf 17114816747) (lf 17114816747))) (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834773) (lf 1144001175227056158) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810587) (lf 639588116121894924) (lf 1810587) (lf 1810587)) (lf 3473695)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 1116988373153185838) (lf 35737953542185) (lf 35737953542185)) (node (lf 15369543845) (lf 8560054940210190172174) (lf 15369543845) (lf 15369543845)) (lf 3391821)) (node (node (lf 57727112241189) (lf 6641584554839210524696) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117039) (lf 1044951121556996110) (lf 140200686117039) (lf 140200686117039)) (node (lf 15973843176) (lf 747687701318516772) (lf 15973843176) (lf 15973843176)) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 9150368770466037219352) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362543153) (lf 116009886548010) (lf 4362543153) (lf 4362543153)) (node (lf 134705544077493) (lf 8560136017098110894116) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9597722763) (lf 94568939323436) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 116553870163996) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726246480931749908) (lf 1062965523153518652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1040449)) (node (node (lf 3691175943) (lf 14227767324) (lf 3691175943) (lf 3691175943)) (node (lf 99517816152213) (lf 954855485617045544) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777825) (lf 6567779557548658819084) (lf 1777825) (lf 1777825)) (lf 3326251)) (node (node (lf 352291) (lf 639034) (lf 352291) (lf 352291)) (node (lf 94905178124558541550600218) (lf 1144014369366573110) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196222757233557544) (lf 855765297221992468) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3359067))) (node (node (node (lf 4630618117) (lf 878301993096364056) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981860438178) (lf 864774696171208728) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 125358554259650) (lf 950352991003951142) (lf 125358554259650) (lf 125358554259650)) (node (lf 16577880247) (lf 1044928579018031146) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797121271134789636) (lf 954862087988478004) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 131404458745999) (lf 6715389548831227346974) (lf 131404458745999) (lf 131404458745999)) (node (lf 1777875) (lf 720652915320127496) (lf 1777875) (lf 1777875)) (lf 3227913)) (node (node (lf 10330573011789929414664) (lf 11274764328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 65424767508531) (lf 9150404810258172526636) (lf 65424767508531) (lf 65424767508531)) (node (lf 1876131) (lf 8781415867995595816972) (lf 1876131) (lf 1876131)) (lf 3506487)) (node (node (lf 99517413499013) (lf 14227767372) (lf 99517413499013) (lf 99517413499013)) (node (lf 95507501207548606221221916) (lf 950337595827666952) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846282987) (lf 9002893894868871446548) (lf 16846282987) (lf 16846282987)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 98966985670684) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 864783491727163420) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532535098123517960) (lf 950367284923760682) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1121531563521933528) (lf 1098981670956531760) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 95668115988618) (lf 1144019869408149568) (lf 95668115988618) (lf 95668115988618)) (node (lf 133602945179827) (lf 7822239229252087496734) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564368537) (lf 747672308692598792) (lf 14564368537) (lf 14564368537)) (lf 3424537)) (node (node (lf 3959644179) (lf 136350985551916) (lf 3959644179) (lf 3959644179)) (node (lf 1107989974220062870) (lf 9150539918246993887276) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852564549) (lf 8707709956493916209164) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 100616656707719) (lf 954846689523630104) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705591) (lf 1098994316682887176) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114718443) (lf 103364830920752) (lf 17114718443) (lf 17114718443)) (lf 3219847))) (node (node (node (lf 9740205152082650513412) (lf 783715955963707422) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 810743593928343580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879339913230) (lf 1062965522482430002) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 892989) (lf 1098981670956531768) (lf 892989) (lf 892989))) (node (node (lf 83418980840616371656237060) (lf 10201169944) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987412501) (lf 6715398561528040243240) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056395) (lf 666609713886167052) (lf 2056395) (lf 2056395)) (lf 3195173)) (node (node (lf 10551960982613777367054) (lf 12080218164) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279119913) (lf 9371900848231422787630) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047274535) (lf 882783596854050830) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 31338833174537) (lf 756688305382555672) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551833759) (lf 116009215361044) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577880243) (lf 6567806592340562624548) (lf 16577880243) (lf 16577880243)) (lf 13087522846))))) (node (node (node (node (node (lf 90119) (lf 1335354) (lf 90119) (lf 90119)) (node (lf 57727649128485) (lf 6715389545532692463640) (lf 57727649128485) (lf 57727649128485)) (node (lf 1144019871287591070) (lf 950357387842568212) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 8121131061) (lf 846766893926055972) (lf 8121131061) (lf 8121131061))) (node (node (lf 83572078723204) (lf 107212987383838) (lf 83572078723204) (lf 83572078723204)) (node (lf 1062952877763625100) (lf 98959939239964) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1745107) (lf 104459175182392) (lf 1745107) (lf 1745107)) (node (lf 8523800639) (lf 8707908141265799938108) (lf 8523800639) (lf 8523800639))) (node (node (lf 810731505810817156) (lf 10603446300) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864357) (lf 7084369471799921393704) (lf 64325255864357) (lf 64325255864357)) (node (lf 761941) (lf 87970325856268) (lf 761941) (lf 761941)) (lf 3162407)) (node (node (lf 720663361889681550) (lf 12214288438) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 94300641436780481776877608) (lf 1116991671687921716) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15638257863) (lf 765699907515662356) (lf 15638257863) (lf 15638257863)) (lf 3375445))) (node (node (node (lf 1597579) (lf 89620398440472) (lf 1597579) (lf 1597579)) (node (lf 127554691563656) (lf 7822230218754297856024) (lf 127554691563656) (lf 127554691563656)) (node (lf 12953551008) (lf 950352990869733412) (lf 12953551008) (lf 12953551008)) (node (lf 1103514964915290292) (lf 1044926379994775590) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 11476787339) (lf 107213927071788) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585063) (lf 1116998268757737500) (lf 61027123585063) (lf 61027123585063)) (node (lf 9002984002601856041108) (lf 1071972722542493758) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227907)) (node (node (lf 10671546515) (lf 98966650126366) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460757) (lf 7822203208151649861676) (lf 134702859460757) (lf 134702859460757)) (node (lf 827459) (lf 6272640659568023879692) (lf 827459) (lf 827459)) (lf 3162419)) (node (node (lf 1466531) (lf 12885524544) (lf 1466531) (lf 1466531)) (node (lf 33539064504349) (lf 1117009263874179130) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241449) (lf 7010564470111323176980) (lf 15638241449) (lf 15638241449)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 89620398800920) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 954846689523990552) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302198343) (lf 950363986120392742) (lf 5302198343) (lf 5302198343)) (node (lf 66528440393785) (lf 8560136020396645777450) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 94567463469188) (lf 107214597996598) (lf 94567463469188) (lf 94567463469188)) (node (lf 11215908654132681343016) (lf 9150359766565317345310) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728663) (lf 8781280757807751200776) (lf 1728663) (lf 1728663)) (lf 3244301)) (node (node (lf 88520954912905) (lf 136350717116456) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123407855638) (lf 1116987273641410604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925283) (lf 1044912086343614476) (lf 1925283) (lf 1925283)) (lf 3309881)) (node (node (lf 8412526037914533249156) (lf 17046683726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105565801316524) (lf 950352988990685192) (lf 105565801316524) (lf 105565801316524)) (node (lf 9224444023324234301610) (lf 93469226172458) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 107215269134364) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 1144006672784883740) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 116010422517808) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905574121688) (lf 846774590507515954) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12013707411) (lf 1144030866671910996) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 1116979577060016158) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761883) (lf 801715504221143048) (lf 761883) (lf 761883)) (lf 3440925)) (node (node (lf 33537050976269) (lf 105564793733166) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524279136309) (lf 9150395804158429397038) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638241477) (lf 8707745985290935238668) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 8486285992611741450374) (lf 6715326495137909162008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672815) (lf 950352989393338382) (lf 69823216672815) (lf 69823216672815)) (node (lf 140203773485231) (lf 103364830920760) (lf 140203773485231) (lf 140203773485231)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885450816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 7822194189957278826520) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356260913) (lf 950367283447365652) (lf 35738356260913) (lf 35738356260913)) (node (lf 112434528969722038816768052) (lf 801730897383931940) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1138699) (lf 954870333990141982) (lf 1138699) (lf 1138699)) (node (lf 26941189349391) (lf 100059450884124) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 129756532932664) (lf 1744981) (lf 1744981)) (lf 140204578824383)) (node (node (lf 954862087250813060) (lf 12080021532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325524299797) (lf 1116985074618155048) (lf 64325524299797) (lf 64325524299797)) (node (lf 761885) (lf 882793497290637324) (lf 761885) (lf 761885)) (lf 3309863)) (node (node (lf 106113677910169) (lf 12214452278) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638710399027) (lf 1144013269854945332) (lf 34638710399027) (lf 34638710399027)) (node (lf 16577781927) (lf 6567779561946705330196) (lf 16577781927) (lf 16577781927)) (lf 3490133))) (node (node (node (lf 1089541) (lf 756694357796782104) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622626) (lf 819738699897421848) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1663171) (lf 950362886474530852) (lf 1663171) (lf 1663171)) (node (lf 7986896951) (lf 7010609516003201613862) (lf 7986896951) (lf 7986896951))) (node (node (lf 1155085) (lf 819750800632234030) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 136347495530524) (lf 131403384971431) (lf 131403384971431)) (node (lf 729111) (lf 1098994320709419076) (lf 729111) (lf 729111)) (lf 3293443)) (node (node (lf 6715326495144419672198) (lf 10603790366) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098981675319574676) (lf 7822230229749414133804) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 876611) (lf 6567806579146423091212) (lf 876611) (lf 876611)) (lf 3309875)) (node (node (lf 88255274378863047984037892) (lf 139650862661696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094124061) (lf 136347495530568) (lf 4094124061) (lf 4094124061)) (node (lf 1925227) (lf 1098959680723943444) (lf 1925227) (lf 1925227)) (lf 3228003))) (node (node (node (lf 11074117765) (lf 89620398850072) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898341) (lf 864777994168942620) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259987013) (lf 1071972720931880998) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121131113) (lf 127550328602672) (lf 8121131113) (lf 8121131113))) (node (node (lf 43433863667727) (lf 136350381572154) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 783713201413275678) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 738678308946083848) (lf 8120901717) (lf 8120901717)) (lf 3178773)) (node (node (lf 972861642219094152) (lf 100067101294636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322675) (lf 954857684640268332) (lf 135802505322675) (lf 135802505322675)) (node (lf 1876069) (lf 6936777489418304241676) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 88858040197222780681601030) (lf 711652306021744664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244511) (lf 950362884595482632) (lf 35738356244511) (lf 35738356244511)) (node (lf 13429720636300764741676) (lf 882798996190953514) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3228021))) (node (node (node (lf 13356032135) (lf 116559171977244) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059301) (lf 94561892663324) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939107644646129676) (lf 129756532932656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523833403) (lf 8781496953679609561138) (lf 8523833403) (lf 8523833403))) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 1116979577060163614) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608356753915930) (lf 7231970428395444469768) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359007)) (node (node (lf 10478164998020038606860) (lf 116559910174766) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772715033) (lf 1116988373153038382) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906676901) (lf 747685508603494414) (lf 15906676901) (lf 15906676901)) (lf 3457353)) (node (node (lf 26940786663461) (lf 7822131139562495524888) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691372703) (lf 846754800841752590) (lf 106115691372703) (lf 106115691372703)) (node (lf 1958125) (lf 1098981673909780540) (lf 1958125) (lf 1958125)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 1597516) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 6715398552731947221016) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738222010417) (lf 1098994317488193556) (lf 35738222010417) (lf 35738222010417)) (node (lf 136905641205973) (lf 1044925280483213348) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5033271307) (lf 954870334661230632) (lf 5033271307) (lf 5033271307)) (node (lf 61026184060967) (lf 1116992771199516700) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632900) (lf 950363987596787772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204243271870)) (node (node (lf 1677910023) (lf 589852) (lf 1677910023) (lf 1677910023)) (node (lf 103915996995749) (lf 9150449844055423057960) (lf 103915996995749) (lf 103915996995749)) (node (lf 778271) (lf 1098966279404814348) (lf 778271) (lf 778271)) (lf 3244331)) (node (node (lf 105563922088088) (lf 12885426234) (lf 105563922088088) (lf 105563922088088)) (node (lf 32439015923739) (lf 864791188845625398) (lf 32439015923739) (lf 32439015923739)) (node (lf 13282196222757368004648) (lf 9002749779680795328532) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473751))) (node (node (node (lf 4630585349) (lf 810737553325326360) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 83567716024344) (lf 129204361732267) (lf 129204361732267)) (node (lf 97926681079912863791333380) (lf 1062965521542905892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712130791) (lf 846770192460939306) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887652997285959254020) (lf 864790095440904244) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105015105872015) (lf 1144050653250650140) (lf 105015105872015) (lf 105015105872015)) (node (lf 581655) (lf 1071986467847127148) (lf 581655) (lf 581655)) (lf 3457287)) (node (node (lf 31337759285257) (lf 136350046027806) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638441930803) (lf 819749695282135084) (lf 34638441930803) (lf 34638441930803)) (node (lf 1925349) (lf 7231889365801174908940) (lf 1925349) (lf 1925349)) (lf 3522869)) (node (node (lf 125905692598437) (lf 16643981384) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575901) (lf 116009886015530) (lf 4362575901) (lf 4362575901)) (node (lf 7181262891) (lf 9002857866071852417044) (lf 7181262891) (lf 7181262891)) (lf 3228009))) (node (node (node (lf 13221798021) (lf 107212987154460) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723179) (lf 810740295393411100) (lf 59927477723179) (lf 59927477723179)) (node (lf 12101532535098123534404) (lf 116009885696042) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8121032761) (lf 882808885621522480) (lf 8121032761) (lf 8121032761))) (node (node (lf 783713206178758790) (lf 105564055650368) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 92487031301390908245950482) (lf 9371756724247253647390) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120901657) (lf 738665109437841416) (lf 8120901657) (lf 8120901657)) (lf 3293461)) (node (node (lf 1946378259) (lf 11543347244) (lf 1946378259) (lf 1946378259)) (node (lf 1107989974220161190) (lf 1116987273641558060) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047258149) (lf 1098955282677432332) (lf 7047258149) (lf 7047258149)) (lf 3375425)) (node (node (lf 100617059377319) (lf 83566776254488) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356146207) (lf 1044951121154342920) (lf 35738356146207) (lf 35738356146207)) (node (lf 1957999) (lf 1098971778305130538) (lf 1957999) (lf 1957999)) (lf 3424633))) (node (node (node (lf 40134925950983) (lf 878294296917508126) (lf 40134925950983) (lf 40134925950983)) (node (lf 130304812884133) (lf 954857684640038940) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920488879339946054) (lf 950363986925699122) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139654823035114) (lf 1044938474622779448) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 83417800140907063963435012) (lf 10201022488) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325524299827) (lf 9150539910550412492830) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728715) (lf 6936615359831718608908) (lf 1728715) (lf 1728715)) (lf 3490079)) (node (node (lf 10551960965571011592206) (lf 12080070708) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953542169) (lf 1144009971320061998) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003074085041038983332) (lf 1044913185855242254) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357)) (node (node (lf 31339370061863) (lf 6715371531134182948888) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200686117023) (lf 1062965520066510862) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852679219) (lf 747687701855387684) (lf 7852679219) (lf 7852679219)) (lf 1335324)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (node (lf 92919873962120) (lf 6715425574329711493144) (lf 92919873962120) (lf 92919873962120)) (node (lf 11806208975238779568176) (lf 116010423418930) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1117027414004498644) (lf 8707709969688055742500) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10403029131) (lf 107213927022636) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 136347495383068) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470204565) (lf 1071972722408276028) (lf 134704470204565) (lf 134704470204565)) (lf 991297)) (node (node (lf 10268893331) (lf 16643981340) (lf 10268893331) (lf 10268893331)) (node (lf 134702322573477) (lf 1116985074618302504) (lf 134702322573477) (lf 134702322573477)) (node (lf 14765719712) (lf 738667308461096972) (lf 14765719712) (lf 14765719712)) (lf 3178801)) (node (node (lf 417827) (lf 14227767354) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 9150539923744552026166) (lf 1548349) (lf 1548349)) (node (lf 16712016103) (lf 1062930883168043028) (lf 16712016103) (lf 16712016103)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 89620398686232) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 864774696439644184) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 116561454579844) (lf 116009617195046) (lf 116561454579844) (lf 116561454579844)) (node (lf 17114783975) (lf 1062942977795948586) (lf 17114783975) (lf 17114783975))) (node (node (lf 94567463469188) (lf 954870335466537012) (lf 94567463469188) (lf 94567463469188)) (node (lf 1071961176664260774) (lf 774706001218994206) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2023641) (lf 6272523563778688778248) (lf 2023641) (lf 2023641)) (lf 3293449)) (node (node (lf 10330573028832560988180) (lf 105564391079976) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638441930791) (lf 9371765739143089799212) (lf 34638441930791) (lf 34638441930791)) (node (lf 1925351) (lf 76969572433932) (lf 1925351) (lf 1925351)) (lf 3178809)) (node (node (lf 125906229502117) (lf 16643981388) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138605) (lf 950340894362599432) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040943819) (lf 9003056024455457079316) (lf 16040943819) (lf 16040943819)) (lf 3195245))) (node (node (node (lf 2617368583) (lf 107214463729692) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 92363808899100) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 1044951123436044330) (lf 5302231115) (lf 5302231115)) (node (lf 136905708437736) (lf 882809985133166640) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 95668115988614) (lf 13086851144) (lf 95668115988614) (lf 95668115988614)) (node (lf 133602810945683) (lf 9150404802561591132190) (lf 133602810945683) (lf 133602810945683)) (node (lf 2040025) (lf 8560036922513145774088) (lf 2040025) (lf 2040025)) (lf 3473689)) (node (node (lf 10671579283) (lf 139649520484396) (lf 10671579283) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 9371900847131911159852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 8781496932788888633356) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 127005875314855) (lf 1116976278524887064) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576082975) (lf 950352989259120652) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040943791) (lf 107762877497392) (lf 16040943791) (lf 16040943791)) (lf 3375485))) (node (node (node (lf 9740205152083657170950) (lf 810737553727979550) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062952877763674276) (lf 819750793317302300) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644899552838074382) (lf 1071972721737187378) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852630077) (lf 1098986069003108408) (lf 7852630077) (lf 7852630077))) (node (node (lf 117110136283283) (lf 10201186328) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286629) (lf 7084333443002902364200) (lf 33538930286629) (lf 33538930286629)) (node (lf 2056347) (lf 6936642381429482881036) (lf 2056347) (lf 2056347)) (lf 3227941)) (node (node (lf 86441664369572064459407374) (lf 12080234548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279119897) (lf 819754092120686644) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449927719) (lf 7010609502809062080526) (lf 7449927719) (lf 7449927719)) (lf 3408207)) (node (node (lf 57728185999399) (lf 7822176175558769311768) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200551768223) (lf 950349691261059092) (lf 140200551768223) (lf 140200551768223)) (node (lf 16846315699) (lf 6936741473815424745508) (lf 16846315699) (lf 16846315699)) (lf 11544059948))))) (node (node (node (node (node (lf 155655) (lf 1597498) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 774702703623634968) (lf 31338833158153) (lf 31338833158153)) (node (lf 9371810785588483047582) (lf 116008409301012) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 66528305913909) (lf 855774093315014692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 92368171745412) (lf 89620801454110) (lf 92368171745412) (lf 92368171745412)) (node (lf 1433647) (lf 864790088797028380) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 116011227922488) (lf 1728707) (lf 1728707)) (node (lf 8523735103) (lf 8781713131959281877052) (lf 8523735103) (lf 8523735103))) (node (node (lf 954846693886673028) (lf 11274616860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864341) (lf 819747496258879528) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820701) (lf 801728703997820940) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 855771900802187414) (lf 105565330604086) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 94300641436780481776877592) (lf 7822284277342989189172) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 15638257831) (lf 87970862727188) (lf 15638257831) (lf 15638257831)) (lf 3391829))) (node (node (node (lf 1335443) (lf 107212584484888) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 9150395792063801491480) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 950357388916310052) (lf 565315) (lf 565315)) (node (lf 1117027413064843444) (lf 801731996895559718) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 11476885643) (lf 954857689941966892) (lf 11476885643) (lf 11476885643)) (node (lf 61026049777679) (lf 5100863516) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002017000365523092) (lf 1044951125180874820) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3252619)) (node (node (lf 12282159251) (lf 100066161770526) (lf 12282159251) (lf 12282159251)) (node (lf 134702322458773) (lf 9150368781461153497132) (lf 134702322458773) (lf 134702322458773)) (node (lf 876647) (lf 747674507178983436) (lf 876647) (lf 876647)) (lf 3195187)) (node (node (lf 1351717) (lf 12885540928) (lf 1351717) (lf 1351717)) (node (lf 4094124085) (lf 105558217130048) (lf 4094124085) (lf 4094124085)) (node (lf 136904835899561) (lf 9002812830075578630164) (lf 136904835899561) (lf 136904835899561)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 107212584845336) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350187) (lf 954846689524023320) (lf 33538393350187) (lf 33538393350187)) (node (lf 6912811079) (lf 950367284655325222) (lf 6912811079) (lf 6912811079)) (node (lf 8121147497) (lf 8707709972986590625834) (lf 8121147497) (lf 8121147497))) (node (node (lf 11543879812) (lf 107214598144054) (lf 11543879812) (lf 11543879812)) (node (lf 1369121227842879528) (lf 9371720695450234617886) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 2023575) (lf 720657313366704136) (lf 2023575) (lf 2023575)) (lf 3293453)) (node (node (lf 720660063086346376) (lf 139649252048936) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93696104730989123407757334) (lf 1144008871808286764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 1062926485121531916) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 136353669906516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 116007603929096) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 801734202898137130) (lf 1941613) (lf 1941613)) (lf 3342703))) (node (node (node (lf 11208351879) (lf 13086818332) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 783720896249823260) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285601153092) (lf 5570494512) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056315) (lf 1098976173398360114) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 10200776728) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1144001175226892318) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 846751500763332616) (lf 680011) (lf 680011)) (lf 3473693)) (node (node (lf 51129237020685) (lf 11677532206) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953558569) (lf 819750793585803310) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638241445) (lf 9002893890470824935436) (lf 15638241445) (lf 15638241445)) (lf 3342661)) (node (node (lf 8486322021408760414342) (lf 711652307900809240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 950357387439915022) (lf 69823216672799) (lf 69823216672799)) (node (lf 140203773452463) (lf 127554087092280) (lf 140203773452463) (lf 140203773452463)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (node (lf 57728186064937) (lf 9150359763266782461976) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356228145) (lf 1044951121959649300) (lf 35738356228145) (lf 35738356228145)) (node (lf 136905641320661) (lf 6936777502612443775012) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1006739467) (lf 1144021518340046878) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060971) (lf 864791188308672540) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327672045637) (lf 130856044576824) (lf 64327672045637) (lf 64327672045637)) (lf 140204511772910)) (node (node (lf 1237015) (lf 12214255644) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 864783492264230952) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810645) (lf 1044923083876270092) (lf 1810645) (lf 1810645)) (lf 3326247)) (node (node (lf 10805829785) (lf 116560447045686) (lf 10805829785) (lf 10805829785)) (node (lf 34638710399019) (lf 9150539922645040398388) (lf 34638710399019) (lf 34638710399019)) (node (lf 15503777959) (lf 738671706507608084) (lf 15503777959) (lf 15503777959)) (lf 3539285))) (node (node (node (lf 872488965) (lf 756688304778575896) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 7822239225953552613400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1613893) (lf 950363985986175012) (lf 1613893) (lf 1613893)) (node (lf 8523800631) (lf 8707709970787567370278) (lf 8523800631) (lf 8523800631))) (node (node (lf 42333143932939) (lf 95668450836526) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015105904783) (lf 139646433067036) (lf 105015105904783) (lf 105015105904783)) (node (lf 680007) (lf 1062977069569114216) (lf 680007) (lf 680007)) (lf 3318163)) (node (node (lf 1253401) (lf 10603823134) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 9371756731943835041836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942147) (lf 765688906225369100) (lf 942147) (lf 942147)) (lf 3326259)) (node (node (lf 88255274414891845003001860) (lf 622664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738221977629) (lf 139646433067080) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449976939) (lf 7010609506107596963860) (lf 7449976939) (lf 7449976939)) (lf 3342691))) (node (node (node (lf 13221601413) (lf 954870333587488792) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 954849988058529820) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 1098994318696153126) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121131065) (lf 129749620293680) (lf 8121131065) (lf 8121131065))) (node (node (lf 9961448981879698046982) (lf 136352529055802) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 32439284441139) (lf 6715425577628246376478) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385241) (lf 765699906710355976) (lf 5973385241) (lf 5973385241)) (lf 3195157)) (node (node (lf 972865490711134344) (lf 11543199788) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642742935) (lf 1144008871808401452) (lf 105015642742935) (lf 105015642742935)) (node (lf 7315726437) (lf 846753699786588172) (lf 7315726437) (lf 7315726437)) (lf 3178813)) (node (node (lf 88859811120685952419553314) (lf 756688302966538264) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356211759) (lf 855758701561626632) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906726061) (lf 1044928582776586282) (lf 15906726061) (lf 15906726061)) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 116561319460892) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 94562832187420) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601103884) (lf 130856044576816) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8255332411) (lf 9002857882564526833714) (lf 8255332411) (lf 8255332411))) (node (node (lf 46731190542357) (lf 95667712540696) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864371) (lf 1144001175227039774) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810643) (lf 8560136001704948105224) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 85837127663780156267462668) (lf 136351119769646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 66524279136297) (lf 1116988373153153070) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443547845) (lf 87970460073998) (lf 16443547845) (lf 16443547845)) (lf 3539273)) (node (node (lf 31338833174565) (lf 9150296712871999160344) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117047) (lf 950362884998135822) (lf 140200686117047) (lf 140200686117047)) (node (lf 1958121) (lf 1071964474192019524) (lf 1958121) (lf 1958121)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 1597518) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 783709901938868248) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362575929) (lf 116009483894820) (lf 4362575929) (lf 4362575929)) (node (lf 136905641205941) (lf 1098968476816965668) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2885804043) (lf 810742501865848876) (lf 2885804043) (lf 2885804043)) (node (lf 34637904994319) (lf 105557411708956) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762089264516544363790356) (lf 950367286131720252) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1148555360443678910)) (node (node (lf 3691192343) (lf 622620) (lf 3691192343) (lf 3691192343)) (node (lf 103915996995733) (lf 9371810772940340330536) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832836769) (lf 6272631652368769122316) (lf 14832836769) (lf 14832836769)) (lf 3260715)) (node (node (lf 303139) (lf 589882) (lf 303139) (lf 303139)) (node (lf 67623924949035) (lf 864791189114060854) (lf 67623924949035) (lf 67623924949035)) (node (lf 13282128667113555558440) (lf 6936741465019331723284) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490135))) (node (node (node (lf 1409392645) (lf 878300893584719896) (lf 1409392645) (lf 1409392645)) (node (lf 129204361715851) (lf 954846689523875864) (lf 129204361715851) (lf 129204361715851)) (node (lf 97926681115941660810297348) (lf 1071972720797663268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712130743) (lf 855777391849898026) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797121270128132100) (lf 878307492533633076) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131404458746023) (lf 6420241643651337650206) (lf 131404458746023) (lf 131404458746023)) (node (lf 974871) (lf 1099008065611399276) (lf 974871) (lf 974871)) (lf 3178761)) (node (node (lf 48932092846101) (lf 139648580960286) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772796967) (lf 819749695416352812) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 8560054939110678544396) (lf 1990885) (lf 1990885)) (lf 3408183)) (node (node (lf 99517145063557) (lf 17046683720) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074909) (lf 130856044576863) (lf 4094074909) (lf 4094074909)) (node (lf 16040960235) (lf 7231979442191768993812) (lf 16040960235) (lf 16040960235)) (lf 3309929))) (node (node (node (lf 1105927) (lf 94568939094044) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 819747494782369820) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101460469257547055112) (lf 950362886877184042) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8120901689) (lf 1044938474622779440) (lf 8120901689) (lf 8120901689))) (node (node (lf 86871016292486) (lf 954868685058244672) (lf 86871016292486) (lf 86871016292486)) (node (lf 92487031319405306755432466) (lf 819741997492781086) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777877) (lf 6936714436824497684488) (lf 1777877) (lf 1777877)) (lf 3375385)) (node (node (lf 3959660571) (lf 11543363628) (lf 3959660571) (lf 3959660571)) (node (lf 1107989974220161174) (lf 1144008871808434220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693637) (lf 7231970430594467725324) (lf 7315693637) (lf 7315693637)) (lf 3408193)) (node (node (lf 96218610196615) (lf 864774695634042904) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638576148527) (lf 1062965519663857672) (lf 34638576148527) (lf 34638576148527)) (node (lf 69826438094895) (lf 97867272699952) (lf 69826438094895) (lf 69826438094895)) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 774708756708950046) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 1116987273641295900) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322848423038629232654) (lf 950367285460631602) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 958573) (lf 1062952873400696888) (lf 958573) (lf 958573))) (node (node (lf 83418980840614172431630340) (lf 105563317338136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 6420241649148895789096) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056403) (lf 8707502790911056789516) (lf 2056403) (lf 2056403)) (lf 3522847)) (node (node (lf 10551960982613777399830) (lf 105565196386356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524816023605) (lf 1116988373153202222) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892455) (lf 846754799298215950) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 26940786663433) (lf 756688304174596120) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015642808479) (lf 1071972719321268238) (lf 105015642808479) (lf 105015642808479)) (node (lf 16846332147) (lf 8560036937906308562980) (lf 16846332147) (lf 16846332147)) (lf 1597468)))) (node (node (node (node (lf 1597575) (lf 16643981379) (lf 1597575) (lf 1597575)) (node (lf 127554691580068) (lf 7084360455804573614104) (lf 127554691580068) (lf 127554691580068)) (node (lf 106115691421857) (lf 14161281080) (lf 106115691421857) (lf 106115691421857)) (node (lf 1117027414004498612) (lf 9002857874867945439268) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11476770955) (lf 94568939356204) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 139646432919580) (lf 61026049810471) (lf 61026049810471)) (node (lf 9003002018649834406084) (lf 1098994320172548156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 211114689232960)) (node (node (lf 10671562903) (lf 17046683676) (lf 10671562903) (lf 10671562903)) (node (lf 134702322573461) (lf 1144006672785178664) (lf 134702322573461) (lf 134702322573461)) (node (lf 843877) (lf 6936714439023520940044) (lf 843877) (lf 843877)) (lf 3211569)) (node (node (lf 1351843) (lf 16643981370) (lf 1351843) (lf 1351843)) (node (lf 35738222026805) (lf 136347495497786) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257833) (lf 1098959680723877908) (lf 15638257833) (lf 15638257833)) (lf 3440987))) (node (node (node (lf 4630683653) (lf 107212584730648) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 864774696573861912) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125357547602052) (lf 950357389050527782) (lf 125357547602052) (lf 125357547602052)) (node (lf 17114783927) (lf 6936777505910978658346) (lf 17114783927) (lf 17114783927))) (node (node (lf 9463480452) (lf 1116991674574110772) (lf 9463480452) (lf 9463480452)) (node (lf 1071952929991475342) (lf 774706002158518302) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777815) (lf 630578717843881992) (lf 1777815) (lf 1777815)) (lf 3326217)) (node (node (lf 10330573028832560988168) (lf 11274911784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638307680295) (lf 94562832302124) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990887) (lf 846753699786522636) (lf 1990887) (lf 1990887)) (lf 3211577)) (node (node (lf 6641602578041397330052) (lf 17046683724) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12886450356) (lf 116009215262728) (lf 12886450356) (lf 12886450356)) (node (lf 16040943787) (lf 765702107344224292) (lf 16040943787) (lf 16040943787)) (lf 3244397))) (node (node (node (lf 79187223900077411688054791) (lf 100066497314844) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 33538393350157) (lf 92364077334556) (lf 33538393350157) (lf 33538393350157)) (node (lf 128656485138570) (lf 1062965521945559082) (lf 128656485138570) (lf 128656485138570)) (node (lf 136905708437720) (lf 1062957271447273520) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3422724115) (lf 116559171977292) (lf 3422724115) (lf 3422724115)) (node (lf 1089971177462849698) (lf 864777994169171998) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1777817) (lf 765686706665242632) (lf 1777817) (lf 1777817)) (lf 3522841)) (node (node (lf 10671579275) (lf 98967723868206) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558581) (lf 9372062976718496792620) (lf 35737953558581) (lf 35737953558581)) (node (lf 6778560549) (lf 9002857861673805905932) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 100617059360903) (lf 1143997876691763224) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216705583) (lf 950340894765252622) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114718439) (lf 127554087092272) (lf 17114718439) (lf 17114718439)) (lf 3391869))) (node (node (node (lf 9740205152083657170948) (lf 819744752982736926) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062944631225090188) (lf 864786790262095900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1098994319501459506) (lf 1728595) (lf 1728595)) (node (lf 14020074998952721350716) (lf 8707718990081450033212) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538930286613) (lf 7822230227550390878248) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126020867216195738) (lf 8707529812508821061644) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3260709)) (node (node (lf 88521357582479) (lf 116560312827956) (lf 88521357582479) (lf 88521357582479)) (node (lf 35737953443865) (lf 7084369478396991160372) (lf 35737953443865) (lf 35737953443865)) (node (lf 7986798631) (lf 8707709957593427836942) (lf 7986798631) (lf 7986798631)) (lf 3440975)) (node (node (lf 57727112241161) (lf 9150341748868272947224) (lf 57727112241161) (lf 57727112241161)) (node (lf 864796144030826654) (lf 950350790772703252) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2007157) (lf 7010528450110397169700) (lf 2007157) (lf 2007157)) (lf 13087637548))))) (node (node (node (node (node (lf 155659) (lf 12885426211) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 774702703892070424) (lf 57728185999397) (lf 57728185999397)) (node (lf 1144019320927797406) (lf 950362885400789012) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7852564565) (lf 1044925280483147812) (lf 7852564565) (lf 7852564565))) (node (node (lf 92369178402950) (lf 89620801486878) (lf 92369178402950) (lf 92369178402950)) (node (lf 26941189349415) (lf 1116991671687872540) (lf 26941189349415) (lf 26941189349415)) (node (lf 1990867) (lf 116011630624824) (lf 1990867) (lf 1990867)) (node (lf 115457101795695841518534718) (lf 9003074060844199149628) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 954862087250813074) (lf 11543085084) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33538661720085) (lf 7822239234749645635624) (lf 33538661720085) (lf 33538661720085)) (node (lf 761933) (lf 87970325921804) (lf 761933) (lf 761933)) (lf 3227943)) (node (node (lf 855771900802154638) (lf 12214403126) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94300641405253634983526424) (lf 9150449850652492824628) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16040911047) (lf 846764700808478740) (lf 16040911047) (lf 16040911047)) (lf 3424597))) (node (node (node (lf 1597587) (lf 734173610880778264) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 9371756720948718764056) (lf 32438747504683) (lf 32438747504683)) (node (lf 1614019) (lf 90165523972132) (lf 1614019) (lf 1614019)) (node (lf 2023543) (lf 846767993437749286) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 954870334929666092) (lf 13624500363) (lf 13624500363)) (node (lf 105015105904807) (lf 136347495497756) (lf 105015105904807) (lf 105015105904807)) (node (lf 729171) (lf 1062965523690389572) (lf 729171) (lf 729171)) (lf 3260675)) (node (node (lf 12282224791) (lf 10603675678) (lf 12282224791) (lf 12282224791)) (node (lf 846776247694688404) (lf 810742495758942252) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 942183) (lf 6936723446222775697420) (lf 942183) (lf 942183)) (lf 3227955)) (node (node (lf 88253503491431971867082756) (lf 116561118134336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064438813) (lf 954868679756578880) (lf 33539064438813) (lf 33539064438813)) (node (lf 16712016041) (lf 846758097833099284) (lf 16712016041) (lf 16712016041)) (lf 3162467))) (node (node (node (lf 13221568645) (lf 89620398833688) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 9150539907251877609496) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528711) (lf 1044951123167608870) (lf 4899528711) (lf 4899528711)) (node (lf 8121147449) (lf 8560145027595900534826) (lf 8121147449) (lf 8121147449))) (node (node (lf 1171471) (lf 1116992771199623222) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430824) (lf 6715398556030482104350) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1108004269683425430) (lf 666607515399782408) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3326221)) (node (node (lf 7969714099905612644488) (lf 95669054717996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841255) (lf 94563100852268) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990819) (lf 1071933684510490636) (lf 1990819) (lf 1990819)) (lf 3391803)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 950357387037261832) (lf 35738356244535) (lf 35738356244535)) (node (lf 7315693645) (lf 93469226237994) (lf 7315693645) (lf 7315693645)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 10939367452) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 810742494416699420) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249052438445024641036) (lf 14160429104) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1040507) (lf 7010609522600271380530) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (node (lf 33538930286643) (lf 86866653675550) (lf 33538930286643) (lf 33538930286643)) (node (lf 679963) (lf 1044909887320424456) (lf 679963) (lf 679963)) (lf 3490077)) (node (node (lf 10478020865789331144716) (lf 11677564974) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558553) (lf 7822239238048180518958) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443613413) (lf 9003056020057410568204) (lf 16443613413) (lf 16443613413)) (lf 3375433)) (node (node (lf 8486322024707295297670) (lf 711652308840333336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216607263) (lf 78070896066574) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144045712696983726) (lf 134151156957240) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 1597512) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 9371720692151699734552) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592313) (lf 1062965520469164052) (lf 4362592313) (lf 4362592313)) (node (lf 136905641320629) (lf 9002812838871671652388) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1812045835) (lf 819747502097350696) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 100060658843676) (lf 34637904994343) (lf 34637904994343)) (node (lf 64327672045589) (lf 134148203896888) (lf 64327672045589) (lf 64327672045589)) (lf 140204511772862)) (node (node (lf 1677910035) (lf 475164) (lf 1677910035) (lf 1677910035)) (node (lf 93091568025198314593337364) (lf 864783492532666408) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778319) (lf 1062937482385784844) (lf 778319) (lf 778319)) (lf 3162411)) (node (node (lf 12953329823) (lf 136351656640566) (lf 12953329823) (lf 12953329823)) (node (lf 33539064487979) (lf 1116992771199549494) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076870068535266164902) (lf 6936714443421567451156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359063))) (node (node (node (lf 1409359877) (lf 783715955561054232) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 9150404799263056248856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734412161093) (lf 950367284521107492) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712130803) (lf 8781496947082539794470) (lf 16712130803) (lf 16712130803))) (node (node (lf 42333143932933) (lf 864786790463569966) (lf 42333143932933) (lf 42333143932933)) (node (lf 131404458746027) (lf 136347495546908) (lf 131404458746027) (lf 131404458746027)) (node (lf 679959) (lf 1071984268823871592) (lf 679959) (lf 679959)) (lf 3350935)) (node (node (lf 31337759301653) (lf 10603839518) (lf 31337759301653) (lf 31337759301653)) (node (lf 1098981675319459988) (lf 819749694074175532) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 106994141370981130044981282) (lf 6936741460621285212172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565)) (node (node (lf 88255274414894044026257412) (lf 639048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575925) (lf 136347495546952) (lf 4362575925) (lf 4362575925)) (node (lf 7315742763) (lf 7231970434992514236436) (lf 7315742763) (lf 7315742763)) (lf 3178857))) (node (node (node (lf 11074183301) (lf 1144021517937393688) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 1116979577059786780) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166948361) (lf 116009885630506) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528306077753) (lf 134148203675696) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 96217938911371) (lf 105564055601216) (lf 96217938911371) (lf 96217938911371)) (node (lf 92484965266054652776169490) (lf 7822230222052832739358) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120901705) (lf 87970057420808) (lf 8120901705) (lf 8120901705)) (lf 3227925)) (node (node (lf 972865490711117960) (lf 105564659515436) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135802505322663) (lf 94563235102764) (lf 135802505322663) (lf 135802505322663)) (node (lf 7852597349) (lf 1044912086343680012) (lf 7852597349) (lf 7852597349)) (lf 3309885)) (node (node (lf 88859811084653856798556166) (lf 774702701744455704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211743) (lf 950363984107126792) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676909) (lf 1062942981286101034) (lf 15906676909) (lf 15906676909)) (lf 3342709))) (node (node (node (lf 1122313) (lf 139648916504604) (lf 1122313) (lf 1122313)) (node (lf 130304812884139) (lf 94563100622876) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028197556295) (lf 116010422566962) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114816755) (lf 855787287454646328) (lf 17114816755) (lf 17114816755))) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834789) (lf 1116979577060179998) (lf 33538661834789) (lf 33538661834789)) (node (lf 2056413) (lf 8707709954294892953608) (lf 2056413) (lf 2056413)) (lf 3440927)) (node (node (lf 10478164998020038557708) (lf 139649654702126) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 66524279136281) (lf 1144009971320029230) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547813) (lf 1044923084010487822) (lf 16443547813) (lf 16443547813)) (lf 3375437)) (node (node (lf 22542605918217) (lf 6420223625954293252120) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691307167) (lf 950363984509779982) (lf 106115691307167) (lf 106115691307167)) (node (lf 1941737) (lf 1099005863165591656) (lf 1941737) (lf 1941737)) (lf 3244417)))) (node (node (node (node (lf 1138823) (lf 14228414548) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 7084333434206809341976) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362575921) (lf 116009618112550) (lf 4362575921) (lf 4362575921)) (node (lf 136905641074869) (lf 7010609514903689986084) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5033517067) (lf 878300894926897196) (lf 5033517067) (lf 5033517067)) (node (lf 61027123601455) (lf 5100748828) (lf 61027123601455) (lf 61027123601455)) (node (lf 102762974726248130400632852) (lf 1044951124644003900) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1040505)) (node (node (lf 3691241495) (lf 639004) (lf 3691241495) (lf 3691241495)) (node (lf 134702859460787) (lf 1116985074618269736) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810593) (lf 738667307924226060) (lf 1810593) (lf 1810593)) (lf 3309867)) (node (node (lf 319523) (lf 622650) (lf 319523) (lf 319523)) (node (lf 94905178124558541550665754) (lf 9150449851752004452406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196222757367775272) (lf 846758097833033748) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539287))) (node (node (node (lf 2483134469) (lf 819744752580083736) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 1116976278525132824) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 97926681115943859833552900) (lf 1098994318561935396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114783987) (lf 882798990016774186) (lf 17114783987) (lf 17114783987))) (node (node (lf 81000834017453136196747268) (lf 107214463926324) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038938879508502) (lf 1099009165123027054) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3211529)) (node (node (lf 10330428896601853558792) (lf 94569274638376) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772796951) (lf 7822239236948668891180) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876163) (lf 8707628891700623392780) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 125906229469349) (lf 639052) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094009373) (lf 950336496316022792) (lf 4094009373) (lf 4094009373)) (node (lf 15906726059) (lf 8560145015501272629268) (lf 15906726059) (lf 15906726059)) (lf 3342697))) (node (node (node (lf 1006706695) (lf 107213926793244) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350181) (lf 92362869375004) (lf 33538393350181) (lf 33538393350181)) (node (lf 12101532535098123534344) (lf 950363986388828202) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 113643491687329514818043960) (lf 1062952873400696880) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 95667109314694) (lf 954870336271843392) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617462112403) (lf 819741998432305182) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711885013) (lf 747672308155727880) (lf 16711885013) (lf 16711885013)) (lf 3408153)) (node (node (lf 3959676955) (lf 116559775957036) (lf 3959676955) (lf 3959676955)) (node (lf 1107986125593821334) (lf 954857684640317484) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7315693605) (lf 8560136003903971360780) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 127005338443943) (lf 83567984214040) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576148511) (lf 1071972718918615048) (lf 34638576148511) (lf 34638576148511)) (node (lf 13503584176538450182190) (lf 10737877040) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3187075))) (node (node (node (lf 9740061028098481635332) (lf 878296495940796446) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 1144008871808172060) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920488879339945998) (lf 1044951123972915250) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 958525) (lf 1071960072789655608) (lf 958525) (lf 958525))) (node (node (lf 83418980840616371454885892) (lf 10201137176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64324987412517) (lf 6641611585233067819048) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728667) (lf 720657313635139596) (lf 1728667) (lf 1728667)) (lf 3178789)) (node (node (lf 10551960982613777399822) (lf 12080185396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 31339638497305) (lf 9150539919346505515054) (lf 31339638497305) (lf 31339638497305)) (node (lf 7449944167) (lf 855761998687174670) (lf 7449944167) (lf 7449944167)) (lf 3539277)) (node (node (lf 57727649128487) (lf 7084306412609045069848) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551833775) (lf 1098994317085540366) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443662515) (lf 765702099828031524) (lf 16443662515) (lf 16443662515)) (lf 10940039198)))) (node (node (node (node (lf 1204363) (lf 16644595832) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 810731500642664472) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12953567420) (lf 130856044986478) (lf 12953567420) (lf 12953567420)) (node (lf 1117027414004367540) (lf 9003056033251550101540) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 13624254603) (lf 107213927055404) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810447) (lf 105557948629020) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117540287063797563540) (lf 1044951124778221630) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162371)) (node (node (lf 10268893319) (lf 92369580261406) (lf 10268893319) (lf 10268893319)) (node (lf 103915996881045) (lf 9150539916047970631720) (lf 103915996881045) (lf 103915996881045)) (node (lf 876645) (lf 7010501415318493364236) (lf 876645) (lf 876645)) (lf 3244337)) (node (node (lf 1368227) (lf 17046683706) (lf 1368227) (lf 1368227)) (node (lf 35738222026781) (lf 136347495530554) (lf 35738222026781) (lf 35738222026781)) (node (lf 136904835915945) (lf 801722101290909716) (lf 136904835915945) (lf 136904835915945)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 864780748853870616) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 7822284261949826400280) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1026937276495052932) (lf 116009617260582) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781943) (lf 846770192461004842) (lf 16577781943) (lf 16577781943))) (node (node (lf 94567463469188) (lf 1116999922052169780) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737416622121) (lf 774706002426953758) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728711) (lf 6936606350433440595976) (lf 1728711) (lf 1728711)) (lf 3178765)) (node (node (lf 10330573028832560971784) (lf 11274928168) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93694038668630720082395158) (lf 94563100737580) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990891) (lf 855760899175481356) (lf 1990891) (lf 1990891)) (lf 3227961)) (node (node (lf 8412526040113757855906) (lf 14227767374) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12886450348) (lf 950349690455752712) (lf 12886450348) (lf 12886450348)) (node (lf 16846250155) (lf 90170691289124) (lf 16846250155) (lf 16846250155)) (lf 3309933))) (node (node (node (lf 9597689991) (lf 10939219996) (lf 9597689991) (lf 9597689991)) (node (lf 59927477755949) (lf 954855485616750620) (lf 59927477755949) (lf 59927477755949)) (node (lf 42336231399437) (lf 1071972721200316458) (lf 42336231399437) (lf 42336231399437)) (node (lf 1121531563521933528) (lf 1099005860212703280) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10134659219) (lf 116561319460940) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 86866250907678) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711884953) (lf 74770549178376) (lf 16711884953) (lf 16711884953)) (lf 3375389)) (node (node (lf 86871821664394) (lf 100067235512366) (lf 86871821664394) (lf 86871821664394)) (node (lf 31339772813353) (lf 6715425586424339398702) (lf 31339772813353) (lf 31339772813353)) (node (lf 15906709733) (lf 7231979437793722482700) (lf 15906709733) (lf 15906709733)) (lf 3227973)) (node (node (lf 6715398561535624495238) (lf 6420178589958019465240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216705567) (lf 950349690858405902) (lf 69823216705567) (lf 69823216705567)) (node (lf 16040911023) (lf 129753110380592) (lf 16040911023) (lf 16040911023)) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 878301993499017246) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877763674252) (lf 95662612267036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 696403) (lf 103359663538232) (lf 696403) (lf 696403)) (node (lf 2089087) (lf 9002866895261339729980) (lf 2089087) (lf 2089087))) (node (node (lf 117110136316053) (lf 136349643374616) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325524332597) (lf 9150395800859894513704) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 738678309214519308) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 105014166282391) (lf 136351522422836) (lf 105014166282391) (lf 105014166282391)) (node (lf 66524816023577) (lf 9150404814656219037748) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040927463) (lf 8560145012202737745934) (lf 16040927463) (lf 16040927463)) (lf 3457359)) (node (node (lf 31339370061861) (lf 6420241640352802766872) (lf 31339370061861) (lf 31339370061861)) (node (lf 1144019871287656622) (lf 950352989795991572) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7852679253) (lf 8707628904894762926116) (lf 7852679253) (lf 7852679253)) (lf 12080930868))))))
set_option maxRecDepth 524288 in
private def p25714 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ee63308583098d3ede0788f3c9f6b18c432e473781e205a21a2c6ef0e6e0d127d9c72b0d57002c3d186aa9f63157c2a44faf822204ea04fc51307ca027a3c5c51307c2027a3bcc7a50f15019e03380d6827f1f9c3bc4137827e12ac09b4fad831a3e4a7d5c47f099603c43028505092d115e22184569f530afc1e6841a9f4f17843484fa5897a131432e4fa3857e39227c7c4cd1f1d335e711821119ad128624184a09f43142c0758f831f3f3dbc09d4f9d88fe03b47ce4ee382aa0e8c075816886a703c428286051e790d461a884c506a51c463888ee305813e7630084969f37142c26986011ec93d562788f549f330d0c7cbc3970e6b1cd43a3c7df0e8d3e5623f842f09253e4e26e851a8bc7178c7c8478f8fce1e3c25b4f918c6e18ec2a447578eb21d5a3f6c7ed0eff1f1c3bf4f8f81da04ea748c62906c63a427c6c36f0a0a03b47c5c6011e853e262628184829f0b340a744a181fe12827c3c48709f93e1631a865c9f0703ac1da81689f0315940df4f0989063c2237ac7590de93dfe37783430e6f1f5439b46d98faa1b627bec6091e851f2e3e887ca9ef718c426d865c9ef30fcc0c284fb0d1d3dde338866f0a913dd624184a0893b120c24e4f7382aa0e7c0b44f7182d23dbe37086d69e5f05440888f2f02e93a7674e813a9edb04447a54f6b87f602262f08692810f021c00680889e6f168479b45e58bc617942a44f398c1a184c26d8f389ed30fe41aa4f678c1e18542a44f6581da3cf623f8f3c9ec719847b0c5610c453d7e1668e669ebb17647adc5dd0a913d6626f81489eaf0fac7aac12703093d4e26f8f349e87133423f8f429ea304f417e81389e9f143428d4f4d82ae19a42898117059a0f5c1cb87470fbe1bb40ba4f398c623ce23eec7df0fb93d2e28983cb02ae05d27a4c2cd061d3d1e22c87858f0a3d163ef87688f0f1f543c34f43892e04ec7a0c7850fbe1b5a79fc7850fbe1bb279ec4971e771e1c3ea86e302d13ce63308f378c62166c2a486710bb21a3279ac121029116ee24186130b761522379c7a50de51b863ef86e09e67048431e83549e6305447498f2f82d21bae37587e70dbd3cb63188f2b8c2e163626b865c82bb05740c241ab807e06aa2c5c58d0b16131a794c63d0d1d3c9e2a7864b0b251abe0cf858d0d5d3c9602480c29e4708cc2a44f218dba1bda78fc56d0936189257bc6f90fb21c741624af595ea2bdc1dd8afa9e3b3b8c37c42a3867615ec1514f178b0a3c5a78dc5670ba13bee05284fc818b068c77d40c18182003c0624f1989be052a78bc06503cd3c5623185ca9e27068c78947038ada187214dc05b0536065438181cf0a3a14940d48f051e1d1c0e0ca87030e0a1f5c3ec86f70e2206a428f8f0e9e27038c18e8ec49e2306542a9865303520e0c37c87d90e793c3e04a829b04593c362bd85d69e1706041fe4f098a1a1282151c19503da0a8c0e64f07884a118c21b4f058e1e1bda3b1c7a30ec53c0e77086f69e03109424884349dff068c29d853f03ce00641714efd82c63be277dc017003e079c29e82e29df302340594ef780a2126c08447cf8b9a1522357c06b03c9198e35787ce8cb7196c25d86628f671f443d9440b83320e342058ece9deb015401446c18fb21b0275ac7130d4a3ad234fc69f00153bce1548065047614ec0f34ef1852e0b0a777c197066a0b42776cedb058d3bae2128559092210da774c19d009e0c7c0e247238482174236ec7d70e451ac609e86b10db91f3639387d10e251d363a687228883109c220476180d6131a3a6c7d70e991aa62db85d08d4303742f9819b0eb61d8435086a90e461b443e682d30c160dbc07a4eb98b5e066404884631d713b9e03281e29dcb1b04771c7d90e393ae675c822c8f831abc3e04ee18fae1c0a383c19d00a615c40e146a58d4a1c1a3d6c52f0d5e1eb276fc42900ce161c2244edd85863b6e38187d70e353b6609483589d77067475d4ed7881a0b0a76ac7051da71f643884ed181ba0b3a394c6a90e513b3e0b1809104a20ee4114870f0e991afe38786be8da7109c0298571087910fe21380530ae210fa356c6ad0da51c3e3eb870e9d9b1c14392c7d90e493b2e0cd800500aa0b4c19881e49d4f066c0fd83351d4d3b2675a87030d421ebc2c94ea79d4e00141694ec78f7e1b163d186c48ebf1f443af4ec58bee0b82761c19d00a615c40e04ec18922282a75fc7bd0df71f4437d4ebd8aae00ec0d74ebb8ade17dc170801103891eae35287ab0a5d3ae62e5870f0fae1ee275bc5770b253ad60cc805b0536073a06dc7e70dd5036606c801701b539ee4bf8609138933a667484510ca639ea759c5f70ac2186a674c6530c9633a2758c0a30b6e08fa3b5c7c70ed53abe24184d5098d3ab626d851a8bf317e40d1834b05c53aae74b818902ba00a2754c41305ce0e02753c57903a116ee2dd85b909f916663ef87848b2f166428e85969d4b1e1c3ea86e29d47116c2334ea1898e1a2427e45fb8bf60b8266bccd719be07ec6704e9f8b7a08fa74ec6eb0fce1b5274dc4df02993a6631f8548829f05541d18396828b053c25e81449d2f048c0ad81889d2b0adc0f34e938a2605447474e91859a0d0a747c3cf013d3a367478e8d172e0d845c34e8f948228bc1ae8a249d1b0dcc1b38b7e813f045c0ba409b8136027c27e4e8b832a06aa744c0490179) (q (ReplayFast.packedGroup 6 0x1ba47e89075078a1a3c34987fb0ffa419a7fcc4c91ff13cfe0ba8f3f092d406626680ed0a0a18c483e90190cb941ce4a59073129941fe8398b42a0fb1e343748fdf12991ede05187b6a0f72cb41b08b3aa0f3161409481e2a0ef0e6c20f50759fbe2d12839c3ab07ae1f5a23cd00708f141c61b08f42a0df0fa420f4f5182723d4409e82eb072d41b67ae868ca0d715bc30d45a58b4a196a7b1c63d20d23d8c7da50698c6a3ed41f686610d1e1a4c30a90678afe3dda832c68f0d263ed433086710cde418e2bf85610a9141860ab83db02ed417e02581c4a0bb074c10e505b8ace41662da8548a0af074c110505587da3ddc347501b82ae406a829c7650e0141462b4843ca0931a3434785d3078a412423c409f82a2027a827c15102e93fde22484c688db124c7fb846ca09b14047518ff70925412e3348794a0931e0437a8176a08f187c30480f1076a36ca822c6b30fd5410e29e861ca08315b421c503f8bea187281ec11f010940ee090814ca073116c3ca5037809a10ea81ac4c5029140ce2b68440a063110c779502f89be03462d38660819f033c06880288eb301943ac502d8c621a32815c5a50a9140a62b884409d670c9c759832ea04f13140a65025823a0532811c1b5005140861eb81571fd93d3e26a8f4ea03f018410e501d87f206127a3c42f0a023d1c7e0501b87be3f4280cc5fd092d405e026843ca02b1f9c1115013813202fa808c599092d403e2d3865a9e233c4424b4f698a0603bc30484968c7f049c31e8f6883b7076c31f858ea01b11a4372c7730dc9402e02f8082a013020c00c810288ef1a3c34683c50ba605e423b90078efe1bc2274cf41026d11ae274846a8f4316b42a685950b961e843d850058086020a801c01f0205400629e861a88b311643c2c785092505ce377877d02e53ffe02080bf002e020a7fec44308e91e6e2c9879b0f613fee023843a8fdb0c8411144738fda11ca7fcc42f1f8211947fbc7730f113f66280842f1fb23f027a2c4531e8a11927fac5910cbd3fce2b6843c8c4b17f42e2867c8c3f189429a861e9fe33a2c7f3cf1d05913ede27484749f071e1422a4f658f1e1e0a765c50901da3e3c2178eca9e5f158c21e4f119e8204e2787c1d306b13b660ec8ed89e0f014c2b881c49de7116c2394ed1863208541ab4ecf80a210f2765cf411f813af62e285f09d73158c21c4e958d461b0a3f3c043008e127a031c12900c6131a2ddc60d0b7505ce28781728fbf137c7ed47d98a0a3eda3ebc5131e5d1f562828f648d430bb435047d3840e3c423e8c19f1d951f1e0cc8ece8f8b142c7c147c384aa3ae2205c289081517e600f85f88f770c2c7f341ab8aba06aa3dbc1a11de51ea60cb8f0e8f4f155478347a583363b423d1c1951d7905de28981768397065c0e54759833e3a52169c19b05a50b460cd82d085ab066c16a42cf83360b3a0e7c197039d07360cb81cc845b06641164229833208a2117c199045d08ae0cc822a886710942194435884a10d221bc425086d06a60ca81a8835f06540d744758a1e11d224bc47f092d124e23f8492893311fc24c417b8a2605ea0bcc51302f11a1e288868688f7143c23d44798a1e11e2239c50f08e511de2878476835b06540d641a7832a069a3a5c7590e951cce3ac87328f2f1e943cb46a78f4a1a9a373c7a50dcd1a8e3e886a28d9f1f4436746b98fa21ae239fc7d10e7d1e6e3ec879a8ebb1f643ae46cd8fb21b3237cc7d90df11e863ec87ba80bb1f1c02e47738f8e1dca359c7d50d651e7e3ea87d28e5f1f5439747938fbe1e4a3b8c7df0ee11e563f387948e8b1f9c3a247518ea21f123cec7510f6d1d963a887648d931e8c36446bb8f461aea3a0c7c30e811b463e186d08a5f1f5c297469f8fae1a7a297c7a70a5d1e6e3d4852e89d71e8427547998f3a13aa3cbc79f09d51e563cc84ea8f271e6c27544b78f2612da3c8c797096d1ace3c884b68d4f1e5425b405d8d660172005c6a700151a8e351800a9fdf15e40e8c19703a13fb608b81758a2605d2747c5131d1d3f2626f8fc89dd700f47754f17833e3c5a773c19f1dcd3ac60d08eb09d8b068c7624ebb86363aea2fdc1a30bf53a7e0d08e9e838b06740e241c3833a070a21cc427087106fe0ce81be838306740e041bd833a06f20f2c19f03c9079e0cf81e6846f068411b41e3833e078a0f0c19f03c1077e0cf81de894b120c252449f8906127a251c48309451176215845c8877109c21d443d884e10f2224c429089108fe0d0823e8473068411c423d834208f211dc1a104750b860d182e085c7068c17142df83460b7a16ec1a305b93a6e0908e9a9fd70f147e8417382e613a423a4fe987f23d527f3c305061a38427f2c7470dd93f8e3188f6a9fc318c43304fdf8a1605541d581689faf18247eb47758fc61e943ba4f459e8a1dc27eec12102953f6e318865d0cc2183c79b4fd98f0a114a7cec4d30a163e727ebc50b076a3eda7eacf71026d3f4e0c681489fa3144c08881749f9f14140768f729f0306747c0449588fe03b47b98ea509293f3603a837d1f951d563aa841a8dd31d643744fcb8a0a03b409b8f6f1ee53ea603a895086cb0d947d447278fa21c9a7e4c6350cc13f1e33583d9029d3f161fc8f289f8704fc3b34fc188fe12527dfc1930a353ef60768f428eab1b843aa4f3d8a0a3cf27ddc4df0cb9) (ReplayFast.packedGroup 6 0x141479f513f82aa1f5289ec4d7093d44ee26f8485085218d409084c6a27304747ac5137874605540b44f3f81e2054479f5135824e0d62899c1b1044544c626f8fb49c5f39dc19a8e2ea25f096c724512d8a1a127a24dc49b0881406680c80df001a040a815c59f20551f5626687d48b7315fc2dc8548a197136c31890649677255406589469573028c2de90ca90eb2cec43a8ab8a2570134894c5690881177e2ef85db0a912c4e58986011621449e4cf83d7132144962e185488ecb016c3b24f219e420b52040c061010142de02590b6a247027411b51218aca012c0e0511f9e0a434a88ec21b126d446e2f982d4a233055c7e851178aca086488ac0450381442610b9108a2271bfc888c6bb00ed433612390cc9dfb00d477e510fa0de0792843c36b210d44362c281e4a2170d1c19647c38aaa1f0a884c58500c20792883c5af0459441601b81aea20716240f0474f8d8a1d3a880c043010943fe03081e2a1fb018487dc58503c543e602b8076a0eb41d433e50f7866a295287ac2a704f10f661f283d915b943ce02c90dca1e3089413e50ef80c216240f150ed87220ccc16850eb86760732874c05903a1439e0308217010943962d8822c8b2b154c2bb85950351438e02d82a521b943860308028a1bf3b740e650dd8af6073a86dc5b1158943660518e9e961329641d58b08a1af0a2c562cac5058143562c48ee6a1a700dc0d3434189be198217ec2fd0602387219fc341096a0cfa868c0a3055208ea75fc55721a23afc2e550cd81224332868c0371d15433e369843d008e088a866c5b1051a0b14562cac504593b6e02d8edaa1970ac411d4edb8af21d9614882c51db6073a35ec7650d79432604882870459431e8638d9f060e382a863c2f105de36321a1c3610685428e33483d70a1605447f686ed0dc21d1c3ee816b0732095433e48dd91be23740144eef89ba06440a44e3d8082428a6fcc563008e1102236c4c908d9028607080a10051352e69e8e0304ce395a695c239047e02741414d198be63bba4f9c0471e5d0de61bc836306f627ca125cd19049638f41318d2a8497092c1268d4a9a3337e470682511a31431619780e305c5430e3258491163d43060f881a8a17f003c00f8104a17b003400c8104a177008c00a80c2a173011485bc56b038142d63298d4ca167194c71f50b183160612857c3a30fb106fe2b781bea15b243c05889968e67181439950ab816226227d5c2ab21511cce7d580f106231e343998310a15316f411c508f95a2423c56d47598eb242a470783051b1542a618183011b491d667328d9f061a382a1a9c4cb06a5138e28480b102d905be2c4875882cf059c271816ea14f18ec7bb44e589ca1aca852c04d2147026405e50a1813a02f284fc04f00a6127a84ec5390026151c081861d1ee9426e24e8f7500a2040a84cc5e10d261a4425d863b09de127c7ba856d1eed425e2c581e687c70f8c23950958092013424f44738baa110c22d84730d0d424e7c886929f1b012c7c650918132035a2f1c68f0bc61a422cac5950f3a1c027a6c3a51e99048e0ad81230309423e1668ae2a11b414c219430f9f5603c41d182cd061d3e7e35d87b49d233e7c77146f39d221bcc8104e9d81de3a72845c11502222b32844c60916fd421e07684cd02a21cc2521c4cb099e290a842c69713b93e2608a811114913de67c4851b097612f47bc4f8989e213bc1f98f8907e61a3a7dec505022a3ef2841c1511fa13a4608b8e908e971d2c3c84b5d81de2d7239cc45d09f91bce379873888f3032c23c817aa0ff0e946d9446d8a0210bc236507d87b6284a748c3d71d2141d63cb87e29d3b140c7a14731822e3a747f6430f8e620c3a826d04d20fa41d471982631a5141f6121825904ae34ba83ac24b049a34f2826d04d1c06345c1288df6a09b413468a825d1bf541ce121825b04ae3912838c24b049e395a826c247048a347280cc0df025540460278feb8ade07127d4c1111d3a3f422c1c501092d16062c18581098d3e362b5827503893e2e08a813a9ec710bc7e04f49899a3da42e487870fc219f25aec50320e12d0e217904c965b025414582288e631de43984735874a3d221a1c115059a0f643168fc70e6a0d0a562ced30e392aee0aa850b075605aa373c6e712ad2ade1b08fa08dcf23ac4a7818f0dce241a43bc5d30be11b9e4a786e710ee2adc55d869715852aee4a784cd1fd618044ac4ab789b6420431a85fd0cc2169c49b8921099a03b428281111f523c4243bc92102a21334076850510ee40447e8487787ca21d61ef8b2e8dcf03b428286e715762adc83a8ac510ea21dc7b14abb965a03b47ce878d20f62aea596c15120f92ade5ae8ac30c7a0fb45a18693075617843eb83db16491b9e7c586e709b62adc5968ac510ea21dc7ed4b2d81da14148394ab781da14145968ab920e22ada596c0ed0a0a044480c8b2c9f1703b42828f8d1f162ae27c6c94b02223e32373c0ed0a0a2ce483f8ac282171b9c3a44107821600440835071822a1824838507b8dd23f7a7c5c11506de3e2a7bec58503cd2cb683d8f7d16593fae0a880ed0a0a125c3ea87830736036c7f5841ea0231f5c376867720213d8e31e83ed0d1e19bc26d8f62a103136c7c25075a0ea256283ecf9b0756253283ac151099a03b428284db0c6a197433085fd0ac2125c3c1878d01b6))) (q (q (ReplayFast.packedGroup 6 0x1424784914901ce10b43728166a07b052481e8144a24309c489040f381ba03ca921c56d202d490600c801f01ad0386070815ea47f028c11f50e98446087403081e68d7b3b8436e90e90a4e0b4a219c55108a201ec35e8432a47b08a476a81cc837b19cc13f81bc814305340a4805f0086028291dc045247315940e152378912120c084523599121934658414789b203f40a352338bee0b72918c157022e0f5c0bd51a3864a468a917c057005a01e26a5c00f01ad34766a58d1c8943136425050eb83e643aa916c5bf047939969168e0f1cda0bec732522da45a38741748e78a45b0b9c1778e14a4570d7c0e482cd1c4941961f6863d09ae419290cc623227a18726a4c31304d64864170801f1a9148a601a81630165489e02d8291039d38067008e1303ee37ca6c6cd8d05f238526a5d2271a96095c12c8d589a97489c6a282631a95489e132826704b634f268ed2271a3a345c1348d4a9a3b097c68e52279c12348412e8e1aa44b162c7fb52238b7e08e2910c5df0be1487e07587d6a43b120c243862289cf139c0bd521b823a06340c352198022003c135823d0a7e0b8290bc26d22f948566d38dab06123632857c155215d484e318902e8b831a644a7423b8b8208ea3d8c7b1065516e62b085b8a32b0d4429e86392329484607687d6a41f055c1e581769f4f048431a91609157068c0cf835111553d8e1f88fa69dff13247b140c5868e0a9c0628eff047d4276012909ca1470edc85143e38c5a0f8a55bc115156d116626484589d97133476550558c7a4152788c4cd1e21483631891aca0af17dc3114ed987d2417482b8ed9008a020a905c609174548262f0902c9a3b098468e52078c661982902c489090e0b7a901c59b0a91470e81582229f6f168432d417982f205dc2598fb6a2db2d540d88b1ca0d7470c14047b1a0d60c9a031c063010907560d1916c80db0754036475d8eba1ec2900c63d07da1a4a813c4bb204d47fe0768496a3fb004c0128102a3f70e9c8ee51f98da612928aad1550d1d47de0188557035947d602781088937014424d4b65879e2d92110c2211da2086a8f9c48909f947c624f8ff31ee947be0d1819f06b547b60fa90f29e97036c7a551eb888611523c5c5690ace12721a2c11707c21e2c0e48344a3d3012408251e78ba640c28f2c68f0d1a17841fe51e388b6412a8f0c3ed08413f967f28398a3bf017c01447c98a5e1f228eec509016205aa763c0b51d8e172a5b2c3d316c91e5e3cb8748a3b7154c0d749cf85aa14840d749cd939e06c44e651bf885e46fc81851d9a12a02f2372c45b0dca119a6c0c0cb1b0147560738f3ca39b17848e64703893e1c0c7ba51bfa37e47528ebc42f23ab132c2808492a3a715a421c46578886195a8e8c5c108b93c2626a8f08a39f135484a9196a39b18f41fb8694a39718f41fb808883a7074c10d51c98c7a1a328e3c7930dd9471622d886aa3870cbc2b391509eff1aac385473182221cc47f682f11efd47061128278a37f1dfc3c44ef388b604fc3ca84ad1de546f629c85470c3946ee29985cf047e09f28dcc5cf0ade09f28dbc04b22f5410e2989042a36b39e41838e14a18f431c7088e6305ea369a8d9c5370a8a18728a1c5450a8210ac8a151b18132034a8d7c2a70439034e02f80d2a35b0fc404451ab887610e436980470ac6088a8d4c5eb0d19469e22d8443234b1acc3cc51a3809e070a8d0c2ad1d61467e027917ca18b4314194519d81c60b828cdc6d3229146660ef81e100d2162a8cbc4d51e123fcc896519583c601a41aa51938fce10f28c8c5b70479463e0ce81a104f146360d882788ce715ac0e145f58bea19ca8c5c5330a7e187281fc5f50ce614cc81f5127a24e0f7c1f289829e530fb479451898a6614fc30d474d8e9a0ee28c3c34705c546161a88359024a0b828c1c34b0692131a8c0c63d0d25412e289904aa2ff16dc11c517d8ad6071205fc09d017d45ee2b781c2a2f307640144ebd8b223af280fd01f044545de1ed9118a2eb0fb420f5173a26606c480fd01f010545c60308084a2df15bc30e516d833a0c9a8b5c2270731051e3f38146a2d3003400780d2a2cf401c23a51658b3a168c7bb51639c1241c471d50358c0618045c24d49847a14cc0e245838852121426343118622160a67ccd49092233e208fc4bb206901b608f806ca2c3068c0cf8356a2bf130424382e106ad21b67298e590922365a435c47f0a021e4a3c2c86b10da00a203ec78508a501ee03d800100f9412e0ab904a9e1f0fdc31e81211e1d42b619783270bee0b8a7b1c5011ec5165610185949d7f099c75f4edb83ee3b6a7ecd0ad12993a763048e9c9e8f13247a3465789923f621ecc4d30cad0f461e883d8a193091c864515d8776107a68cc2ed1a3143062a990c085fb0c1417e5071848641c224dc56d093542c608e90b09487134c521501d824e40727b4c4cd1ed106ae0ca81aa8f4f00e43d3512d89aa44b27bcc18f1ef140461929010a2b73b7c757515982423bba8abc1911e9d455631d86371eee3d74348515381b6144c3348f4b02ae12be2578794a2a30cbc19385f70c35195e314836f0cad3ff622d8ffca29f121421484df0c62131a8a6ce751a9a118c738514b8c06180445d514989aa143424e51478776108a8a2c6310681450e33984fca2831d646d582e91b2534ae695827a9e7f) (ReplayFast.packedGroup 6 0x17926fdc5630cb10f761ee85d50cd61a1a050c11d0141362e2b791a286a3068c0cf83509b03001c001833505a62ea629381d089cb15ec2d8829d249911ee378877f0dde144c22180cb09ca11ea5c3c63509be3f2432e856120ad047e08f902701ce01bc7a34b6586fa03b403a84e895930f1404489a6958f0f3c1e58b8e938f006c01080d6937326fc4dc49c5937e2b4236dd14b0db526fe301860915e5269e4d389bf15aa0f2456349bf878e0f3456449b98c022b3a4d3c3cb16c9238612a8df6917f39ec300815a8ed740d45d48609170d1b6e4708609117d189e0cf81a10579115e31a8f2a8273110c28784d108fe03b42828f11027217f436a86db0f1e1dac3138ff508ad266e374879080c73a6c0908f59008618d426e8ead205e13b4031498da44642a4346497d92fa41cc8388e3292fb380c70d82491bf525ae266811102a203c490f8fa905fe3cfa4a0c01105c51eee90a87bb236924c673c82f91b4d0c261848e0a85e70bcc732491992320bb41818e0c9233384417b8e6288b310bc22c48fd875a05447eb8737103312ac7a586de8e6f141439b481789be18c408e818d1f2613b427784f1098e40b476f81828fcb17b491545a18c6a0d52256c3b723b90e5e1db81758b9235620adc4ad134e056c0ba83bb08460e5c4e3899b095a269c0c7893107be064447e91190dda1f743a386e112320554335815b02ea0eec28583ab15763f7c3c083990156039c2d046af82aa0eac55d8399015647021cbc4ad134e056c0ba83bb13363de449886af09de3ca44c683d70fca108c0c883968fcb12b44d3815b22ba05d2357c4ad134e056c0ba83bb0d5e25ac3bac3f1083d1abe25689a702ea056c8ae84ad134e3de4498899b07b649141cbc8fd095a269c1f6898d133619a47bc893102ae056c0ba83bb20422464376850b07561f5c37087470fba039c55d8399072e02ac2d0c225059609fc312832a88f3110c23c41759232255c4dc80b10b920304285899b095a269c0ba89c50d2e271c7bc893102ae0ea433491dd0dbe1ba406d87e5204219f44c6864d0c960fb48c08d4f0bd235420bac95702b6266c25689a71032205c26d891902ea063c49885a1138e3dec83485fd214626322d0c4ad134e05d40c888fd031e24c44cd891902aa255c1d4901b24ba1bb20bac9191336255c1d48669137203042e480b11a1e255c48c89b90162172428585ef137e196c22d85fd08d21dd433e415b895a269c0ad81750b420fa435786350242137c7dd902f06b20d547628f1303ba0044042814a8d5f246425689a712fa23f408380eb0d5e25046c5808706ee331a357c6350b4e3b622d0c15b02ea12b44d385a112620fac35745a192d605d40ad863512fa266c1ed83a51b0223f409084df1f760d04817859b0b42188c2fb835703c6003400c80610212052a6c0c9190a16487a357c6352102136c33085a70b42188c2fb919482eb056c4be899b095a269c4e281751262187c3018697138e0fb48e5896b137e03641ed8d80831713bc9224175895a062c4d3415b895a269c0ba893102b627140c5cf790d2e271a0adcf6b02ea24c408e84ad134e062c26f8f59029a010c084815b0246060c1f7924082eb26344cd83d7022e055c7b5897d095a269c48c86f302ea271437686af0e8e3f1c4e34f6b931a25f44cd8f6b1e9a24c27b5c98d11fa25f44cd8919095a269c1a18f79138d26c60aa83a722d51f2633483a922d51e0633483ab02aa0e5a3bec7c90c1512b64d889310a26266c0ab86690d321a6c4e389c524c6174c2f089b912d626fc28380cb08b6483c37686f10f261dfc256847a89cf144c3be87810d661bd427349b193621a6c4e2415d84fe0c7c13e40a1831a1374050921a80cf063426e81270c7a0fe480e921b02ba13dc03384c6936326c434c89c680d701ac0f149b19032205c4d883f9219526c626d8819102e26c47ed897c936318c44cd891902aa26347b5896b078e0e84334835d24ca26c436f82bf0f8a250490988fc936326343188819102e499c3478f210cde266c1e3841b0ea63cdc2f5813f1372479c4d85267878a106c3a9813f24c6174c4dc89bf206226c2932c745029e2462931c817103248ac930c4db1fc148ae79b866f2059028605081848d5f137c40c8817228a44c42b086af131a41a482a853d0c451abe1989145226215844cd84df1032205c31887df24263cdc906859b12fa48744a086af0bee48ac4b5413b822a0dbc09d51e78be2479c4df4e9181d60dcc748525f8d561c5a92ec9b90dc2477292dc4db0c621962892c4c30972052a75ac50d0fcf1f9c8cb471f85861c7c35290e28f533ad43d44f218c621a4a736c51f0a523c840d74e1d855216147734e0f890a121c27984f52249370647e8d8b928201d44d84d6d8ac611024e7c7130df61c9c4e74d6b8b5e08ba357c6af03ca01a42634307860e0a641528dc0860f35b41498d6a85e3005c007808485df0bc41838e6d06120bbc6d242f19b160bc470e82f91c190bc6178830b1c1d362e6c58d8f05e6364a736c3071b420bdc6d94307861a0c1c17a8e6ca4b3037407a52578be60b4a92ac55b061a00ec0d65253802e003c0f18231038149462a981ac8d7b0cd435e524f83da06b2926c1cf000608b2925c4fb03113e2e1b38f8aa4931e0c77f524780be4242922c1911f2513a62748efe8dcb)) (q (ReplayFast.packedGroup 6 0x251c1f888570841047e326865309ce48047bc811f08f60644922915709de13fc346863b204e0c1c5988b37166601f459a4307850a03641b6893700fe079c183447ba4021f9208fc6550c9a191c32984e724023de444b8f4f08420f1423d8b49169e2d5c44c924509de047c3464899966a0dbc504489789ce480442bc1910fcb1f9447544e79ef2215c2f088950ca603642f688971ae511ee2738b47157e2ccc23d8b3e89cf22642738ac1157a2276283807c89cf116c28780cb022e139c5a58b3d0a0e11fc3348157238e48c2273c44309ce40c244ccb31237e2cda44ac67f0186256242bcf790cfe030c2f080d910ae06442f68959112a225e59d8920912b194c6b7485791d619fc06189590bc2251c7bc80d90ca60dbc4a5863d07da26342f6885705160a5472348579afe0a246b84855a13e3faa3f2c36f1295150e0cf819d0439030e061854309b6215c42a87e48c4f006c01080d50c4d150e0618a768a83060406c40c38186283c4a784db16aa227444f8fe11fb648ac2d383c31652178449b83b31145030e507895b09b618c43308f7b1132030c796860f114e229479b40c389b618c433085a7126e3dec2b0894f078615043f280210026150c44a80c31fe622822a0c541084e225c85d88a18ba20ecc1b8914c8fcb18c43f2866091371d84912489991423dec26d86310cc216442fe850900fa136c3188661129e226c44c83b31fb648ac2d385e107862c9c49b88a3928e0dc47d1407d899210bc221807c9143136c31886611142228c3f24f5f86ce3ef2507ca0f12b6451492284ef0bda40b2507c4db141e146c277895b1e0318c48168ec98bda19825a6c1510fa9283e5078b4d12b5360e00991fd232d2d3620486e70c2e063c5a64b5b804e00540819196969b1ff43fd8949124225348328f4d1295283e8078f7b09b6196c2c88a771f4a24dc7128b5b141e0644777814d01ce01bc5aa8f471699283e5ad8a0f16aa360c5a64e259e1245240288f2e9bdf085c87e459b8c66166c3304de787d243fa6f2d02f201e169c319901121d11fb60378075126e403c2d387ed08451cc61b087309bc30fbc2104ddf87d6107a6eec2e106a9376e02190089baf01d4672436387be487a187c60506c60c3a6eacfcf1ede3e3a6e9c3ed2302177482a4dd18c2e040a6e7c01d004e04ac2c14dcd89ae19826e5cf370cc1372671482031c41370e19881c906be0b346e18e249b8f18c479090670d1d3716318922b0681370e8818f6b233136fe15a91029657014421d473187ca18b408a866b059a1cc2539cb2b14e6299a6dec50b076a487a19fcf97067d36160a88fd69b0701d40768f46965703ac5954d138d2e256a688c50524212cae0768b2a9a1b03ac6d64d0b878e3d7a684c15102223e82683cf6f1f1511ee08b847b20411cc60ab87309a0b05447d44d0383263d3a254c4a91f3129ce07780eb14e51cc63988f9892af252c4ab8b5d1291165e02b845100f23e7c2cb4d0185da495a67fc563202d33de2bc81fb1d9102560cc809500ae1a7a01ec03d1e011af606e86bc999b0cc41714a4581ba446a3bec49100721a843d3475d91f202c447245a988c6124452240f781ee379c3298dee81ef19343258de480a709046e790a31a0633dc67f856b01ee3ba40158053008a1df41238d831b9633343ae8dd30922056c25184d70ba214ec65c8d01036a16a46e3864f1b99340668080b10c0625e2680c603121532e64dd80b112351d762b58321037e17440f4853f2316188c32085a709161d746e6477da146340c67f8cf701ee0114029802b1b9e15ac1208d0b19721df46898321037e17440f4853f2316188c32085a709161d74686477da146340c67f8cf701ee014c1208dcf0bfa1df41e04cff9a0a34041218cfe9a0b09641238dbc99ef33dc12e82471b9133de68482451a0103de1208dcf22fa428c81480f70da61df668983131a0a17cc0cd856b04823ba468385d11a26342c2ac8cf7092210942da8d110b560b942f78d0d0c9a15dc3be40f79b9e09048be856b1dd240a468182471ba6360c29785b51ba203dc24584911bbd14be120856b0ba103de68182471b8e0c4c6e28dcf0ad609047748d831ba60b9406e85f3033600d42b582410ba216ac3698dcb084a15643508eeb016203dc36585ef0a5e15dc6e64d03a146373c6e18d03049a36fc369824104a237641268dbf0ad63ba46c280350ba243c46f0853b1bb612440ad8de11bb615641268dbf04a23764120856b1dd2361424880350946135c6ee917d062637546eb86a11dd602c4326891a9bbb15642b58ee91b0a12440228ccf07820c4c0da8dd51bae16a43508ddd08a23c02878c53f064206fc814918b0c4607a402980450c82169c2458ddb199e37743aec55108a210d43ae8596a147090406050718f661c4a6e7c2411b9e0304838502986423faa6efd0291b95373e6e7826104aa370a6e7cdcf048e377a838cd031a1e09246804eab819e3aaa834c0ff1e11415e0c8842082f31dec3768178a0a7157421a905303553cfe79f8efea06b0e642e290f09feb141407683cb073e1f5a7e0c3f108413dae27a902c9877319c631833518753d2e0768fc09e7f1e0c09f90309e2314148ff4ed9802e02f274dc18f1e9d39ee06d904e9c1b196c7dd8591023d2d0e26786011685382e22180c70ef611d2701c60d0c26) (ReplayFast.packedGroup 6 0x5ec29b861b0322137400a802722b20b8c462830f116e0cb40a2903d043203da00ec7f1003a20344098023031e1fe2011c015004e3d3c08287f502b6109c0768d89085e203a00ec80d02f605c4452812b003a1fc40ad87f502ae41dc7cd401d883a0f140b8812b1486005401381050046057c0ab8545090a10a400e83d922ea450c27f851523061ec436d842b1fa21bb437085990f3e219443491d70f091e7e7888ee311750f662a285370c36290c00a8027020a0074041842705c621243d886ef0db61e7c21583d919d2203a215c825109a42bc41a43d987b22002095c023004e057c213842b090a10a400e84d5225a45242868b5b0646450c20f83ed02563a82452c015004e3d3c08284270fea1fc4409880f02b610bc0768d88901b20340bd869b103d224e22d850923ba02c48064853a25a40448a4484f87f23f14093924a908b0adc06b475986c20b346cf42f792aa1d6417682f71b191fa64528e051bfa091c68f43099cca1fa418489188fd3399417f891882f705ec4068813102a1fa40c8924509e220c4422913b0ff2055c22d850f0cd221ac3768849a0422002422d15702b520c6011801d216204741f780d703051fa64ac815b102a05ec422880d10261fa43fa86690a0211fc22d850f02aa03b483d84ea8fd3116c4ac84db0a1e2134412882902aa3de40c789470cd2213c41c886b0c5a1fa41ee8de11061211640a881312b2116c407888d02b520864ac88d682f7136c41087f910a62054449817b1b9e18c434c884e82f7055c1e58957021a1a6442791cb10922114418845b0886032c23a900702f5224e89d880110421fe440a88130cd2055c287845b112621ac3768e8e9127141c1d0815b084e44b40738f310fe92236283847f085e132482588738ede1e0c23286750925208642987f110e61a644104873823a453a429c87310a5222e1668da090e704b44ac84db128e1fd4400811506ce37540ad4853825a1a64449888d0c62136c4a98dcf021a146c439837d10a625646ea888a9127205434c84db1eda1bb40ab8669025a143c00a8027004600744ac89650f0a238c28586311b9e23748e5851b08b622c4449879306fa0afc63249659eda1bd40ab86690a1e11fc7fa850309d6116c43449618faa257e2fe8f7a92b3109c00a8027225a37448a449578c6a254a251c61709b2128a4aac75922820bac17a8e1492a7136c2c1494d843248ea4a5c1910845252621389490c2e45224a3c635128d25262138015004e44b48ab8102928f049c2c147d9899218243ec48a789ea131a452c8a504b2093471a48a59a7e090c69848a38b6e4342450c6011699227e1dd807c913301d47ea489789a60dec6844895a13e48e242bc0b11379192e42b864b0c9a392c70982591a9d215e42b88950ca6385412c8d52912b387c12c8d6690af397c3298e4e8f9f173c3e747fd8ace15222fbc5f724663b148c280271d311fb620f842301a7060415680d28c8f16bc86444698a1e116c3ca846888df17f4706414d87de05344b043eb9d1209e2183c109001a352a0a6c18f1e9e0fbc1f983eb023a491477784dd060e13c4073814d030601bc0218e3d00be031c92080d70212028c211914706460c7c4a386470fda1fec2378d3b1a36090c69647fb816224223f6cb730d2e2dc2237c46f0fda1fec34b8b6e8ff710bc7a3864f1ac911be5b68b7716ea1324221842f08b647ac7e1847487d7063c7a783eb07de0fcc4af896f121223b40ad896512ce0454288866b0c5a055423f8505099a03b477f8783027e1e3c3ca896908de40c2312c65b0c4a17c23f6c69716f11eb60cb857b0f591f960aa8fc708b61e5a3ccc21b1efa088a32ac36706d228322e0c1ed1c95146e31a80d089cf003c0e244a381fe128a068c4db01a111a63b784688187174c75e407d818601f468941398a0a13447c18f4a8187139c4ac84db018604e42e0851b09e21a64333894f1bc23d5c4a38647140e281450483e31405191e7ab8de1023a060c7ac814d00be379488045c18b82030a09cc655025a136c0618699129e191c3738de109e2251c7ab813914de29b45388a690cce0f8a09cc951025a030c26d86990dce253c09c87ed12ad04e64a5811512aa04e40ad465581863d3c2e0c18f0b81139e4ac84e71241191e4a7851b248a1b9a273c95301861a640618511129e139c32388eb032249140ad890712a2018c27f847f02a213244a5866712aa18b408b91a68c8f253c27380c30a22136c09686e70a36056c483895109fe2554333847f01da054422d87952491139e0619157120e23ac2738dbd1292191630b863b9c4a196a273c3df129905ce31a80d0823f0fe48c0407d80fa253c33f80c30d36256203ec9511ef2248408f8f7900fa0644922915709de056c4a983071ec610bc06c8b3b1af101f64aa8443112a133c08f8f79081201f4373890711d605442858d09022225244a9845b09ce05cc3148645129625341f691cb2302251c06c8b3b0bda0f6c6bf44e792a6241c28584d50a1a2254267811f09ce1274647842d0cea192c7a244e78ff61ff4483811f0c32374c4a5894d07ae0eac641841d18fd05ce28986b302e61e6459d86651ec501f62898443112a133c7a788eb02b6254c088847f0a02180403e91d70c8a3d9223dc78f0f06475a183cb2b1ff6051208fc67f018625642739201023e)))) (q (q (ReplayFast.packedGroup 6 0x48da0f6c86918ba065462d845104ce127a0cac561243902ce0e380b305ca1dec17d40b383da120c46f86ff0d7602cc2ae85570ab6154c62c8c5d18c2316c8958df917b62f0c01b805900ee04cc24d8bfe816702cc19a8c51090e0cc424482e2816702cc5ed88df0dee1b7477082a303da098c16f8bc300b2072c140819517c50a0614080d885bf098c62782df039a072c293800500b60b4c5f18c510346238a16fc29117c646c4140c1811831098e14281cd039615ec02d8c5f05722f8a0cac291189d02ce46f895318b200fc37f86fd0e821bdc36e8ee1054607b40ca80b308c2098c630828106621054326838285033064059819503da0a8c46f86ff0dee3b8436e895318b200fc230839b034a098c24484870afa314416f832f0086120c46e4263834a07b415188df0dee3b8436e86ff12a6316401f80b3032a11842be8c51090e122466681a503da0a8c46f86f71dc21b7437f895318b200fc05981950dfa1d0423082630afa31440558483063a2ffc0b18281183210541cd81a507060e04320812d20d61b9a140c39b090e13b453382810ace486218ec4830912010c18e81088afb071c24184890982130c165833506ae15f45ff80430ee30414328c1431831190e02192368afb0e6c24480e702c642b4540446198aa15f460c43878c820e1a21bc43708be118430586690c8619448d2457d884a10740ac8bff12aa1dc42be8c6092ab071c26084c306ae314419a8d8101ba1aac169805b0a4e2f8c0e68181050a0ff23b8c48709120c5c170457d890607be248815a82b3120c244804311b902ce46f895318b200fc37f86bb0dee1b7477082a3078a07b40e38bb308fa120c5e1805903de01dc03c8bff025a1344098844d01660e6c0838323062a318462883351a0234640e881590afa1a9c3a48669073102ce05581a518aa098c13c911c8127120c05980b90126118c3b8815a92a71bfc35d895317b62554380879d03da120c4ab8bc31bf2316c81985791e4e31824abc03703da120c244805903de01dc5ff812d02092556023805117862ffc02c81ee92a71c043ce81ed090601344a98d6d18b5254e241804d0af2164c327903318c1237e46f81ed09062552151c1ed038e120c26084c306b20bec15187050df2254c4aac55d0aae316462e912b17b6434c12c8c4e92a70a8c38286f90982130c0e3835905f6237e927802b006200ec5e18bff0a3b237c60c42a38982130c0e3835905f6315c19d81ed09060a8c36e86f712a63fbc0e88c5b0a3a493c01f803118b237e45e1495383da120c0008059249e49445e1855d18b637e462c42a180b60a840e542fb85ca0ba49028c508547315c19d81ed054625540e642a385f6315462b833b03da149c1518c5105a600144ab42a38af2316c62b82a318be0cec26084c3038e0d640f684870912068c16f8315062e2ffc63085e924aa317437f876312a6255e0e58955851e313a4a9c48300b601645f18bc31bf2238c62c8bdb08c63baa17dcc570676130426181c706b207b4243848905f60b8c628838b059e0b440028ba891c7010424284890132477a46fc483091223760a1810491b7120c24491e891af30240998bce918b301c0998bca91772f040998bfc916f30040998bc483df07bc01883010266444c92748b1848a3562452c8a5116234a41298d3c916309a412a8e32914b351471d82511cad090e121825904c2091c6ff4243914a34841218d36914b092412d8d14911b09641308c3290d71b4c6c5849c90d3159c90e4865a46a194c64847bb89923e5217fc69913910bf63dd82ff05fa363c1818db28613182455842f385e6246473242f385e60c22426c5610c410bfe3dd82fd05f60bfc6c9440387fa4724201449f88c6127a424c5b1053a43cc76a822c81c7038c082484599f2350241ac439208237ea418c60123ad209604c8065108920560a18ed92009204e282896a886700cc219449f807e127a09dc02d21f1034e269813a80ff028c069406d80fe01b2407c03f20a520362668f4a900b135475a477b89121dea400c2f914891fe62668f10807b156401e427584ea42da053c0a723a108ee053823a8feb0aa4773853b21a11e7e2878ef28f0b0994897477b8986457a3b8c5011ff11d8628691ce80d3079c03487608e23161410b8de722111b6e319858506811706298853d0c66167c2a2cdcd0c45145668e84e1850601f2254c041017d12962088ef0893f157484681aa88f70ffc0a6840688cf0adc86a422b8b620a34388822a83fb096403e41fb83f607f466b820d0416336a0fec1fb19b238841078e2883f707ec0fe81f503ee339a0fec1fb19be07f472541fb83e607ec0fc8ce083e3119c0f88e0103e607ec703446788ce37240ff82071c45119e6f98df1041a37d20f8c1eb03e21702215c5b71e3510a6299800f04790ac615890d887470e8c16683d702ae045c1b0921f1a0a1384254417781960f4c0bb43d983623aca0bdc4cb08fe143c221847a82c31274192849e82bf46cc08184a4828b40c43bd87710a12116c287842f1e7e21ac0b084668257133428286ed0b32257c8ff401d803a201207bc3c5209d00760bd801d103d008e22d888c803b203400e91570046056c406924509e2064440a880d10621fe422d888d101d008e406915710d2236c46f8155099e0eac30091d5101a455c46f88690a8a) (q (ReplayFast.packedGroup 6 0x2ffc0a58163026627320accc4f000e308c0ce85e902b2317c61c80b305263b720acc487090a05620decc4f126e082c6294135989e31545ed825d0262001c61181350372253c0d4c41318a504d62418489026a041409a8c4f18aa2f6c12e8131000e308c5ff816318a6104c4a789d5036204cc52c8bc303e6020461c413598aa2f6c09a8bff02c6313c12e8131000e308c0ce8487090a314c209894f04fe06c452c820d03e6316c0cacc3902b316143e7413597b619440038c230262313c62a825d18a6104c4a781b11786082c5844131890e122417081590262314c5ed8c5118aa001c61184c109860b9c1ab81351786011410981bc8263314462a800718461304261804b0262314c1ab82e7032a085491c4195800e308c02581a9032905660ac8bdb18aa001c6118f8d04af19e462e41a99786313c0038c231f1a317412f8c5b011e2c9c0d9921d0cf63182098cc4f18aa001c6118f8d18ba097c025819d129a238c62d8be30262314c209820d032a084c61c857905220cd486f4195989e316c1068007184645ec16f4159890e12241708c5118aa001c61180ab02b22f0c02281bd042630e4629833505ce31543218bff02c62a020acc48709120b846288c55026204d60378c55000e308c26184b918a604d45ff814b02c604cc4e84135890612248fa413185ce314a05bc579244d02ce14991ec812715fc09a408f890602da01dc49108c62d42003cc53034a02cc61c819f032a001c62a8c4f0826095c0ff803b0b0a023c37e86f90e821c74160828502622f8c14c8c5f012604d624384850abe4162098c58518aa313c20984831e2e3b9c198821707022f0c096813317fe306446d82790dcd04be02090e6811f313c0ff800718aa095c0ca81a70352023c2ab8c5c8077313c0038c5504ae069401d809384f601f2047c483007e00dc62c912b17b500ee01d8bc3189e001c62a825718b60694047827900f9023e0598c3900c2313c0ff8195000e315412b855303521bf43a08041010601e6096831c8077316c62781ff000e315412b81a5090601bc111893700f209e4228912b18b1001e60c8c4f000e023c851815917fe00ec0ca81ff034e1bf43a080b31872018402080850106085c09683c2811f001c62781a509062f0c049808f18b6088c03c80b788a240dc62c4079806206540ff81a70dfe1aec0598c390b2a01e462f846717c5024e12d809318b9023e5e1803103fe06540598c39034e1bfc3b186bb011e01e45f184850912067c0328099005201245ff8585012631742ab90a5104a316470784350ac21244630407980ae01e2047c263011e2ffc1918c61012619d462e408f9786130c25c80e70266052c67f808f18b1024e13b80c0811f120c0ad842f11f1001e62781ff04c606540598c3909062f6c01b8259034e1bdc37f86f90dba1aec38e80b7025e2f0c09a80071d723162003c037032a069c37f86bb0ec61b1437e86d10dee1b741318007026601dc0018005016a10bc07a400787362ecc23e8bff01260c8c18a8c6118a2001c3d385ef18b9001e226844f091a10bc05a8003000e023c03b925702d204c419c899a826b48bc03d807917c604cc0028bff06460c546308c5124ae0cc41b38f17050a0b02097c585189e2f6c12c819f034a121c2428217126e03a63e7827c816f2f6c01b8195189e07fc12c81a70dfa1d0462d831d18b6313c0ff8263034a120c24484c1097204b405b8bc3044604cc5ff8323020a318432f80510c9e31642288b16816f2f6c05b848302b502de0ac8bff025e04d40968553006e06540ff8259034e1be438e87010f3a1bfc36286f70dba098c1cd80b318722ecc23e80ed01d23be45f182a3008e31642488c61062e314415b8c5f0aee16542c9844b085e0dbc1bf8649016e0b3c16982c30d4e023c33682970e920e6215bc4c1098605bc15b8355030245a2151c037032a07fc12c81a70dfe1b1477c900b17c5098e0ca80b31872120c26084b904c62ffc1518bc3070e313c0ff841518b60c0c630865f0c9e2e340768a868607098c5ff8387189e07fc0ca81a5016630e41518bc3082a0c0c096886918ba096c2308041203d11864348280882b120c10b8afd01da294a1c3c2a31786098c5ff803b032a02cc61c84870906313c0ff8415042e37e48848afd18b20cc42ae8491035a318437e85610e820e1c310441584c6313c0ff8bff0076065462d92510dfa1d0462783c398b60c76329841907110c0e62781ff032a02cc61c82a3178601840d282df10d2317412d893704fa0bee020808485bf316c26084b918c2197c3278afe8547098c5ff81950906130c25c806f040a04cc0a589f114460a8c630849123563162151c1950972098c261806f02962ffc099820513e200ec0598c39034a21a462e91f70dfe1aec1518bdb05be43e45f142df80de067c27a84f3104a170c24384850906088c8e1884c854721a462e81a50156099c140c27d00f9098e241848904c6042402882a310d20a0463042a398b206545ed81a518ba099c231827d16510a060ca8483020e04b4244810900862f0c102805118b215741318bdb006e06b437e874105461bfc35d86c505020f0a151c4090c9a0e22140c483048201dc03d8003016a07b6217815a832b0b94180830305d22ffc6308c51032a316c103826317b6122477b831d18b207b45e142638092) (ReplayFast.packedGroup 6 0x12140388135180a323402783190b6205640e0813118dd04d60178001048e06740498071035202440e281350632301c1318c10826b00bc0ce8093000201c412381a9038a24dc2ac8425012209d4209813484eb15940ce8487090a13042618271193631ec1c785f304ea16ac2a4858506ae312c19a8b0084eb09c40cc822f158a435c3898285050e2fd43d58c4b0aea3b9a138c28d21b5098e14685b108262b120e2c19d0aca121c242820b03e62eec5e0804f0b0a1f3c0e041a9863e09cc6028bbb041624da038c2470bfa00e421280910906130c25c80e70922052c0d4831304e6282c49b807104160df43738bbc80e306645e48c6f191a01c406e925f02b106a625c84c301ce052c123809105ca120c19581a902c6102c52f89d9038a32340f7c15903a31afc91441c58906082c46b81f306d62f041a38a90835312e4261814b090632045e588c5041627ea07cc49100720004048816324521b0c36780f9025a021a0cac2b3015100be2f7802e82b30a348724135833a024c1208559084a06642438485180e31a464d8319051a16c4638822d026317cc079c7130f5615d43e7402f805e445c055827e805f086488b8483063e0c4c13983bb01e600bc6378c79180630f46318463092207cc58c402f8982130c0798357043200bc2488c051802303c2318bfd03e60cd458240f3843215940ce84c10986161487f91091c1e0ad41aa402fa22e090410c803900020244241802f16322e9c0038c01181e0afc3e1402f8432120c26084c308c631ac645802f06ae31240f98335160d00be10c8565033a121c242858521fe15242ed8e0e800f15642418b191dd62e9c3ad86a10e1e319c64582bf220d000624180071846000401780f3222e25346fc827104e60c8418f831318b22f6c62e8c6118a62ffc62885590ef903ce0038c230002065463080f318b2056409a813082b3001c6118001032a318462d8c530c9e313c10684b90982197c0ac8bdb01e631642b58c5d04c2118c58d81b316a504c60038c23000200bc0ca8c6118b6314c32784b90982197c0ac8bdb01e6316402281c504e63174098846318a20bb45c44195890e120c26084b90ade0c84330862082b3001c611800104e2030209ac483063e07bc5ff40f3800e308c047c483087d00be6298bc30002001c61184c3097204d45ff814b026600bc62d80f302b22f6c0258271011e40a450f830518c105660038c23090610fc6278bc301e600bc62d80071846000409a8bff026612e4261814b04163164219845108c6287c62e830510d23182079c02f18b62f0c0038c23000204d45ff81330972130c0a5848309820c84630865f0c9e0654523402f9786001c6118001026a2ffc09984b90986052c627820b090600bc5ed80f3042a27ec0ac832118c20656248843f18b105665ed8001000e308c7c0870704e6316462e846313f104d62418489009e0c7c08440f3987201640168c4f041604cc03b86b501e604c462882eb0d7904c6243848905c103ce627820b0002001c61182e506261af4628402f800e308c2b28bc3189e082c000804b04e244840e28ee9042a0b941898bff1872314401781330d7a016435a80768003001c611813100020c940794079866a2cba000cc55189e06a462a8001000e308c09881950362253c1d48bff098612e4629807918b6445c5e1814b026628c203ccc53026a00040ac819503d2313c0038c23033a04d44718be3042630e405b87090e8204c40d882e500f23ffa0accc5317fe130c25c8bc3029604cc0478a388003001c611813100020c6c079cc610cee3152000cbff18a2065400081e918a6102409a813105ca313c0038c23033a04cc5e188e3042608645f18c3918b60cd405b87090e82194c1c14001832a07a40ac8bff18a20374629840902620b941318c39066a0e0439d873d1dc21b7436682d301e6149c00081d084c706540f4815918a22ffc629813105ca313c0038c23042608545e18c5b005e03cc35687430639065662a80071846065409a425786660e2c3a687a482b304d462a8007184605640cac27504ad05660038c23026206c45ff8c5518a2314c09a84c3097201f41d38159066a30e410982151786052c62d8133011e28ca0acc007184604c40d881e918a610241728c55189e1e9436e873b07063aa4329813318b6445c5e1413584c6001c6118159189e31545ed825d033a121c2428c5304ee09fc151813503e6065209ac15909060a8c6fc8c5918a6098c09a8bdb026231540038c230982130c1678bff02c6297c2488c610636314452b838b056e315a167c00718460564022851c856f1c4461c835721ed0a8e0038c2302b2011424184890ee2313c6298c5b041a098c5ed8c55098212e45ff81630cc2194c5304277989e001c6119117126e083462d426382b2313c62a8bdb04ba04c40038c23098212e40d882130432314c62d826317fe058c13b831b18c2197c3278a7484ef30e462984c1098631441ab833514d1098e62d8c3918a6001c61184c1098612e4192831918c2197c62883570c9e0cd459c4159989e31545ed825d0262001c6118159037b06c403e415997b62f0c62781350812315412e8131000e308c26084b9037a09fc629820b04c60c94630815918b6197c327894282b3313c105815884c72f0c6278c53041631545ed825d0262001c61184c30972))) (q (q (ReplayFast.packedGroup 6 0x91c0ac87170e2616c4241843f045509de048824702b21c3c38d828d083203ca0cac19d012208940cc80ab09ee13cc24284830912383c1399129180e324c64a803501ba1094355805503c60654014422f8232024412381590e2e1c4c2d88225126e3b0c106820b0456445c5e58bd1064200bc5ec422b812206641728c0d192e329401a80dd064208ac658411983d2433202ec24701220664172805d185204642d881590e261c5c6028c81006a03741908c91037a120c066822b8be61c9c21285590d561eac2ba87d0823304640048391048e02440cc82e5180a32046428c8d006a03741908589056a32440de81e303c2015419892570e561ca4355871503bf14ac1164119833e091c243848509060a341458c05190232345f483210b12119c64881b70362084c2a49125179216d409880cd887e321a063c5b102b215dc38c87510bad0176614800907220b2c12380910982130c6408357187e3214143805d220e09c4645405d850e320412380910e2e1c643648751183a107402e83fd080219fc0638c8d0b623c32063c19d090e12142f28073837601f202ec17103022fa402d80cc8013091c048800900ba01cc6148c05190230fc1908287192220043e6822880e70024123809105ca00dc03980dd18090176004824701220b9402e8c05185200d406e80739cda273c117405d801230140d280090596091c048803501ba0174394871502b209dc646405d81ba00d41238091044a066405582e510020b543d2852d0a5218ac11787130d460154115805d036206d464090291921017606380ab044a0cc402a81c50232067c12384f5090a122426081df03ca0acc298869500ba0704067899f00e60f4464240738776320202ec1c708fa120c0dc893716822d1459e851100e61324223805d096d08ae0cf84f709e6121424480a9005206e403e41c5833e13dc2798485091216240b781e50152408a004c2cb048e0244112819901560b9427b84f3090a122400481c50dee06a4115803501ba09dc40082d50f4a14b42948331066a0ccc11787130d46015409a819f0b1205bc0f381e501520ad401481b5185909de0cc872b0e521c546b5822f045216ac2958285050e1aac02a82631882308413acc4904e309cc03e4263890e12140cf858903c615240db832d0ace30ca115c2e5048e024400481c50dee06a42438485180e2fec0ce832104561ca438a8d6b045e08a460785ab050e15ac5fe85890a9108ae60985f305ca091c04881c50dee06a45fd871b098212e468c82d121da2ff41988c0902de36fc15a8bdd03d208540d8828b0582197c1b48b24838b1c3c36e822f04522cb4294828705a20b5419880dd17ba05bc5fe40098012091c04882e51822326c06e81c5186a06a437b870f0dba08bc29482d4838b091c0488487090a06741908cb710021cb4394879d0e2a35ac1178229196616ac28f8525050e15ac2a48c4b0b0a32bc0aec20d0c9e164a004c247012208941728483051a0564389870f0df61c6c20c800902ba301c0d48bfb0642304c003843f181506a601b81ff034d057639386fb048e02440cc82e5006a037440087a505aa0cc419a85210a5a06bc3518055058207a48868135988231341908c208013091c146809102b21c3c38d841901e61c4c39386fb0b6206641728009181a325c658803501ba0c8416a8c310a4207fc74540f3841a0b0a004c5f310020b546068009041a15dc2a7864f0f3500e620984c30972052c01c8bd717760a343e34039848e082c4fa822b02663042017c56500021304261802f000e00e410a81b101e63ba4768831918d2318c61d8251071e2cba079cc670906130426184b90296057460088b70626124461d8357145900e6003802f000202442b2819901e609040e0804f0972130c0a58559007210941728483178a319c0ae8c0102660c4c24889fb18c603743509259007a1b2c039869e81e7001c01780010aca04d407981c1009e12e4261814b0906319c60088b71d8103ce0ce80930ab210940488199090e12141398c6918da16c40ae831918c60e3c2f980f3045d05766338c690906130c25c814b180222dc248816313b104d601780070906130c25c8135029630046338c6b116e16a209ac02f000e04d4055815c826b159426184b90382013c0a58071180204c6241849114162d440998463191501c62418bd500762eea003c02f0aca0004241824700e204c409a8bd508c6001c0e08b51009e12445dd400797aa118c05580390002024413f815d06260eec5dd8007178d04d60558001048e156424184c3097204d413f815d06260eec0a581a9041607146078491026627ea0e2c2470072024423185af1d8d06a601c8091191630146378463000f124400341358906070449b804f0416301401d8c8a826300040d88079848e01f2038c001048e00bc2ac84250122067424184c30972024c03881e9042a06c4098807901ce12440a58a0b026622ec5eb8bbd050e15ec0ac86e70e260d9c35281cc80f308540f48001048e024403c831f18222eec4248bfc80f308540f48001048e024403c85b102b21c6409a8bbb17820c643d685f3178d04d61238091026901e60d88215000213042618c111936312c768831918f60e3c03c4135909209c42098c4082632f246468849187d01c60ce80930002091c0178559084a02442b28199090e) (ReplayFast.packedGroup 6 0xb2c0058c0503aa0cac1238091008e15d42bf8589181a2ff41068287066a48f2023c06d007b09fc03e400b8736091c048822501560b940b18a6b04f206c452b800b057e48a43a783b88017091c04881d104510026004800b034a0b2c1238091044a02ac1728c05065a06a437b8ee10e1e0564608803d17fa067c03d403d850e0a8a004c00b006e091c048819905ca037401e800902b21c4c38b86fb0e4e069c0d781e9040607ac290852305a61aac1988055187e44346444009807a002c004805d191a0e4416584c1098602a46408c85183a2fa41ab8046815302a4063c1eb187d02a612382e5053630fa02ec03d00120e44642819f007a002c0d282cb048e0b946468589018e434c05486f70e1e091c048832d183a2fa40368c8b00ba441a063c2b50b1207a410090ff179102a6145824715ee434a01ec0dd001600dc0d2800907220b2c123809103320b9424384850906130425c81ff03520c9c19686f70df21c3c36e871d02b200f40cf80a9220e08b42d5852b0a521a7c16980550662031c08c8cb30ace186c2a485850cc104662c482b503cd031e0cf8ca31942162403640a980120e4400581ff034a0b2c19382e5048e06a437b870f0df21c74048803d02b21304261828b01520d5416740a980120e4400581ff034a0b2c193832d05ca091c0d486f70e1e1be438e8091007a067c0ac8225015602a403d8c1e81530a2c0048391001607fc0d282cb064e0cb4172824703521bdc38786f90e3a024401e819f02b20894055805d17ea01ee2c4828100db121c242905a80bb0a142a0403d859613042618357007a0a14143828b04e9011e15c81ca807b091c162400b85ca01740058bfb01ba00f46108287066a0adc39482d30a52149c8648ed5032900f60058bfb006a0174165832d00120e44616824701220b94241803d186a056438987170d721b3c3628047177e082c099807b016a49642179041185d011e01a82470122056438b86c5033e17f406e8391185a2ec41c98395044a02ac27b84f3090a11f4244806100da0acc0548bdf00523be402380b502ca30bc231845f20e901b61c88c2d044a0b94243848300fa09f42b3861b0c8201b46f78c3080db056438987b30e4e0a3410680c70aee164c33f852108f60cc4169403d833e091c11280ab056a00f40368061050217142da826280db30c41068bfb098612e45df814b044604cc23389ef05162f7a01ec0930501002e02e800907220b2c12382250156121c24284c30972067408c806d036a002c1958c93193615bc15a85890a92077c2da814b118a09fc4ff400b80ba046403681b500120e4416582e50982130c25c8321001600f42c481c506aa0ad40ef814b03b1077e10990fe83b30b9400481b5064200f416584c109860e440e28355056a0cc42c4824703b2077c138813317f2107420c807d03622bea138c24701222f645dd85f3006a0374169872b0e5a1b7439486c50cc61c6c38a8ef9058208b4076837f0a3e182a0efc3210122066417281e9041a082c1be81e317b22eec5e9800d00aa17cc01a80dd0aca070416983bb0e5622bc35541d993fe0eec20c8a16838b091c0488225033202ac26184b9038a0154030814b03b230245e788d7006a0374105813b0d6a1c3c0ef869e83b3130425c82b51b7e08540d8865f13fe2c841b78b24807b0e4c1238091033211f42418bb5182232dc01a80dd0be6076411687130e4e1d7c3e59257066e10fc65484250ab200f424887ab088a10da0ecc5af04e232ca005c32100ba046403681b500120e441c98395048e024423e848300160b9c5da8c11194632dc06e82b305a20cc468087290e2a441c1168c1f196616cc20e818104e6253c55a8b23241e123c8e3400b86420e441658247012206645ee8bf517de2fdc01a80dd0b120ad413b83311a021ca438a800b220e08b40ec85ab04c506d60ce80090722091c0488225033202ac27b84f3090a1224142828b05a20cc416f8321060602a45ee8bf517ee00d406e85891a021ca400581b522f1002e5ee84c30972078c87f805502962ee4005820b026620b2181c2cb0982130c1aa828509ea0b9c60f841d0302100a173c247037a119a16fcc9b17da119c0d88213224a231447542d1859e09dc64d816f17d90b3e5f7816f194509de13b816f0396307a13bcbf5037a440a036c00907220b2c26084c306ae01b414282870516310413acc4317c2305c0e5c41d1e1501b602e82cb0982130c1ab811905ca09d40f9833504ee01b415b872924ae001406e81cb181e1c147698646856f1c2438a82a3832a1494864406d84ee0cd40f9819d00120e441c98247044a02ac17284f709e612142418489097e0a8c15b8321192609fc534893716422cdc3ea81b50572280c054806d00510ade19a8c13196a037432387130e4e1a941698527032909de19a819d0596091c1728487090a15ac13b82a30b6a15242ba81950e0a1c9476990c90a520b4c06e8c070642304a151cc9b064232da13bc19d0bfa0cac13982770126445c608912517ae04cc50142778bfa130425c865f1672193c91a4275848e310413a848304ed046602e82470122120c14681590e261a9408c822b188209c462482778f8608be21f8c44845707cc19a857b039906560f9833503990466048824702b21c5c2e980090722046411781bb037206542c282770122)) (q (ReplayFast.packedGroup 6 0x68427b8487090a122426084c306b206241718009036242a42f280f9187a3104621833307162cba07cc48709120b8c07c833b10e903e66398c9318120cd40b18a68801313042618359011600140008937037203e40048bef1db6327a004c93703421214244833b051e2be400482311de903e624384890982130c1ac82e3187a3104621833307162c02045c1f3041a311a004c1cf0e0a3b84360871b1dae324c6048efd17dd001e00280010912002485680070115033614790ea8117001400081a10b7a00241978039019a02ac141806d0b1207c410e8575048200dc1728489056242b4198808b03521bdc37f8ee10d8a03e49138ef91882058c5fe40f997da2fc420987d2811730ac5fd8bdf1842058c1488a508013001400084870912002419682e3000e022c0f481f3041607fc61090ef177d001e26084c3000d022e0028001019a09041dd8009065a022c24385bd034212140ac821d0afe03e20acc0050002002419685bd0b12059427a84c10d1e179a07cc5a30a91022e04585890556078c00b8e9e8117121c24482e305620b9424184c1098612e41ac82af0cba022c0ac84c10972197424180f917ed05661488c4d01f31064589408b88322bd2004c0050002033415883bb04de090401b85bd03420b9418b8039001208740f8808b17be308476d8c30811713042618357000206842de8039056206a437b86ff1dc21b1407c808d016a022c0ac8c3d016e31da0acc483066a0ccc6248c4308c60abc6228e9f0ada003c22040f98982130c1ab8be517c20cd4045c419160500260028001034216f418b80cd04de090401b82e5090e12142c482ab0a923a7c2a5856d002e022c0f181e703d20cc400480f88233303c2318c0a801300042de81a1090a121c2a4854b001103e601b8bfb1866309461780dd08c602d436186c70e4e1f0416985290b95033600280010b7a068455c807900160cb47d58039018e08740f88259111a03345ef8291184103366108487090a130426183170ace30941ab85df066a2be203cc0050002002c1934039890e1214831400b890e122426084c321520b8c003c2ab055e0d62002c0ab000e0014112803900f1001e003800b0009031e10e81f1126d002e1898247044a002a023c4b90982197c1068a610c9e219201cc5eb04fd00de01b803517f500be1068c28801310647f840078012300c0028007048e089405585eb0079001e1128247000e002e05585eb0501001e24184c109720c846378c7d011e31d401784910cbe31dc106864f163e06c45ac40058012091c04882e50906002c023800706260c8463d8c03187a31bc63e828d0b62056401a857b03e61c4c3d486a50d9e2f9487590dd18e6001460d841d0302064c09680f5092210fc63a4007801600241238091000e31ec6388c3d051a0564387871b18de104c0f982c2800f011c0058247012208941728483063601e40d88119000e30146468c3f1922056438986a501662f2407c80cc800f002c023811900f206c417284870912104c0038c111896102c0b1828703e6328c52880c714b1001e00580470232104c18d824701220894241828d02b21c3c38d80f3007231346238007045d00e6123828d0122056438986a5090e12242bd81f30071046618d8247012208942418c411936327464081f30232212464b8bcb000e37e464a40c787d20b8a03dcc910922321a023c00b00120b940238247012231ec61e8c2502b207ac88f4047848e024417284870912011c61a8c2918420a340ac81f30af61c4c3528038808f091c01b80470dee06a406381a6808f091c048848709123b843878159191a312c0ff82872192149401ccccd0399002e004824701220b940058039180e300c6088c05062605640ae8bfa80730024005807b048e02441728039008e066418b8cb71922065461b4199848e024464d8c81185606560ac815d9e0a06a2023c31b0626327201cc009001601ec112848302ba00e41898c97000e10fc64a40398012002c0ae803500f6091c04882e50072056438986fb0e7e06540238c28832b05940cf8247044a02ac1728487091206a460a8c310b0a30b4206807d04fa33343268487090a120c1c2812d0f9e1b9a0b2c4870912461a01cc19f048e02442438485191a30d465781a90b0a1bdc38780390b5616bc2a4855f1965057601a807b048e02441728119062605746468c35041a06a437b87010e1e1e747938525007308b4144803882bb153c0ac87130df61ecc0d7805d185104662a78c9b19020564838805c80f7091c048822505ca31ec63881590e261bec3d98c6f035230941908c7d00f631dc054c5770a9e057203dc32118fa067c2c282150aca001c7078c7504e63b0a02ec57702b9002e0058413180a104c6468247012207ba023c55b035d00e62438489008d002e00480390015011e63d9187194500e61238091007207bc63d403985ca102c1238091090e1224171834703de328a005c009090e122460182e300160d1c1c68c08801702441238c1102b21c3c38d87130df60a340048c03044a0b942418c05035203cc5fd8c0d063608546098039000e37e46054009848e024411282e5090e1214165800907360e3c0058c05064e0cac0ea84130ade011c608828d02b21c4c38786a50e3608ac0798bfd181a161410a8e0f00721f3c88b404780120e3c055839b044a) (ReplayFast.packedGroup 6 0x3044607802d1816155400b402d805a1ee43df87c11dc21b1439080b3016a0b145fe808d050a08542c28ee717b901c652e81b114dd000e64c8bcb180e326c64a8261005a155423180170f7a1efc3af86b90d8a1e9c05a80b9000603b403b402f82660cd4501400b800a0004017807300e2002a045c26f00f9002e00581eb03e630a2039c00b03d607cc614802f001607dc0fa81f3000e001400081a1090a12240398c05191a322c5e48c89006a058c1498045222e023c643855508c6005c53f87bf04621b140148ef900be2fa2039c00b03ee07d40f9800500022f24640826b222e3222017c00b03e609846458241001607d40f581f303d230a485c8bc88017002c0028001005e01cc1308c490b6e14ba039c02f090610fc0058073189200bc0d28bfd006a001c6258c450aaa118c00b87bd0f7e1d7c3628eeb026a058c05c4073805e0014000807184da01f2017c00b184207fc61f40178b5a3c52005c1e9000e001400082e50906002c01a8017005e38742c28009111a01c40ff8201179237e464587a300e61bfc5fa8ca90d8a023423180b480e7120c6fc82e50aae1e8c2d687010f82172c2318c8680e31614004888d03d238742418c3517be01cc3df8c330b5a022c6178df900e1022e04580b78aaa172a004c1a1090e12140044073811a00d40d08487090a1b143b18073185e022c77580b5186e22342b385b70a91022e23185ef186501ce2418eb8805f005c039802f186101ce0ff8203191101c65df820b185100ee14b8a7c802f002c0f4800500020684241801700f201cc03881df00c202dc15381e50462494c761856f0116326464e8c9504c200ea045c4870982130c6a4835480e301cc0028001002e01e40f4808b01f22f2c5ea8bd904d60984761807117a103e6039808b000a000400b8079001607a426184b9041632041358ec31922052c6458c8704c204c2045c3211796082c6404073800a000400b8079001607a400381a105ca09740b1808b00e60c6c2b79253016e2f5c5ea8bc7179208342098bd304ae38740478bcf17722f44153829908c629fa039c25d00f206840399253016e2f5433d8bd8816f1214244804521c1024e656867b1961022e03c81e90416083c045816304ba00d418d8c6f1912066c06e8e1d011e2fa40498c868117022c6484093811a015c77c84251d29022e33d8c8a80f3068424384850b6e15ac2a440178b0a005c105820f191101b62488ca4802f161400b8bd3041a2f2200bc0050002011424284890342018401480a30b0a005c5f8820d17d1005e0f48005000214c402281c1090a12240d08061005208c413585850016001c0368caf002e325a036c1e9000a000429880450382121424481a100c200a4118826b0016001c1068c8d1902005e14c81631211002e0058585181a0834602400b85ca0014000800b000e07a400b8bbb0416301200bc1a109ee13d424284890982130c02281df00c200a415482a70462494c34a818918123b0c2b58c0f0232098459f8abf07be2d52005c1e90342121c2428483006e2fec12c8203040230345dd8e1d0b0a37e45ee8c0b011a15740d786ff0d8a02d408c80098b6e3ec2003c009000e3012004c00500020ac4005839b02c6005c0458009000a0004055806d050601e2036c1a101260cbc03685891842080c623408b84ba002401b800705ca2fa477c86c30df6434c6144017800e002401b825d000a00040d0801703d60b940d386f90e3a022c5f4405b84ba01f200bc25d01562f7c77c86c30d4a005c61881f7016d005e1cd809309c1002e0048037000e0b94005805b002d022e14882c480b709046148be903d60a4457b81a6802f002c1208009006e001c002800105ca120c640826f18522fa461f8c8b011a162415587a31d3e1bfc00b86c503c602d423191ab190d002e004800703fa30a2004c005000206842de805b000e0b942438c0519120024642800b190209ac6a4832115723eac6378c9117d230fc06e833d03ee02dc76692568017001c0048c85180a0014000825d02c6241c0d085bd00b632242438485036206ec2a48589187e07dc14785df14a100260028001034216f402d8007191230142438485001232040b1800b036206ec2a48589187e07dc4824009855e09ac8544007800a00040048241000e002e15790a8800f001400081a1000e00241208487090a002c2b7808a80b7121c242857f0aca1522005c4c10986001400080070012090412e82610016071c1ac81f30972106432e805b193a324c20f864d06762e5a02dcab9090e352407c84c10972197426181c706b2065c6508bf3181e32d463c833b0542023402d80350c9a03744638f7e81f3068424384850ad6022e2ef90a880172ae40d281a1090e121426084c30972002c6a48fab06aa04d461e8c431892197432683330ad62f8414a85df16d1002e005832a8013001c0028001001209ac03e4009800e001400085bd0342121c24280090b120aac2a481bb215100260038005000216f40d08487090a00242a481b7037615940458936801315fc0458007000a000426084c30562002415790a9036203e40ae816502c629441488bf1008e0c6c1ab815882cb2fb476d8c9682bb2f7476d8c0c82b32954528833505222f9207cc08b18822ff45f08413006a058c77c8ee5059100260028001056215fc2ba8531000e))))) (q (q (q (ReplayFast.packedGroup 6 0x36cc7f1861e8127023c1ae866f05ba0ebc20483bd01260cf47314093897a13ec1e28093031210241d7808f06ba0ef425d83c50d2605bc713409389762b22047ca8b08120ef41e2808b15aa023c51480eb06e60ebc04981071b4d024e04988c1118619bc05a80b78c263d7479040b58d362e3a049c409077a023c51483731182230c1d790cb171e180c73c408f89f6023608e818d0309022e1e783cb1182230c1e2869b21962b1a03dc4ef00f3136c7df40738e0e15bc90c407189de3e4a036c4091f7d017626d866080b70a3414c8e3f247e35d2023cf371fc100ee1ad803788ce460201ac279005b413403e4017836602f413c400b87660e84541400989be3e12003c2cd1cc5001621d84290871000e33481550f2e0e62000c003005a02ac00b84e1002e001c172800b000600dc0168009034e1be438e8005000200d420b84111936324c8d0802f17d900d6172800b005a000c01b80091fce069a00bc02d000a00040458017000e002c0048005000206842438485090600d42f885a30b4e167430d85491d7216ac75f84630cea32aa01ac01705ca002c0018037005a00240d387010f3a001c659807d077600d465685530aee164c3298c8a806b00b4172800b000600dc00481a70df21c740038cb3094a328401d8035058500ee65984f509821a342438483050a0a4c1ff8c49221615842d3861a802f001c016800905ca002c0018037034e1c043e08005000224dc13785f10df21c740d08017059200d620c8c8a802f121c24284830aae005c01a85cb0b5619d465b85612406186a01ac48308c63ae465440178aae120c00b8eb9190e10641644009805a001c0028001001201f401a826f0be100d6016800300fa001c61a800917f600dc0058005000202ac1418c2b02c601c45ef80350076028c3f69132806b00d461082a91d6100ee6158327043a30a406282a9082600ec616402f85320b12004c003005a0024003802f17f6002c0028001008e3054619807d00b60eec27a84c10d1a30d40d08487090a120c25c85610c3630a42cd85a70832152458a8b1104661a140768c2d13ee06342014047800600b40048c33005e002c03e83bb008e016e33a8c36808f121c24185610c3630a42d3841914b100be05584e08013000c0038bfb005a002c002800100121614610808b1856058c0178035986a0a4c52884f509821a3453184170d0a1c7c61682ad17bd00be2ce8008805b000c44685ef000a0004001888d04b22fec120800b005a00bc6178c310906130425c842b186e1964861402f8b6e15a42e8402d80060014000888d048200bc2db81a1090e121401687fd065900be243848922fe4174171402d843a075c8bf4003800e001400084bf098212e4001802d005e00d40d8804704ba01b464d80790b1e075c451821300ba2fb489288c50532166c50c4047837a00d6003800b000600b40178005000200d449b826d0be100d625f84c1048209740368ec3180e325c2b58079192a00d40e0858f008a1fd45e5859717d900be01680050002016c017824100f601b2017c00b00b624dc0dd8005000209b4320802d0006121c241861b005e3034609864f180900be3208483090e186c017816314be180404980471921016e01681b100b601b403e407185323be477282c480db09741308c9880bb30146468c8117d2058c12e829914c9016e0d8802d0006001c0028001097e130426184b900f2163c0ed82130296017402d8c8080bb120c02e825d0ca6325a02ec64100da253c3738422805f325c640864f193900b60018007000a000425f84c104d60c84016805d005e16dc03c807100e500be0178cac80e709ac03d405d805a12e400183210982197c002800104d6002c241805d1d862c7c039807b8ad60704007919080e7303c65a8491194d01760168321090e00140008d4904d6000c005800705ca01cc6568c0f196631e465a8c8b01ba17cc2a7805d0f5e1ed477086dd0d76495c753833118921edc1098bf317aa04cc09d407380061304002800104d6001c25f85b700f201c62c781d7047101b61bf8655140500be65a864f191500b6241843f04c2171425c80030642130432f8487000a00046a4826b0736002c003802d005e118c6548ca518ea32ac64385ad0aee15340cd85f30c9e22a43cd402f926e12e4260865f034a120c5a88b5300f600bc65b8cb1195631f42d685770a9a1e842e584510f722f647708213016a04d2017c64f00d900b625c84c10cbe303408c8c13180a193c5a940038016001c002800105ca121c26184b90bde023c001826b1a920c8488b814b00e2098449b8215005e30445dd8c0b023216b401680b6805f1304261835700e62f4463a8c87005e3112039c48308c62d44503849100f604cc5ec40718972130c0a5808f0906303c5ea8ca718f232d46458035092204cc92c89fb0d96085435e8c48800717bc047800b000e120c0018219222e09040398c99180e326c64a8555002e118c3de807116321cfc076808d190102d6149822a811b0b9427a84c10d1a45b420c8697071101ce00182190bde023c00580730232058c05a848314be10bc52d40738432002c49e40038bde023c0058007000609740398bbb17a22f540b1846300e101ce12e85ef011e002c039811902c6023205ac679194d023603e81b1120901ce12e85ef011e002c003807102c6) (q (ReplayFast.packedGroup 6 0x3e60488409077a0ebc01b869b026a03f4093863d0cde03e209ace8d1cdd0466337867109de17f430486751cfa0464784914909aa1e2c8fe842702633d6c8494119820e0c246868a4681fb340c30f8e7f0c120c2409a89be81231a6c01b83af081204c408c8675012203f46818ab115e604d66de8a4681fb17f41de866f07f20b7474689191cc639d42b582f91b4e041c027843d22910246038869b1236046433a81310d121a2c01b83af08120ef4337867109ea137407e81351cea024473b4135826219bc27780c502b502468ce8143028224646728583033a013c90b8f8d0ad6467c3398e3f1a9a152412081e90122162c4248e2681fb13742fe84ef06e20c14176808b119a232c5d18b0b1eea03f48a4916520a204d208cc66f023218742b08567026b1a2c2f8411988120ef41d7811882630ebc20483bd0916182430f81199cf2106472c408b9fbe042c3c0407188120ef4045807109f640741d784ef0d363e4c2048e8d1bc501c634d8409077a00dc045811902620ebc03889ed1e9e041c09d41318d3636f409888fd00e23d3c523413180e228da08cc08b026a022c34d8a4f1e9e2abc5538aab00462ac205ccfa722763712045c4ef1d5900de04580371e9d022e27d808b006e407405c83af08120ef42778107023204c4756861e8233046409d89eb079628d209dc0eb1b0d04c61d786091b6603c407789d30796272a01bc08b0c7a0f1401b812723de04c41aa85fb004e432a098c3c5011618f401b81270cde03e433784ef011e022c1d78409077a187c09d85e10262057209dc3c5230104c6301860924160f245bb408f89aa1c0a01dd181024e13ec0c4863d22b6041a01bc08b006e102428d83af077a023c26a861f00760572047c409017213bc7df403b8c0626fc1e5920a806f02e404583c5075e10242778037091618240478131007601e2098c0b90812064c1d780370c1217ec072808b0c7a122c04783c51d2e136c4538edf2301023e20483bd0c3e057201bc1310bf60f14045808f034619bc8ce802701ca04ec74b863d006d04ee31e83c50cde19c408c8f09225a3abc2b685490b0e4602098c08f0172022c1e2840909de00ec08c84d51f7d046654c83cb149900ee27d812700760622047c0b908120ef4337813107a60f2c04783c50cde19c4277813b01d620ec41e8a35142a135408c8f0882770ebc0ac41318cde04ec0b18131011f46740474131881202e41d783bd02620dcc6d3408f8172022c31e83c5075e19bc277810723fa135404789592195023e0838409077a0d5409281032136010c2fe808f06e20dd41b989fc82c70f1427d808b024e06241d78409077a19bc01d919d02b310446cb403b8c7a00ea09dc0b901ce03ac09883c509f6022c09381890c7a19bc01bc037230904c61e2866f0ce213bc41389e513d620a41e484d51e12277c08cc7030c26380c84940b9811618f41e283af08120ef433784ef01720464098813b02b2031430f8db302c6063434d8af282c703c40c6869b149d057673c840d1cb1056633783c5011618f408c812123de10241de867109ea137c89d91851e66052c2c5854902b2184c5c3415982b2197a09dc66f078a18f408c81210bfa04ec26f865f029605664a682fc827719bc1e2863d023213bc062818d137d04c633783c5011618f408c84ef079604ec06281310c06482a09dc63d024247bc89d90ca82630f2c33783c5011618f408c83af08120ef427780c50c3e36cc09880f1026b1a6c54d41318d362e8a08cc12101f346741aa40b981160f141d78409077a02e408c80f907a61a6c5b58f0f16160dc46f140f9878a022c08c80b901f104663378f53233a3cca07cc4fb203a03e205cc4fb011640741d78409077a19bc27783cb017246747a980c50c3e26fc6f540c589b21c0a05cc08b024218f41e28354816b180c3048b9a811f339473c8f1f0c3a45bc2b085671ce238447398e7508a208243c2880e8117022c20483bd075e19bc16e83c5011e342c34d898e811710241de83af0cde0b741e2808f1a160f24318808b016a02e40448a7a81730ebc0aa80b90c121f643ea8a2a817318c40448b66816f055439b8ee3145902d604584df0c6219bc3308f610cb9022e0458f7a812740ac383408b88120ef41d7866f05ba0f140478d0b0116024c05a81a1106e21748fe80eb1b420e446ca40b589de10241de83af0cde0b74045808f078a342c04980b70143009c00a8427020644f2049c613078a19bc2778ead031a3c844d3887f10fa1792047c08b078a19bc27780b501263ab47908f7b0c26023c0c689a7110622042f2408f816a024c7bd808f079a022c4ac80a111023f8c45640a18c260f14790866f1eb9024e05a8093011e0d74045866f05ba0ebc20483bd09ea13bc38180c5093a109c050909d213602e417980df0ae2162c7bb40a189de1274213835d078a0ebc05c8e79033e180c0508ae2818b13bc33780b501261c0c047808b05ba0ebc20483bd09f6410c30e916f0ac2031407cc69b15c503161e2808d06ba02e406280190022407c0f240c582060034021822303c902e6731833d1c4d02d60458927011e0f341ae866f05ba0f141d78409077a13ec27780b5030a04740838ead0c3e24c473140b586ba0ebc20483bd031a041c05a8a99146a03ac6d340b5820e0ebc20483bd0c122d744e98a1501e2) (ReplayFast.packedGroup 6 0x16c900866f003a3d7431e8089097a0244092806d09de041c02e810300e645bc021822300b6480433791cb0c7a022409485dd07da03e60f191848113007402d83ed0c7a19bc6ee863d00b60fb4337918524023d742ee91cb00da006400881e30112107c80f81b3078103961ea81c9067d03164388dc310f101b6277924500b70594062806d026a006c2778fad125220247a689852276016c6e2868b1e6501b600d80e500da2df445988b5143a0314318803b026a0eac0aa84ef09b625845c281410cde13bc7df8f5d023d01b606283bd007604d41d58155003619bc338806d01d61f1437187871ed203e408c882102c615240ce91fd1b42369c1748d8e82c7136c2cd41198232031207cc1a3059617ec045802701f101b601d81350756055400d806d147e1f6451c406d9a06006c41f8841018a13bc0368eac81cb031401d81350036059447a815501d60d843e286e30e5e3dec2fe873480db19bc33884ef09ae18c4072854909ea01b40b18fb882cb006c4ba416382fe3c820aec00f200505668b7919a818b0ef401d813502aa142c00d8665018a25d44d189a91342269447a84cf0a1e116c1bd87c51f4212bc36f40c592ea13bc26e8fad12520eac0aa850b0cca144c7a680c5130a26948e5845b12c603641ed80cb17d61e4c0bc40c58cde13d42778ba5172a1f6431e8121174e226c062919d06ad04d609a801b132504d6277924511e604d400e8f7912e600ec4938dbd100603e20a0c4d701c904ee3048b4c826b00ec4b98135133a225c7bc8926826b062c479407b8ce213bc1f885e100f503e61e290ca81cb01cc309865881bf1f6c3124089a39645940f1403b80760224277924511c9022600d891080b718c433782dd170e01b46e2403b8036022401d805b077a2a541d2886310c218c4096866f0ce2136c3308a9f2056296404383771bad022602d803b0c6204b433784ef121e0e9404482dd01be0fcc75684db083a373c330800710ba3cda003c361000d037e01d8f21007602e631884db1d91022601d83ed06a219bc84090cb02322524311405b8076136c42d88590c6219bc6e5403b921600ec7bc805b0c3e04b4083891b0112024c526408986f6044474e815a80b7246c48184ef0cde023c073837b09a63ebc36a80db121e3d348bb89092396243201dc12d003619bc27783bd15462a54269837b074a016c04780e7233a02e431e803b1496055c06f8fa907b6022453e40df878a3ea205cc0071519016e096810700b603bc550403b87f219bc277803b011d024e1bd80ef0c0a36aa048c13b1f0901ee84980798f1617c4039c5630ac21272038c0db20c101b627d84ef09ae1634330857f0b7501a60aa85090f3e1b7c771405d8a6213d4277909b0032037c7fb405b8c3e0ef43b58db2806f0044042401b8036016c01b869b003a25743ff897f0bc2371202dc01b00ba016c1428037001610241de84f509de1a6c26e8f93031a0ff44bf828501b235ec1429213233239441488e2a806f1a6c01b405b87920f345bd403780ba006c0058409077a19c40348285006e2dfc74683cd1cde1a2c73b805b1c9100de034805d0036002c20483bd09de136c7df897111de13bc75684db079a0d9c01b806d030235d2036c4ef09b63ab431884f51e4235ec0be8edf098d00de3188e6f050a19bc16e84f50d1605fc01b8e27054a38bc7354069803610242778069150e29e426d807080d301b403440719fc63efa036c4db09de006c0368fe312b901a602e801b001610241de8b7f1d1a2e0c5128b63078e045409a8dd507f6340c5c6405d80ba006c34d897e80bb18f4337805d1e4201a47d3913b1f9216e47dd406980d218f409384fb03123c8426d8edf114d01a6204807a80bb1024277868b07f202e403c40378b1601a200dc0910c6219bc33884f50036068c2fd802701ca017408c84db0b02152200dc091023203e40498409077a00dc0388091003618c4337867109ea01cc08391fd09ae16342a486610b8216046e38d8b024a0fdc081800f009208fc01a40738c6219bc33884ef00e60bbc863862306e20dcc26b866101fb03f42d3882a81fb19bc79b4073833a152407e85c100e503f632d8fa50b0a0d5a07cc409077a00dc0388091003619bc2778537004e0054213810301f9024e20483bd006e01c4048801b0cde13bc04980f90a6e005421380fda4320bbc80781c281f310241de803700e2024400d80930c6219bc08c80f9033a0bbc07e85448277158433041198c6201742b08f7a81f310241de803700e2024400d80930c6219bc33884ef00ba136c7bd902b01fa225431140938c6219bc33884f509de041c8fe84d70142163430985490cc216046e3817f2031006e31883af09f613e427a84ef09be03e404981411f760d048a78ea10b0215847bb801b0891024e337868b01720b74318867109de44c41a085612432109c07e819d012503f6863835d06e23cdc2d3888e81f303e46d680fd1cfe0c1473740fd8cde19c427a84df1cde0c041758e171cce06742b782dd0bee44ec090858b0a9103e6337919d1cce39bc17682e91cfe385c9098d8a812300dc1d78409077a19bc04880f9233a399c73782ed05d239fc8b78e1681f31a6c07c891b012200dc1d78409077a19bc27780c51b5a03c40ad40f981221a6c01b83af08120ef433784ef01f2046473f808f0c3d))) (q (q (ReplayFast.packedGroup 6 0x17f40cc8fe30ff21f543c681550eae224445683651181095600e84db0c6203447ed888510e22d94443425388323762127c40900b63f12005c409075a002a126c4f10305092e0a8850502d2206479e424989b618c409383f9128e47bc865424388b6032c82484b308ed08c60bb81790dd908be1fd822d9f5a13c4046422b876201f2114c6b10ed9083e2d381b121d1080e850827a83fb17ac66141f7801a3b620fac0b100f907be0038f2883cf05548fd41e58cb618bc31141df86da0d1200ac01522a9061e911902c8247048c0678186816f2e1c05b41db801e08fa0a7c745029d07661ea89b083af2e1c1aa41d182220f4c82741cf87d2415a0e6c6690d5d072626d8fda838b06347f48fac835306dc0d441c3869a0d3c44d41b78da605820dad09f202906a684f886b22f647e20d3c539237a01b20ccc19910be0ecc464419987420eac430400b801606620d2c373218d06665c083ab1509065e1668780832b394c6a082511c6d062e03e818592fa06140c5824504be37fa0c5ce0904a637da0c2c97d20e609948b1416f82de01f20c0c181030a34ec12f8d50830b09a412e8e4c830339246a682611ce903de08887f90f06107c06d80f682fb14043dd41058026009408281d482f3143c8e2416f914a05bc0bc8247116105e60b78e4504ba34da0b7c25f04c20924697416b8e220d5a062c2430189059611c82370a66139a0b1c8550939057e1ef8d10818b03140af826711c1057e68b824f1a51052600f8011017504a60948d3e827704842d0413582ae3f9481041318ade417a094cd6104b6347a092c531200104660a4811b215903e631880070d1d03961dd877481c7490418340df829a42c2062c2431c1238ec1268d44816f226c1ab40b5816a0eb41ce8a9a816b2a1c1cf8b8281132b1c56d83c715c501ee08380e3065101b68a48ecf1e1101760c69138808f3a9477f403f8146035a01ec55304123a2a01dc6191ee9006e33786710bca424a00ac66f0ce204c2003c05b1ef2016c036803b026a19bc02e801b002a483400e807b09ae001c01f908b007a21ec023403d87560554285866509de046482787d70dda039c37087470fba3dd40b583990bfa02ac112867d0b8a095401e403f803a19bc4198046800f005403d84d700b6483400e805d00da00ec09a83ab02aa00fc27780150c62016c03d8141003a006c337805d05ba00ec09a83ab01be001c26b801d0cde21f4023407b80b60054906801b0cde017416e806d007604d41d58155020e01ec04480eb1b420b340928dbd0f8a0f6c3718b670f0e3da2044c3ab011227ac4f180f11115022690683ab02aa142c7a68a2d142602dc7eb83db0dbe12ac73d407b802a0174036805b026a00ec03d920d003a19bc4198f3713c204645088a1b02aa031437687470f9204a4500407b80b60054906801d0036017401d813507560554285866f0cca01ec08c8d110fae3f4445c8b610dda3cdc370874702d60e643e480ab044a29cc13f85cf0c46496a03dc01d02aa19bc43d80b5159d005602e806d026a00ec00a81070111005600d866f00ba0b74036803b026a13bc047801501ce05740ac80c11fbe48b436f86e301b61b6403d80c501ca2b340698ad081cb40844b840c593c2408450d407b80f6239c050cf4d11e101ee7ef86e30db201ec49282cd01a6092c561407b912e0e8c4c7401b8782006c050801589de01b400a805b0cde1354047909d018a01ec0ae815923b246ea00ac027002a109c0af40c589de19bc036861d21361274008843c8143006c02d83c10cde017416e806d026a00ec33284ef0c6248340a080a109ae03140238025033a0684419909b0bfa21ec1d581550a16046488c86ed0dc21f740b5867d0156171413e40c5a41a0eac0aa866f018a00fc06fd20d01d60e8c6de83c507b63c844558f5c818b4834318866f0cc23cdc2d380c510f900fe0728fe08037016c1e0866f00ba0b74036803b026a0eac0aa850b003619940838089241a007407c803f027627ac4f189df01ca03c416683d5029e368c3a2868b01bd04ee1d5815501d61d64092cad90c121f5201fd20d075600fc07583a31b7a0f6c09d8b66807f48341d5815501ca00fc1eb907c807f0904337865b0c46152c2e7856d0ade17c43458f4d145a03c46cc8db71b6a3644101803f1fe103f61018ff081cb19bc3328f3701fa20bc41b835f059a039207cd20d003a055433780f9023204944198a1b14223cdc094c65b022e19bc31185cf0be2174c5108479143d04969068119003a19bc0aa86652232344437688b90dc21d1c79b816b073202ac112865b2372188a08cc3d707b62d7a07cc01d02aa19bc43d8acf13c202d679b865b0bfa1f52044c61f011202d45668acf13c22b441b7860101da36aa05ac3ab11de02d45bf8b8d07ae344205ac3ab02aa3e6c0ad4089875619bc16e861f01120bdc0d280f9016a046430186f3107228b4078873306f2194c8b28dba816b0eac0aa80eb112e0e8c5cd80b50fa904665178a47059a03c43048da481f3187c4df80f913da27ac18789e281f303ac6d28dab06f6423a044c19d05ee022202ec05b07da0d4402e4089906622f443d88a11171017602d92010bba472c00e83ed0c7a19bc2778f5d011212f4094809100ba1c0c30f80f900b648043378f5d07da107c8b283c10b9e06cc8d5857280bb) (ReplayFast.packedGroup 6 0x7b448942959212245c2ea891c838b04740e2429191da032c47d428f9252258c06589a4851742144ed4289922e032c4844287885e24aa140c321063e47e213dca3f0c02290213bc4dd023a3f4a13ac00b125109ce0588d5884e31a5c499426f84820f02136c00b0162268a0b5c5c908d902262418088816f048431a903b016e2e1c0b58fc884d703c477f426786de2b320a3c93b00ea2682091c3f5023a3d540a38122843f06c410f4265836601f2131c0072399094e85a8d56849b17b4346422ba0a20a0a0f3c50502b500ce076803283af173c0dd8d2a838b09347d64123823a0fd409141779bb6201209fc4d50a1a425405e815d0ec104ae02088148227013405e40918c6a024201ec031007903ee282880c81eb0a4438f409b876a1f6204ac6411371022e28684d5050609ec04e91d88113026c8ec405b9e0e214a005c69b03ce044c7a7805b031a0ecc4ce850d02ee0224087812d09aa002c4c7881d126626ec4d989c10a1607147a686690a263a4c221845b22a6039c09a86ed0de21e4c3b3912d23e21dfc2538481085a00ac7fe845501ea0254365401b87f6006a02dc1130766143426a817708120bfc681898f1036207c4ce808b11fe26ec4e089b30a1619a40aa836709a22adc4bf81b7019e25b409580e723e21f9c006805b08361d4c3a2813f0f3e03ec1cc405b8f32016a095cd071ee5033e1fd85e12132033c09541d1862a0c5c784417782ee472c08982fe82ef002c0ad811312da05dc34c81d08313049c0c441d18226049c4e481898c7a0fe47e2811f09f6456c0c44177822626ec0898933136627040a88443019605dc22d9166823717347c891a881f7116c221829f08e9033e08080fb019d006e00d85e28227002c08984db0456056c24181690c76074431a812111360d5c2cd811b1d89074634c81d104c605a426d80d90812093c20281d704a5098e0b48231132226047a6899e84a726444c0896f13860d740658d76849740bc2d3863b0c26183400e850d02d23d3c26d90cf0a86092c89641d1803a05a431d860d0c260742127c0071e0107460e887f70c62001c836424b8bbe050c2f8822303062152118c007241108ae2048d0302b507161d981c483a31a6449a41c58a163cc20b4c6171f4a0742089c00b022606347a7815a8227079c089850b0456071428d84570d32267c4b78901128a26041e4837d057e05a2115c50d12b2136c3188f2d0282001c7da8d830c1a41b2089c1e704562564286848309b6071431a812707ea044c0a0889b00da0d6c3068f1305c200448f841c5838a1a6428583b3133e26444da815506ce04542688e911302185c784900f01ce22644a241138c6a049c1fa91ef0c2e044c0808f08845718c41fd8f2b01f1079e005815a83a3185c07f84a31e3227cc32d416981d60742089c1270c6a05a2085c9b10216079a019c5050225002e005803305fd083e2879038821f05440aa8ae280df11c4343400b8d32043c019800b09be0ecc49a820f024200242fe8fc90b22267c12580e7029601bc4de89b50a0a1162107c99f02a219a44c88e930dda26f40bc89c283bb17bc28a41838c6618bc3e7408da0823edc21c405d81da011a005c10f0812063402e83bd0016094a02ec11d031a3eb42788183011a018c26f805d0b36409402f8e3d2202403c19182530456083c156918c83af26441e6896e821f00cc08781c58d322402087c033021e1a6428d81d70389043e0198699076607742fe900f021e07160e28ba083bb3d7c3ea81551721011e023816683af26d45b28944821f264408789b483a30e7c3aa9136838b2c747e68bac80d701ac1ab419b854e086a0b4c3f506aa0d6416b81dd1d5501ae263858b00d5044e79d8efe821f04541b38eca816f18d409081d6816b001c7e24033806602d40e280b7133a05548e58933137625b43348231138102d605b898f016a043c05b8933133a054474986690dda05e44e0410f816e26ea05ac033016e063408e899d02aa19a47d689c1137613c44d9845b02f2382c0c140978a62168c874408b931e0f1c4ce405b92da0afc4a14033816e23fc13180b7091600cc05a824f02d21b7c37180db0f0e1fe402d81d11389016e01982630812016c8e6403384c602dc8e580330a0a11fc1d981690dbe036c0e88ae315de0554334850f0f2a116c5754033816e098c8e58fc507f2049c4ce866505ca03b431e83310066103c1aa82cb011500ce1d980ed099a141423f896d133a05547e784951baa3f2c1e487d50dbe1094258810f022600cc04585ff0e8a1e540cd82d30732025c7d941d19fea07445b5416981da14147e7816902a22b8a131c263016e23fa131c0b7131e03b4266811506ce3e2c6ea86d7173e2e742cc8efe84b714147c78f411019096631e83f9226904ae3498691098a492a05bc0b70255095602082f1017902de204848b102e095402d902d0bb218c405b91e484ab007431887df06820084009819d0342095205bc3411f76137c0908fa7007202da08dc01902363fda129c2531bc5095e13d91b704fd062e13d818a84ab02f42f78249818a0a02095c12b0812016c05cc0b9205904ae26d8631081209240b88fbf09de1a3c1e282550256420a124c24904ab007426d8f7b1fc23f6c2fe85911096211c44e88428493095c124825484af007426d8631081203447bd8fdb04aa)) (q (ReplayFast.packedGroup 6 0x2454481812711ca455c0c8806302b6243423f84c9122e18b408b8e0d08861e3c2fe81d8824f001448189151226049c7a7815b028b245c011890e824f030c00289030222244c26884db0cce049c485890f07be055c398901b121a1bb437781730e8e1b6448280751ea1049e000841d01860014481891512260e6c1dd8645121e0304483815b011a0f7c0ab901b085e1bb472d8d5f0e8e091c17340e38cfa118c24c4005824e0014000818f1e9e05140718900828b049c00280c3028a240209cc66902cd049e00080c3031e3d3c0ad815301da0e6c0028127099a3ab42788f57081219040fe869d132226d44e189810fde10bc22186570c120d8437d8139025200f418841fd8002063c0a98127000a3d3c0ad839b077626d44cf830512b5054e002891c824f0014000818f01863ab42788f5717322ab47a7815b07362d745c583bb174203045aa815510ae1f5409385fd0bde196a002c0010186063c7a7815b1d5a13c47ab800502a607f40ff86670a2211fc27f80e311f623c447987e511dd07fe0fe81530002063c7a780e311f107f633380c30002063c7a7815b1d5a13c47ab8153000a07f426680ed0a2211fc27f81ff1dfe1e0c10b862d022a1e3c221897b0686266210bc98b05e6260a0ffc977130e0d0c4ca41fd899a144423f89ad12f226247b4862d022a1e0c3c78443136d054e0618001031e0e6c00283bb02a607f43338ead09e23d5c0a28de111ee23ec47883e311d907f61cd80c3000200141dd8153028a23e20a9c18f1d5a13c47ab8f4f02b611fc07684cd02a614440c78ead1e9e056c23f84ff08420f140a681fd085e3bfc3c4878d0ee61ba407e807c83fb25444ca81fd135d054e4cb89ad131218b408a8511031e37844db815312cd07f622d82270005059e0aa8794824f03b40b38d0f0dc619d40934005800a1444000818f01863ab42788f571e9e056c23f80e31216245c486891311ca3da4221862d022a13247b2405383fa3302002c001031e3d3c0ff83bb02b63784489842f00fa014c00290a9052a37b20ffc0c30002063c75684f11eae2a945478a970c5a05140ff811513ad07fe0c78f4f02b61324288847f1bc22aa453f8153888641141ee40018536002c00089aa824f1e1c3fc4001877a0a6c0618001024e054c0b4815b03ee09d43338151001607fc04f86ed02f226920ffc00b130907de00589a282a70514061413b87ca3442093c0010536002c06188f50c8a056c09385fd026f0e6c3ea815505bd049e076864505ca002c1cd900f010e051c32d8eb9026e0c5418f800b028e03b409382d909d224ec1b58984824f03b4285800b172a0b8c7de8ce319a617fc3038126826f331c66482e3085e2e4c1b58b0c824f3f5409b815302aa1b5c16a86e10dba059c37b826d2209000606184db0c6a198432e860f062e0c84191800102423e9c89d8fdd02760d5c10b80610db6078c15383bf0f9e095413e400181860a6c00084db0c6a197419083230c6a136c32e85fd0cc2164422b800b0a36049c1148a3e824f021c0c9800b028e002c6688cc51996333c07681ff16210006061863509b6197419183170536002c31a812706aa0fd41ab84db0cba17f4330859108ae146c043806b21f607dc00081471b8208a651c8a3b113a28f2000cbb700022f120ecc78302f9073e2fe889c82d7134411491ea828b071413b82c900be0c8c8079100825302c40b540fd8162172423584e281bf1d2c0ec40c384ae030c116839b1376272428480df02b63d3c8ab818f11fe24cc0a880fd00fa0bfc4e040fd87360eec4ce836312fd037e06189c90cce11fc288822d1376142412b89b3099203f447f924509e2270422d8443028a1a042ea896d01be24cc0e78151131e045c8d240fd937626cc217866709161424005839b025a03b407d87870fc20bdc30f88bf0252041c33e8db90b8e10fc75c843b1b3a364c6dd802b01f90bde1cd83bb133a01f40aa82f6860b055417c4303841e1dbc75140c384ae08b41cd8697137a030c0ad8f4f22ae063c48089c3126a054444b8981077601f417fc5c91125030e11686970a1626f430089b5106210bc3c487731386116c44e91bf01861192049c1070c3e024a17cc42f05ef03b407d8ea509c50ace10789a4845b0acc48d4129937623fc4bf88bf02b614043338f48823b1fa4094878b0d51038e11681c5023a0fbc0718eee8287050c3f342f382aa083a176c92316ba2492175cf8508ae17f45a6815a85d303b40b386e30f0e3e72173c66b07310b8e5ca836b161d0b86468800b10cd0b7e4c9800b121d0b76494800b12050b664d0800b12250b5e54489dd020e024a168c11102a214140768f711f1d0b3e16c83548593063426e9024858b14c429d85d083ab07547b342c389ae183432c42c199f635542488d5c857f0a4c77680b284e7258c00589088423349c6a681f9197d08262e48272840f019401f4205840a386466a82111c2108161048205040e33b2104ce730412339215cd2230d210aae26a81a884af0aac34d82fe83b745ec0ed8256856f18342c6429b85362442159c697123908e61208238856303bc6c342ab93561a5c4d44081808a02020e2c18d03890a9620c893a854724fc47d8075135d05be13f816e85430db46ba429f8e1e139214dc699123901fe03f8de885330a4c86e402f9e3a00ba14bc91503db) (ReplayFast.packedGroup 6 0x10c42e38f44807f01a4011800b0a160e6c23f848b099600fc51e827b1462143c22d8669027201c636f87830fb6124c33e8463157501be09c8782807f008c3008136800b001401f406983ee008a032c2d1169a344484483e106c22d8a001c00304dd014e096848b0125000e000806f00ca01a40ad80710006136c930805300c63ed42c881911086073c4254003804601e4001806902b611fc03780b10b9227040a8850908d219a44ce407980e200040328f7900f2014c0318191104d01e60018065004601a40ad847f00023de403780b10a122b8c0878aef0cd2027a038c003004601a40ad847f00de1424000839b01da01c40a88b4d0066138c2fe86df1ef62e748f18bae80e30194034815b00023de4037807109b649840318fb50b2222140e7888880e3000c032802300d2056c0008f7900de0e6c08782f915d1000e032802300d2056c23f806f016200041cd80030b92180423689af02a2142423486691329000e0ad807108fe3de4058850900f206448f08fc10b9218042368ae715be2b5c565850f08b6089c1ea800280f327a45a189e680e302c4174406f80de26ec408806280df0194011806902b611fc00084cb00de01c44cb86690a2623e44db819123c23f044c489ad12ce18a408b844301bd01c603280011ef224b2034c06500023de4120801d1e9e135428682810182107403485e11ec646b403c8627214d01be0008f7900460e6c3008f9d01da2d343c6907b15c1019612083be80c7000402ec01d0391011e314811702f5008e0118001000e011c05c891a808f008c0008007008e3de4794890f1216240c379890c808f0ef4011c9150046011c7a7815b028a244a029c05d0001008e000801d0046136c0294023808e00040318289122a008c1dd8191083a030448985170a320194140890700d301a434882b900f219c42e880c480d317ac85480c480cb10240ad86e70b92246c300883108da1e0c7ec80710ff5018e000801d008e05c42f0806324c2189c91540638002178400e804702e224541cd85170a32008c20483bb032210747b18627002a199403c815b0dce14042e4891b0c0219f43f187791062244a011c023122101763188ead24c213bc126403f8002007411781c51f5a0b244e3805f09de38f401f80d705e206c404b811b04f9011e023800109b60074029c7f31fb5011e011890300023de448840238d36246a002c001003a09647e2811f109e472c0cf858900ca081c773866f212206c407440018736014c0618001000a008c023805d00c601a47a7815b00de00cc26d8981120203c405b8eff13221e0c3a2899f224e065a037c0050046014c023805d00c601a47a7815b08fe079c56980f11dfe1e0c572866902aa083c57840699e9e056c2648aed1b0a2e2a031c0010776030c02e80471e9e056c0298023000a0e6c03189350066256c0948900808f014c01180050186000426d819100ba011c49a8901130205442688d09156e0ddc4c881731289011e02e80010322014c01180c308120e6c1dd86450dce056c42b8063008e03b44804063804626f202ec0231369014e48e8023824e017403180010186014c7a7815b00d201bc26d8667073600cc01188fb12f6266405b80f107be262c0488efe8047054423f85090046083c4b9878304d502460a7878280df049c034815100a63d3c0ad839b00ba018c23f850912ee03c43048667135e083c36f87830fb6038c0b64069800a049c02e805312563d3c0ad847f00c61424288892301e23bfc3c1892f08b604e44934053824e0e6c02e80630186000426d8191083a01bc034815101d623bc3f8809b02b605dc09f805311e6024405040eb824e0e6c02e866700d201bc000841d0322018c28480c309b600cc0ad895902ee04fc02980fb01d6024489387d7190604cc5e640918a1a120c26d859b1f0a18d4048835102e6183433082ab0bde15248c2827d113608cc83c40fb92f60d8c4cc40eb822213440a885090a22116c22191a509d61a0c37a908280a714340a8807d00b602c42e482ff023a0f941f38685131625a402981d3054501a60378001083a0644093805d00c6142428880050186136c49188e701d6199c07d815b02ee24bc22d892700d20d0c89b8685124a1b7c0b98139123e01d45e640fb91ce248c245842f05da041c04681731b520ddc48f406f8002064402e812700c61424002839b125623dc4bb836313290176093806300020eec0fa812700c600041dd80c30c8a056c23f806f02a20e6c02e80fb085e199c019850902a60c0c47d403382a200ca07dc1510a1201f405889af0cce027e2e4846880df0e6c0618005024e018c00083bb0c8a056c02e892b00de054c473406f885e03b407d87890f1a1dcc374850901fa248202ec001018619140ad808d0776018c09380050812136c1cd8191083a030437380b100ba05448ee86df01b6027c037842f05f2357c1ef88f280df23dc175898680bb24ac02e88e680c7049c00280c3000226b4496815100c625e40378f4f0136056a037c15109b6064447c84d11a122adc1bb898902e624f2031c0010186199c093850b000a24b40a889ad0a220e6c322899702b6057c1ef847f099223e40c88063131226dc316811708861e4435991a50dea1fac037923082a700040618f4f02b6049c1dd807d025311bc09441278a22001406180011226)))) (q (q (ReplayFast.packedGroup 6 0x1e603c80228157014426d80230002108c0c7841f0156101c2d380d101be14dc04340ab8046014403cc63101a1014601180010846063c0c880790156120c286813f00ca057407080512292462c81f873880cb0004032912d0a6a1b4c08e90ce81570004211818f083e01e41e2819102b6187c055810d012d02ae00080aa80f3008c00380790a1a03b40748065225a1a3429a85ed219d03b62868483000e00043ba80230846063c0c8815d01c213f4069806d2316117203cc001083e0f14211818f0322056c0768079021b23bc078892281db045c03c40e58b3e481a06fc1e50cc102ae30f815b022e0254145869716ba2a4a04bc0950d2e2a1a04ac2d715650226000894a810f18bc2d38543030648842f881b3056a087203cc0df121900ce07f8078804702b40118191031e00cc474891f0002107c1e2908301e21bb40ad86e10e8e03040e6893880672414011c001004602bc043815b083e0f14056818f022200cc07680f1021a42042fe87f90f1a1ba47ef8926810f000420f848309aa14340d481c3023a07c2019c023015a04440578001032203f4043808911e623e447b83ab0065022626d86350cc2000408f850d08ae025c44a813f050500ce0ad808d085e394c738820b19d5008e056818f0002044420f83c5004600cc000841f015a063c07284070322135428681a9010e022c2e785cd0bde01b42fa81fb011243d2011c001083e02b40c780e5078a064408888e701fa23c426d859b000205447f686ed0e8e1b843f8890111e6199c7e383ab1fbe2aec3c088ef0046039c05582cb012a075411285cd02dd0396000841f078a02b40c781910222049c072803382b6000401940e581ca000424184d52332021c060811d03f5049e07280ad0002107c2a0818f03220444072801d0002047c09a84db1ef63f842fe8f390b22049c0ad4135800223c447388f311fe0a441d582a081e303dc33b8d10806704dc4c48987124a03c401940e581ca038a088c0ad026a04e40c8818f027a000420f83c5210217f44728903123a2454489890f0222199c03a84d102ae406c37686ef0e8e166436c817d1ea2056c22b890a827b02b40c78191027204f204bc4db0b36256404b87ce827b2394481891d121a244c7c4836b00ea134409e86d501b6406c4874139815e04d431884db0cc23dec056818f032200043ba8dcf023e3cdc2f78fdb0a7e076c6954135845a02bc0008775015a063c09a4137822a0dac843825b050e24b209ac90f12062434484891b02ae18a40ef40d38a6606cc069412995c61a5c572412791ee23ec44e88f8824b00046ef411f8042004c05e918e823b17bc045411b95361a5c54e40df9206246c48786f31215014602880de82331a5c568410f821e045e0ad8107208d043e5138697144904361388934820b133424b40fd92021a5c47f40379e263b1401b814a81f70a0c13f81bb1e4500de00c803681e319dc07b40eb84060a0a063c53d024a031a074c4bb0c6e1c0a071c0071ec5037e369822a81af000429981d681a7173c69540cf8a1604e2064c4d90285031e00090c4818b000485640c3a3263fea060c50d055502e6000918c816f000408240af800245d2056c00108450286000841e813f0aa4103409b8c5e0b0a040c2130101025e31782b6812b0004195409380020cba048c0010651023e000832680f33cd408c407380020f62037c0010f6101a6000915080cb14340474049800206e4197804904f1018e090916080a718e416740478c2a169201fcd9b1cba1244730402387ae04d2002d0a9030d000e7b880d28003008c000839b000a00fc7bc80690006455c0f3815b08fe011c499851300a625fc30489c11366116c0be806f1339014e0a88b890fb22eaa023c003007e008c8ab815b000200140038f290736014c0a8806306a6056c300897b12e2011c4bb406382a20d4c4bc4053807e008c001915702b6000400280071e523de44918925061e249a001c06900020014003803f1ec63ca4001801d00c6008c002803f02b6014c0348001000e3d8c7948f79073624cc03288fe80d3001400084db049d014e0008023000a001c01f8f631e52000c00e839b0c82018c0038f291ef2056c26580531142361447740538c82187c083809511ce1904076805304ce36aa031cf4f09aa14340448177034e107400a85310a6a01cc0478159044605740f091bb018d00fe1de80058006227c0008023001600149308f2d00c6164417088cf1192234c46a8443085e13240aa866902f21da422940058046002c4d480230016000c4a7850b000200741cd800502e2054401f84dd00d2056c7a7850d050203fc25081430076465c3b085fd02963f74009810d098a00548f283c50cca413c37687470fba19f481a899280d3008c002800b00d2142c4d2847f0016116c4c989a120961e0c418403f82e2142c0058d0302b611fc265803f114228f4518860108b619a48258070807f05440058f9b14750016011800b0006253c01f800504e900fe0348023001600fc0ad8d0311ea008c00589a50046142c1cd80790dca0c8c896842d1d461ddc3748abb05bd01e622d850f0002008c005800303a218fc269850d05023d3c28582e5003a02b405789931012202c40389851342055433480cf0c520dbc08a844312c646941ea8481184e320c0e58be701921a7c37b81af23b6) (q (ReplayFast.packedGroup 6 0x401b818f084500de8518903009e0824496403580020b9400880bd001e428c00082e50022107c28a8181078a016c1b0815b10262432015c0191235008e1cb89ba801f003c03d80ad0126000401a801101420f140c781910eba1b4c069815b004602c4078892c804700d4369802301a60a5a011c195048e0974720400f8022029c00785b50e45003e00080ad001e024c03d8011014a145c28c86d3004600ac1db8296805706541228d32801f024c03d8011001e07a405284091a5e34f46ad828d003217bc01586d31aaa154475b879d0e420b1a015cd35007e355a007c09300f602940088037014e021c06f80e5000200ac007800d221e0a1415d82bd029a0352015c01100f200340f180bb00b200ac69282451a4d00ae0088079005608440fc806480b302e46a3402b8056004414e8a51076e34f467d8cbf016604cc02c91110e1502ee69c8d2f1a5232ec69181f905260edc52840b9848a356a053c56b014b01ec0498001006901ee00880ad032216dc39185670ad245242b5800100f642fc0714093a146004203dc09305fa032a027c3b7120500de2b5804f010d00b6241850d01710066056801121461904000802d006e17bc00c40799a5a34ec1228d4c806f19040168011214617bc01b856b0ace192a01bc641005a00dc0084019803201ec12e825100f2194c71840198032094c12390b31c8501ee03d8d3b048a34b203dc0bb0ca600fe1228d42805b000420f8011214605bc01685f10b7a0abc11c402d831e0044851800102de029c28a841f03221b4c2b280d302b603dc1f88517005a01ec05290bf007e186c2fa8f86805b000428a80d302de00b411a85bf231200fc85e804f01c247cc01440f78322004485180010a2a1b4c069815b02de03dc8c4803f217e020a07bc239002102ee3298d34817302e405d8efb0105038e2db807a817b18d4008851b09b642048518661017a0772065c0f7000225d400880cb12463a6c4bc890b2146056c0588977085e17241db8d5923a63552065c0f712ea000406580e320de25c2071c0f712ea032c0718981121625e40a8801107ca022447790830dd612b2065c97901ee25d4008890b21460edc058895d02e200044bd80d9019633ca07bc00b121502de05b801280f701ec008408b8002022a076c3b705fd023e4e08933019625b2024c0ff0092143426e81b70192465c0478fdd128103ae2868001225a1d848cb86d31a3a005a03ec601169a44fc56e406b828e23d2024c61120d100e60ad89a1085e268a01bc5b70e45002631e81210026484c26f804923963f842ec8009007200dc03540238482008a010c02100f9005e00b807c81d303ac03e4011802201f2072c24105890016120800481bf090488a40db84823c9202dc24100b5035e10f807c8117022c03e40d38482214a068c2410261031e1208164818b09040a440bf848212a205ec241037d02ee12092228173090411d40af848202fa055c241222d025e1209012812b0904808409184823aea043c2410381020e120823680f7090411e401d803a01f2011c16100450196032825d048a32ea03ccd4304a238e2032ccbd04a2337201fc065007e097412f8d631ad2124467e403f807e09a44224073921a0b3448740699dc20a7a032c86d058209846d88e8109223a1a00ec01d01f5018e00e81228037007400d4051803a3ce200ac01d0029012600e8dc4808f00749104043803a1f7a019c01d1fb500a600e8028804f0a9c0f140258022009c03e4021803a166c3e74013802600940218103000206740d180210066014400581a51045010e028800b009200840198047031a2144021885d1e9a217a028c0211011012601088090d320122023cf4f0002067401280130346042402382ee8093008446c800b10dd00b60d0819d231e00b2023c5470a72188a010c001002201f40d0819d0026008405d904c808718f403140339166002c42c40279a3a448c0c240239e0e058a00fc4730baa12d423c40199c92194c72a4017a13e425414140118046000400b84d50a1a00440d89157003e022c2f781b48023008c008851b002e455c0118001002241bc0f781250a1a120c069806500da05748c5903f01c21ce200bc0110002008c00b81b1015a107c28d819120de00648c480d700d242fc11f83ea8033024c048807b06960d241a380430441005e0ad80110002008c05680af083e146c0c8818f078a005c08b810f130203c408c4017820e187c04a809705161a5c30480ef20fe2a6a008c02300a206c400b80190022040400fc1b10002022c2f791728023143426a81b1018a44b401d80111e5e030c899401989aa00040c88032802f008c02881b10002451c20f8191031e02dc00b8019217a42fc00f8407200a06c410d82a71d1202e200fc0010eea01e200cc4db01ca011c8a3818f0322000420f81b1011e031416d801f0022009c2a48019080e08cc05e80b88033004400c80010eea020c3cc40178046000420f83c500a2451c0c7819102b6021c3ba801701ce01242fe807301fa03dc3fc878d0dd23f7c09440738a060a2c7c4811b020a3d0c3c180db2232293c1b78a48809306c403d80490086066a00bc1b1018a01a4039801f002246bc00b4087804606c40639147032243a403990bd00f340143cc40518002008c211841f0322063c02880ab12b201e4203808701a1) (ReplayFast.packedGroup 5 0x134057403380021452016c30b061a386a00dc0a30132092200ac00101a205ba006c19d0342062a001c0251326000c0ad80051352132c48880350019000e00b89ab000606244c24003800a000c4d44007932624440018985002a006c494864102aa001c0248f4e800f268c12b800704c618f44b182431349006e3208809031a018c0338256802b244401a80151325000e4c98001122200d40018033002b056c265800d8c02056c23f86690a1605544d189a5041e01c2001c6691222142c0aa80210006056c23f86010ff21e0c15989a2800700841b7811509a60cc433489110a16055440484830a1a13546818f4f00062adc07389751e1244b401d842d004a006c4b1801507aa268c92180c3134206dc8cb89a502fe042c0ee800d02d6425c06b802c806713644c986691222142c01a8f4f031a24a481086f30dda25d43ee80ff20d217f433e85c501d500b6035802105b2002c03a8904805738b47228d7d19ee3a0a012c0171355004e00b89ab00162472004c00f002600240008024802700043ba400980021dd40098011214618dc0028001015a064420f816f0106031c01685f90011004e00890a31ef246b406c80050032023c0078011000232e40088cf519e6097c6784009a17e01ba002c001005608c400280130056032c019863109b6000441a815b001202d440b8fb50042041c91980ef1b4236bc039800b00710026015823101f200cc1fe8009019600040108d030326041c158815a806700cc01b83b5019500de019805d076e00440cc403587560b7a019c90f07420ea40088910800b00440078005214605ba015c01309b6000401580431fc206740d085ef031500ae05b8032802718c428681411e5601b40098050804300dc47a800b11c9007e4d4800b1235005e011869912221a64011801702aa264a00bc0230d32007c47a8035134226944d185070cce00ac00b827307c617544c2879f08ae1b7c3e280ca802f26944d180ed1012136c00b809b0042011c04582650181005e28684db0002169c2f780c1002e03a200fc699004600d44d089a51e9e143433389a3005600047d6816901920b740658151076a03b400f8963049624ec06082050bde022a00fc3e7003d00d60ad847f0d32008c4d18511134a268401c845b0992244401a80cf132500d628388728057008c33f82568047004401f80350056000400c800f214632e4011403f811200de00888e5076e000400790a30eba05d447c4035806a063c0564035806a000400880cb001e428c01b864502b6023401f89150b9207b47408d6304ba397201fc011076e05443ea813b0bfa19d484090ab1ab100d6008800f006a))) (q (q (ReplayFast.packedGroup 4 0x846778e75041a07cc7418e2d129a02ac03080812212161401390ff0242014c00e40218002395c000803a8037003402f8045010900360008e1b001a006c0108cef00be14540f482fa804300041008e56803700040068e1b1cae062c28a802d1c5a15ec01782ad1cfa006c67780bf214a3a040d586f71dc2033473a401b800200b4716800d0036145472b8e1b006202cc01487050042036c37c8e811b6249542ae8e87035a0b9417a8e69018a3b12017c001005a38b40068515005e428c014402f8002491c677402d8002003404f818a8053000428a8e571c3602cc78180288043013404b400d800235f472b800d19de386c100803100ae00cc0c5809d004204b403b86b70df200a401b8e811cea15740d68301005d00860008d7d001a33bc70d803303160274010802d1cea0004099802f81b636c2016c0011cae08040178029800200f40d58e8319fe3a02006c0011cae00cc70d800d00aa018471681eb05321c1437c802903563a046f48cff248604ac7418e871b6200b4860402980020104057818a801b00040198041031602746be8e57001a174c01485f100020bec09781e91c5a39d4062841901e900ee1058e748073000472b84191ce9005e00080090022428c6ac8039002e247201cc011002e215a005c00b000626a403e8020806f) (ReplayFast.packedGroup 3 0x39d40898e810aa2008403481bd0e361ebc06580f306ea164a00dc01b002b0004013800d008a00540148e2c802b00046be8e571c8a16c400e800d038e15ec91387a90e0a1c3405587250f3a3a0c73a80a91d0e025400a80911b620b94734833501ba0b4c29086530055009e000802d004e38b2016c00d008a00a61099170804f00040108e57003a15ec01387651af9009e0008021004e3b8438d8e57052639d400e80291dae39f2014c00100fd009e0008e570af639d400e80cd21c639f403f8d7c804300340558876803b000473a8001001a00740258e5703d2082c0f98cef22e238b200ec0011cae07a4006819d02de)) (q (ReplayFast.packedGroup 2 0x160098005003d000e34d80190c82000c4888007006a340c005815a800300040068e85002e00e401285e10002000c06c828f1af9003600080171cae007473a82a5000200546778e57003a00342e980390be2085415f8e2c802b00040068e57003a009c722816f051a005404c802d1c5a15ec00d82191d06) (ReplayFast.packedGroup 1 0x3000a0024000802312390006001800500220edc0078009000200442e480231379))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25714 : (runProg 6 (evenMask 217) (s25714,get4 s25714 0) p25714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h62 h64 h78 h88 h92 h93 h104 h112 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u112 (R u104 Z2083 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2089 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2092 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2095 104) 112) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4004 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,Z4953,Z1001,Z1001⟩,⟨(R Z1621 u93 93),(R Z6186 u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u62 Z2958 62),(R (R Z7424 u88 88) u92 92),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4210 u93 93),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1146,(R Z5115 u78 78),Z1146,Z1146⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6534 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z3216 64),Z7778,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z505,(R (R Z4750 u8 8) u72 72),Z505,Z505⟩,⟨Z1321,(R Z5352 u93 93),Z1321,Z1321⟩,⟨(R u45 Z2334 45),(R Z6919 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3496⟩,⟨⟨Z758,(R (R Z4837 u8 8) u72 72),Z758,Z758⟩,⟨Z1434,(R Z5598 u93 93),Z1434,Z1434⟩,⟨(R u113 Z2603 113),Z7150,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4048 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4984 u103 103),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z6294,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2996,(R (R Z7502 u88 88) u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z231 65),(R Z4342 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1165,(R Z5151 u78 78),Z1165,Z1165⟩,⟨Z2204,Z6614,Z2204,Z2204⟩,Z3318⟩,⟨⟨(R u107 Z548 107),(R (R Z4769 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1351,Z5419,Z1351,Z1351⟩,⟨(R u49 Z2492 49),Z6942,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3551⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4859 u8 8) u72 72) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 Z1523 62),(R (R Z5731 u93 93) u102 102),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u120 Z2665 120),Z7239,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5018,Z1095,Z1095⟩,⟨(R Z1782 u102 102),Z6366,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z3052,Z7598,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4470 u93 93),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1222 u8 8),Z5216,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u107 Z2233 107),Z6727,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3373⟩,⟨⟨Z592,(R (R Z4793 u8 8) u72 72),Z592,Z592⟩,⟨Z1382,(R Z5458 u93 93),Z1382,Z1382⟩,⟨(R u113 Z2516 113),(R Z6975 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3585⟩,⟨⟨Z932,(R (R (R Z4886 u8 8) u72 72) u103 103),Z932,Z932⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),Z5974,(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2726 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4150 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R Z5085 u78 78),Z1111,Z1111⟩,⟨Z1961,Z6442,Z1961,Z1961⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7683 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4684,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1305 u93 93),(R (R Z5260 u93 93) u102 102),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 Z2300 45),(R Z6824 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3452⟩,⟨⟨Z676,(R (R (R Z4815 u8 8) u72 72) u93 93),Z676,Z676⟩,⟨Z1416,Z5515,Z1416,Z1416⟩,⟨(R u113 Z2550 113),Z7012,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3637⟩,⟨⟨Z984,Z4924,Z984,Z984⟩,⟨Z1589,Z6114,Z1589,Z1589⟩,⟨(R u120 Z2822 120),(R (R Z7341 u16 16) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4010 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1005,(R Z4959 u103 103),Z1005,Z1005⟩,⟨Z1625,Z6202,Z1625,Z1625⟩,⟨(R u62 Z2965 62),(R Z7430 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R Z4226 u103 103),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1150,(R Z5126 u78 78),Z1150,Z1150⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6550 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3250⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4754 u8 8) u72 72) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1325,(R Z5363 u93 93),Z1325,Z1325⟩,⟨(R u45 Z2338 45),(R Z6923 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3503⟩,⟨⟨(R Z776 u111 111),(R (R (R Z4841 u8 8) u72 72) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1439,(R Z5629 u102 102),Z1439,Z1439⟩,⟨(R u113 Z2614 113),(R Z7181 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,(R Z4991 u93 93),Z1063,Z1063⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6310 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u43 Z3009 43),(R Z7526 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z244,Z4359,Z244,Z244⟩,⟨Z1186,(R (R (R Z5165 u78 78) u102 102) u103 103),Z1186,Z1186⟩,⟨(R u43 Z2213 43),Z6642,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3324⟩,⟨⟨(R u107 Z558 107),(R (R Z4774 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1355 u92 92),(R Z5435 u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2499 49),(R Z6959 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3559⟩,⟨⟨Z905,(R (R Z4865 u8 8) u72 72),Z905,Z905⟩,⟨(R u62 Z1528 62),Z5776,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2678 u100 100),(R Z7250 u92 92),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4092 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,(R Z5061 u78 78),Z1099,Z1099⟩,⟨(R (R Z1833 u100 100) u103 103),Z6386,(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨Z3061,(R (R Z7643 u88 88) u92 92),Z3061,Z3061⟩⟩,⟨⟨Z319,(R Z4514 u93 93),Z319,Z319⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5224 u93 93),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u43 Z2244 43),Z6757,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3388⟩,⟨⟨(R Z614 u92 92),(R (R Z4800 u8 8) u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1398,(R (R Z5474 u100 100) u103 103),Z1398,Z1398⟩,⟨(R u113 Z2521 113),(R Z6980 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩,⟨⟨Z941,(R (R Z4902 u8 8) u72 72),Z941,Z941⟩,⟨Z1574,(R Z5990 u92 92),Z1574,Z1574⟩,⟨(R u62 Z2754 62),(R Z7323 u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4160 u78 78) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1115,(R Z5090 u78 78),Z1115,Z1115⟩,⟨(R Z1967 u40 40),(R Z6458 u88 88),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7701,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z463,(R (R Z4735 u8 8) u72 72),Z463,Z463⟩,⟨Z1309,(R Z5282 u100 100),Z1309,Z1309⟩,⟨(R u45 Z2310 45),(R Z6846 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3458⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4819 u8 8) u72 72) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1420,Z5529,Z1420,Z1420⟩,⟨(R u113 Z2554 113),Z7032,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3653⟩,⟨⟨Z989,(R Z4930 u103 103),Z989,Z989⟩,⟨Z1603,(R Z6130 u92 92),Z1603,Z1603⟩,⟨(R u120 Z2867 120),(R Z7366 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4018 u8 8) u72 72) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,Z4966,Z1009,Z1009⟩,⟨(R u64 Z1634 64),Z6222,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2982,(R Z7444 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z200 1),(R Z4270 u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1154,(R Z5132 u78 78),Z1154,Z1154⟩,⟨Z2175,(R Z6562 u92 92),Z2175,Z2175⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4758 u8 8) u72 72) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1333,Z5376,Z1333,Z1333⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6929 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3519⟩,⟨⟨(R u112 Z822 112),(R (R Z4848 u8 8) u72 72),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1477,(R Z5662 u93 93),Z1477,Z1477⟩,⟨Z2628,Z7194,Z2628,Z2628⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1071,(R Z5002 u93 93),Z1071,Z1071⟩,⟨Z1743,Z6330,Z1743,Z1743⟩,⟨(R u107 Z3031 107),(R (R Z7568 u88 88) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z267,Z4400,Z267,Z267⟩,⟨Z1190,(R Z5180 u78 78),Z1190,Z1190⟩,⟨(R u43 Z2221 43),Z6682,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3339⟩,⟨⟨Z573,(R (R Z4778 u8 8) u72 72),Z573,Z573⟩,⟨Z1360,(R Z5445 u100 100),Z1360,Z1360⟩,⟨(R u113 Z2506 113),Z6963,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3569⟩,⟨⟨Z920,(R (R (R Z4870 u8 8) u72 72) u100 100),Z920,Z920⟩,⟨Z1533,Z5895,Z1533,Z1533⟩,⟨(R u49 Z2694 49),Z7261,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4122 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5074 u78 78),Z1103,Z1103⟩,⟨Z1853,Z6406,Z1853,Z1853⟩,⟨Z3068,(R Z7652 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z343,(R Z4558 u102 102),Z343,Z343⟩,⟨Z1276,Z5244,Z1276,Z1276⟩,⟨(R u43 Z2251 43),(R (R Z6769 u16 16) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3417⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4804 u8 8) u72 72) u100 100),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1407 u92 92),(R Z5482 u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2525 49),(R Z6997 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩,⟨⟨Z960,(R Z4908 u78 78),Z960,Z960⟩,⟨Z1579,Z6002,Z1579,Z1579⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7329 u16 16),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z3854⟩⟩,⟨⟨⟨Z149,Z4190,Z149,Z149⟩,⟨Z1138,(R (R Z5095 u78 78) u103 103),Z1138,Z1138⟩,⟨Z2012,Z6498,Z2012,Z2012⟩,⟨(R u109 Z3145 109),(R Z7734 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z478,(R (R Z4739 u8 8) u72 72),Z478,Z478⟩,⟨Z1313,(R Z5297 u103 103),Z1313,Z1313⟩,⟨(R u109 Z2317 109),(R Z6889 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3464⟩,⟨⟨Z724,(R (R Z4826 u8 8) u72 72),Z724,Z724⟩,⟨Z1424,(R Z5563 u102 102),Z1424,Z1424⟩,⟨(R u113 Z2558 113),Z7102,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩,⟨⟨Z993,Z4939,Z993,Z993⟩,⟨Z1607,Z6150,Z1607,Z1607⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7399 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4028 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z4976,Z1031,Z1031⟩,⟨(R u64 Z1643 64),(R Z6242 u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2992,Z7456,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z221 65),(R Z4334 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,(R (R Z5142 u78 78) u93 93),Z1158,Z1158⟩,⟨Z2180,Z6586,Z2180,Z2180⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u43 Z532 43),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1341,(R Z5391 u102 102),Z1341,Z1341⟩,⟨(R u112 (R u104 Z2479 104) 112),Z6935,(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z4852 u8 8) u72 72) u93 93) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1490,(R Z5686 u102 102),Z1490,Z1490⟩,⟨(R Z2654 u56 56),(R Z7230 u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4076,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1090 u93 93),(R Z5012 u100 100),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R (R Z1778 u100 100) u102 102),Z6350,(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨(R u107 Z3041 107),(R Z7573 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z273 u8 8),Z4446,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1194,Z5210,Z1194,Z1194⟩,⟨(R u107 Z2226 107),(R Z6715 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3353⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4788 u8 8) u72 72) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1364,Z5451,Z1364,Z1364⟩,⟨(R u113 Z2510 113),Z6968,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3578⟩,⟨⟨Z926,(R (R (R Z4877 u8 8) u72 72) u102 102),Z926,Z926⟩,⟨Z1540,Z5958,Z1540,Z1540⟩,⟨(R u113 Z2718 113),Z7276,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4138 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,(R Z5078 u78 78),Z1107,Z1107⟩,⟨(R Z1863 u40 40),Z6422,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z3099 u128 128),(R Z7658 u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4586,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1284,Z5252,Z1284,Z1284⟩,⟨(R u107 Z2272 107),(R Z6796 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3434⟩,⟨⟨(R u45 Z637 45),(R (R Z4810 u8 8) u72 72),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1411 u92 92),Z5496,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2530 49),Z7005,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩,⟨⟨Z970,(R Z4915 u78 78),Z970,Z970⟩,⟨Z1585,Z6022,Z1585,Z1585⟩,⟨(R u120 Z2815 120),(R (R Z7334 u16 16) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4198,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1142 u88 88),(R Z5102 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2021 u40 40),Z6518,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z7739 u92 92),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨Z485,(R (R (R Z4743 u8 8) u72 72) u102 102),Z485,Z485⟩,⟨Z1317,Z5328,Z1317,Z1317⟩,⟨(R u109 Z2325 109),(R Z6905 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3489⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4830 u8 8) u72 72) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1428,Z5576,Z1428,Z1428⟩,⟨(R u49 Z2579 49),(R Z7130 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3680⟩,⟨⟨Z997,(R Z4944 u102 102),Z997,Z997⟩,⟨Z1617,(R Z6170 u16 16),Z1617,Z1617⟩,⟨(R u113 Z2934 113),Z7412,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4006 u8 8) u72 72) u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1002,Z4954,Z1002,Z1002⟩,⟨(R Z1622 u93 93),Z6190,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u62 Z2959 62),(R Z7425 u88 88),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4212 u93 93),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1147 u88 88),(R (R Z5116 u78 78) u93 93),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6537 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3218 64),Z7787,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4751 u8 8) u72 72) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1322,Z5353,Z1322,Z1322⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6920 u16 16) u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3498⟩,⟨⟨(R Z772 u111 111),(R (R (R Z4838 u8 8) u72 72) u93 93),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1435,(R Z5605 u93 93),Z1435,Z1435⟩,⟨(R u113 Z2604 113),(R Z7175 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4050 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4985,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6298,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R Z2997 u126 126),(R Z7507 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4344 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1166,(R Z5154 u78 78),Z1166,Z1166⟩,⟨Z2205,Z6618,Z2205,Z2205⟩,Z3321⟩,⟨⟨(R u107 Z551 107),(R (R Z4771 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1352,Z5425,Z1352,Z1352⟩,⟨(R u49 Z2493 49),Z6946,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4860 u8 8) u72 72) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1525,(R Z5740 u93 93),Z1525,Z1525⟩,⟨(R u120 Z2667 120),Z7240,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4086 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R Z5023 u100 100),Z1096,Z1096⟩,⟨(R u43 Z1789 43),Z6370,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z3056,Z7600,Z3056,Z3056⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4472 u93 93),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1223 u56 56),Z5219,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u107 Z2234 107),Z6728,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3375⟩,⟨⟨Z602,(R (R Z4796 u8 8) u72 72),Z602,Z602⟩,⟨Z1383,(R Z5461 u93 93),Z1383,Z1383⟩,⟨(R u113 Z2517 113),(R Z6977 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3586⟩,⟨⟨Z933,(R (R (R Z4888 u8 8) u72 72) u103 103),Z933,Z933⟩,⟨(R (R Z1571 u78 78) u126 126),Z5978,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨Z2731,(R (R Z7320 u16 16) u88 88),Z2731,Z2731⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4152 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,(R Z5087 u78 78),Z1112,Z1112⟩,⟨Z1962,(R Z6450 u88 88),Z1962,Z1962⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7688 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1306 u93 93),(R Z5265 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u45 Z2301 45),(R Z6829 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3454⟩,⟨⟨Z688,(R (R Z4816 u8 8) u72 72),Z688,Z688⟩,⟨Z1417,Z5518,Z1417,Z1417⟩,⟨(R u113 Z2551 113),Z7018,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨Z985,Z4925,Z985,Z985⟩,⟨Z1590,Z6118,Z1590,Z1590⟩,⟨Z2828,(R (R Z7353 u16 16) u92 92),Z2828,Z2828⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4011 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,Z4960,Z1006,Z1006⟩,⟨Z1627,Z6206,Z1627,Z1627⟩,⟨Z2970,(R Z7434 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z194,Z4232,Z194,Z194⟩,⟨Z1151,(R (R Z5127 u78 78) u93 93),Z1151,Z1151⟩,⟨Z2155,(R Z6554 u92 92),Z2155,Z2155⟩,Z3252⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4755 u8 8) u72 72) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1326,(R Z5370 u93 93),Z1326,Z1326⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6925 u16 16),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3505⟩,⟨⟨Z809,(R (R (R Z4842 u8 8) u72 72) u103 103),Z809,Z809⟩,⟨Z1467,(R Z5631 u102 102),Z1467,Z1467⟩,⟨(R u113 Z2616 113),Z7191,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3713⟩⟩,⟨⟨⟨Z35,Z4058,Z35,Z35⟩,⟨Z1064,(R Z4993 u100 100),Z1064,Z1064⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6314,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u43 Z3015 43),Z7531,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z247,Z4374,Z247,Z247⟩,⟨Z1187,(R (R Z5169 u78 78) u102 102),Z1187,Z1187⟩,⟨(R u43 Z2214 43),Z6646,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3325⟩,⟨⟨Z559,(R (R (R Z4775 u8 8) u72 72) u100 100),Z559,Z559⟩,⟨(R Z1356 u92 92),Z5437,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2500 49),Z6960,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3560⟩,⟨⟨Z906,(R (R Z4867 u8 8) u72 72),Z906,Z906⟩,⟨(R u62 Z1529 62),(R (R Z5793 u100 100) u102 102),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨Z2681,(R Z7255 u92 92),Z2681,Z2681⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4094 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1100,(R Z5063 u78 78),Z1100,Z1100⟩,⟨Z1840,Z6390,Z1840,Z1840⟩,⟨(R u64 Z3063 64),(R (R Z7647 u88 88) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z320,(R Z4542 u93 93),Z320,Z320⟩,⟨Z1254,(R Z5226 u100 100),Z1254,Z1254⟩,⟨(R u43 Z2245 43),(R Z6764 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3412⟩,⟨⟨(R Z615 u92 92),(R (R Z4801 u8 8) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1399,(R Z5475 u100 100),Z1399,Z1399⟩,⟨Z2522,Z6983,Z2522,Z2522⟩,Z3596⟩,⟨⟨Z957,(R Z4904 u78 78),Z957,Z957⟩,⟨Z1575,Z5994,Z1575,Z1575⟩,⟨(R Z2757 u56 56),(R Z7325 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4166 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1126,(R (R Z5091 u78 78) u93 93),Z1126,Z1126⟩,⟨Z1968,(R Z6478 u88 88),Z1968,Z1968⟩,⟨(R u45 Z3121 45),Z7702,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z471,(R (R Z4736 u8 8) u72 72),Z471,Z471⟩,⟨Z1310,(R Z5289 u102 102),Z1310,Z1310⟩,⟨(R u45 Z2312 45),Z6849,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3460⟩,⟨⟨(R Z695 u16 16),(R (R Z4820 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1421,(R Z5539 u93 93),Z1421,Z1421⟩,⟨(R u113 Z2555 113),(R Z7054 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩,⟨⟨Z990,Z4931,Z990,Z990⟩,⟨Z1604,Z6133,Z1604,Z1604⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7368 u16 16),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4020 u8 8) u72 72) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z4967,Z1018,Z1018⟩,⟨Z1636,Z6226,Z1636,Z1636⟩,⟨Z2986,(R Z7448 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z201 1),Z4292,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1155,(R Z5135 u78 78),Z1155,Z1155⟩,⟨Z2176,Z6570,Z2176,Z2176⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u43 Z521 43),(R (R (R (R Z4759 u8 8) u72 72) u78 78) u100 100),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1338,Z5379,Z1338,Z1338⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6930 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3521⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R Z4849 u8 8) u72 72) u93 93),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1483,(R Z5663 u100 100),Z1483,Z1483⟩,⟨(R Z2650 u56 56),Z7200,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4070,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,(R (R Z5003 u93 93) u100 100),Z1072,Z1072⟩,⟨Z1754,Z6334,Z1754,Z1754⟩,⟨(R u107 Z3033 107),(R Z7569 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z268 u8 8),Z4430,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1191,(R Z5191 u78 78),Z1191,Z1191⟩,⟨(R u43 Z2223 43),Z6690,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3345⟩,⟨⟨Z579,(R (R Z4781 u8 8) u72 72),Z579,Z579⟩,⟨Z1361,(R Z5446 u102 102),Z1361,Z1361⟩,⟨(R u113 Z2507 113),Z6964,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3570⟩,⟨⟨Z922,(R (R (R Z4873 u8 8) u72 72) u100 100),Z922,Z922⟩,⟨(R u62 Z1535 62),Z5903,(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨(R u49 Z2700 49),Z7263,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4124 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,(R Z5075 u78 78),Z1104,Z1104⟩,⟨(R Z1858 u40 40),(R Z6410 u92 92),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u64 Z3070 64),(R Z7653 u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4562 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1278,Z5246,Z1278,Z1278⟩,⟨(R u43 Z2252 43),(R Z6783 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3418⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4805 u8 8) u72 72) u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1408 u92 92),(R Z5485 u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2526 49),(R Z6999 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3614⟩,⟨⟨Z967,(R (R Z4910 u78 78) u93 93),Z967,Z967⟩,⟨Z1580,Z6010,Z1580,Z1580⟩,⟨Z2787,(R Z7330 u16 16),Z2787,Z2787⟩,Z3860⟩⟩,⟨⟨⟨Z151,Z4192,Z151,Z151⟩,⟨Z1139,(R Z5096 u78 78),Z1139,Z1139⟩,⟨(R Z2017 u40 40),Z6502,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7736 u92 92),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z480,(R (R (R Z4740 u8 8) u72 72) u93 93),Z480,Z480⟩,⟨Z1314,Z5300,Z1314,Z1314⟩,⟨(R u109 Z2322 109),Z6892,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3465⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4827 u8 8) u72 72) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1425,(R Z5565 u102 102),Z1425,Z1425⟩,⟨Z2574,(R Z7113 u88 88),Z2574,Z2574⟩,Z3675⟩,⟨⟨Z994,Z4940,Z994,Z994⟩,⟨Z1608,Z6154,Z1608,Z1608⟩,⟨(R u49 Z2902 49),(R Z7401 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R (R Z3978 u8 8) u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4038 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4979,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1646 u16 16),(R Z6250 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2993 u126 126),Z7457,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4336 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1160,(R (R Z5145 u78 78) u93 93),Z1160,Z1160⟩,⟨Z2201,Z6590,Z2201,Z2201⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1342,(R Z5394 u102 102),Z1342,Z1342⟩,⟨(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z6936 u92 92),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4853 u8 8) u72 72) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1519,Z5695,Z1519,Z1519⟩,⟨(R u120 Z2659 120),(R Z7234 u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4078 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1091,(R Z5013 u102 102),Z1091,Z1091⟩,⟨(R (R Z1779 u100 100) u102 102),(R Z6354 u88 88),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R u107 Z3042 107),(R Z7574 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4448,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1196 u88 88),(R Z5211 u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u107 Z2229 107),Z6718,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3357⟩,⟨⟨(R Z588 u16 16),(R (R Z4789 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1365,Z5453,Z1365,Z1365⟩,⟨(R u113 Z2511 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3581⟩,⟨⟨Z927,(R (R (R Z4880 u8 8) u72 72) u102 102),Z927,Z927⟩,⟨Z1556,Z5962,Z1556,Z1556⟩,⟨(R u113 Z2719 113),Z7285,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4140 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R (R Z5079 u78 78) u100 100),Z1108,Z1108⟩,⟨(R u45 Z1892 45),Z6430,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7660 u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4592 u100 100) u102 102),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1290,Z5255,Z1290,Z1290⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6801,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3436⟩,⟨⟨(R u109 Z657 109),(R (R Z4812 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1412,Z5498,Z1412,Z1412⟩,⟨(R u49 Z2531 49),Z7006,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩,⟨⟨Z971,(R Z4918 u78 78),Z971,Z971⟩,⟨Z1586,Z6050,Z1586,Z1586⟩,⟨(R u120 Z2817 120),(R (R Z7336 u16 16) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3873⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4202,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1143 u88 88),(R Z5103 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2022,Z6522,Z2022,Z2022⟩,⟨(R u62 Z3176 62),(R Z7752 u92 92),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z495,(R (R (R Z4744 u8 8) u72 72) u103 103),Z495,Z495⟩,⟨Z1318,Z5330,Z1318,Z1318⟩,⟨(R u109 Z2327 109),Z6908,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3491⟩,⟨⟨Z750,(R (R (R Z4831 u8 8) u72 72) u103 103),Z750,Z750⟩,⟨Z1429,(R Z5587 u93 93),Z1429,Z1429⟩,⟨(R u49 Z2588 49),Z7137,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3682⟩,⟨⟨Z998,Z4946,Z998,Z998⟩,⟨Z1618,Z6174,Z1618,Z1618⟩,⟨(R u113 Z2937 113),Z7414,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R Z3990 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4008 u8 8) u72 72) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,(R Z4957 u100 100),Z1003,Z1003⟩,⟨Z1623,(R Z6194 u92 92),Z1623,Z1623⟩,⟨Z2962,(R Z7426 u88 88),Z2962,Z2962⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4218 u100 100),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1148,(R Z5117 u78 78),Z1148,Z1148⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6538 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z3220 64),Z7791,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4752 u8 8) u72 72) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1323,(R Z5355 u102 102),Z1323,Z1323⟩,⟨(R u45 Z2336 45),(R Z6921 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3500⟩,⟨⟨(R Z773 u111 111),(R (R Z4839 u8 8) u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1436,Z5611,Z1436,Z1436⟩,⟨(R u113 Z2605 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z4988,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6306,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2998 u126 126),(R Z7512 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4346,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R (R (R Z5157 u78 78) u100 100) u102 102),Z1167,Z1167⟩,⟨Z2206,Z6634,Z2206,Z2206⟩,Z3322⟩,⟨⟨(R u107 Z554 107),(R (R Z4772 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1353,Z5428,Z1353,Z1353⟩,⟨(R u49 Z2495 49),(R Z6947 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3555⟩,⟨⟨Z883,(R (R (R Z4861 u8 8) u72 72) u103 103),Z883,Z883⟩,⟨(R u62 Z1526 62),(R (R Z5753 u100 100) u102 102),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨Z2669,Z7246,Z2669,Z2669⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4088 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1097,(R Z5030 u102 102),Z1097,Z1097⟩,⟨(R u43 Z1792 43),Z6374,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u64 Z3057 64),Z7601,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4484 u102 102),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5221,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u107 Z2240 107),(R Z6748 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3378⟩,⟨⟨(R Z612 u92 92),(R (R Z4798 u8 8) u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1385,(R Z5463 u93 93),Z1385,Z1385⟩,⟨(R u113 Z2518 113),(R Z6978 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩,⟨⟨Z934,(R (R Z4891 u8 8) u72 72),Z934,Z934⟩,⟨Z1572,(R Z5982 u88 88),Z1572,Z1572⟩,⟨Z2734,(R Z7321 u16 16),Z2734,Z2734⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4156 u78 78) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,(R Z5088 u78 78),Z1113,Z1113⟩,⟨(R Z1964 u40 40),(R (R Z6453 u88 88) u92 92),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z3105,(R Z7695 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4733 u8 8) u72 72) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R Z5267 u93 93),Z1307,Z1307⟩,⟨(R u45 Z2306 45),(R Z6839 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3455⟩,⟨⟨Z689,(R (R (R Z4817 u8 8) u72 72) u100 100),Z689,Z689⟩,⟨Z1418,(R Z5521 u93 93),Z1418,Z1418⟩,⟨(R u113 Z2552 113),Z7020,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩,⟨⟨Z986,(R Z4926 u93 93),Z986,Z986⟩,⟨Z1591,Z6126,Z1591,Z1591⟩,⟨Z2831,(R (R Z7357 u16 16) u92 92),Z2831,Z2831⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4012 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1007,Z4963,Z1007,Z1007⟩,⟨Z1630,Z6214,Z1630,Z1630⟩,⟨Z2975,Z7435,Z2975,Z2975⟩⟩,⟨⟨(R u1 Z195 1),Z4252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1152,(R Z5128 u78 78),Z1152,Z1152⟩,⟨Z2172,(R Z6558 u92 92),Z2172,Z2172⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z512,(R (R (R Z4756 u8 8) u72 72) u78 78),Z512,Z512⟩,⟨Z1327,(R Z5373 u100 100),Z1327,Z1327⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z6927 u16 16),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3506⟩,⟨⟨(R u112 Z810 112),(R (R Z4843 u8 8) u72 72),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1468,Z5640,Z1468,Z1468⟩,⟨(R u113 Z2617 113),(R Z7192 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4059,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,Z4996,Z1065,Z1065⟩,⟨Z1731,Z6318,Z1731,Z1731⟩,⟨(R u43 Z3018 43),Z7535,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z256,(R Z4378 u93 93),Z256,Z256⟩,⟨Z1188,(R (R Z5171 u78 78) u102 102),Z1188,Z1188⟩,⟨(R u43 Z2216 43),Z6674,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3326⟩,⟨⟨Z565,(R (R (R Z4776 u8 8) u72 72) u102 102),Z565,Z565⟩,⟨(R Z1357 u92 92),Z5442,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2502 49),(R Z6961 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3561⟩,⟨⟨Z907,(R (R (R (R Z4868 u8 8) u72 72) u100 100) u102 102),Z907,Z907⟩,⟨Z1531,(R (R Z5795 u100 100) u102 102),Z1531,Z1531⟩,⟨(R u49 Z2682 49),Z7257,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,(R Z5067 u78 78),Z1101,Z1101⟩,⟨Z1841,Z6394,Z1841,Z1841⟩,⟨(R u64 Z3065 64),(R (R Z7648 u88 88) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4544 u93 93),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1255,Z5235,Z1255,Z1255⟩,⟨(R u43 Z2246 43),(R Z6766 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3413⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4802 u8 8) u72 72) u93 93),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1403,(R Z5480 u100 100),Z1403,Z1403⟩,⟨(R u49 Z2523 49),(R Z6992 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3598⟩,⟨⟨Z958,(R Z4905 u78 78),Z958,Z958⟩,⟨Z1577,Z5997,Z1577,Z1577⟩,⟨(R u120 Z2764 120),(R Z7327 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3847⟩⟩,⟨⟨⟨Z139,(R Z4168 u78 78),Z139,Z139⟩,⟨Z1128,(R (R Z5093 u78 78) u100 100),Z1128,Z1128⟩,⟨(R Z1969 u40 40),(R Z6482 u88 88),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u45 Z3124 45),Z7703,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z472,(R (R Z4737 u8 8) u72 72),Z472,Z472⟩,⟨Z1311,(R Z5291 u102 102),Z1311,Z1311⟩,⟨(R u109 Z2314 109),Z6851,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨Z696,(R (R Z4823 u8 8) u72 72),Z696,Z696⟩,⟨Z1422,(R Z5556 u100 100),Z1422,Z1422⟩,⟨(R u113 Z2556 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3660⟩,⟨⟨Z991,Z4934,Z991,Z991⟩,⟨Z1605,Z6134,Z1605,Z1605⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z7380 u16 16),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4024 u8 8) u72 72) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,(R Z4968 u93 93),Z1019,Z1019⟩,⟨(R u64 Z1638 64),(R Z6234 u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2987,(R Z7451 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z206 1),Z4318,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1156,(R (R Z5138 u78 78) u93 93),Z1156,Z1156⟩,⟨Z2177,Z6574,Z2177,Z2177⟩,(R Z3263 u111 111)⟩,⟨⟨(R u43 Z522 43),(R (R (R (R Z4760 u8 8) u72 72) u78 78) u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1339,Z5381,Z1339,Z1339⟩,⟨(R u112 Z2474 112),Z6933,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3522⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4850 u8 8) u72 72) u93 93) u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1484,(R Z5664 u102 102),Z1484,Z1484⟩,⟨(R Z2651 u56 56),Z7218,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1084,(R Z5006 u93 93),Z1084,Z1084⟩,⟨Z1755,Z6338,Z1755,Z1755⟩,⟨(R u107 Z3035 107),(R Z7570 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z270 u8 8),Z4432,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1192,Z5208,Z1192,Z1192⟩,⟨(R u43 Z2224 43),Z6694,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3351⟩,⟨⟨Z581,(R (R Z4783 u8 8) u72 72),Z581,Z581⟩,⟨Z1362,(R Z5447 u103 103),Z1362,Z1362⟩,⟨(R u113 Z2508 113),Z6966,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3574⟩,⟨⟨Z923,(R (R (R Z4875 u8 8) u72 72) u100 100),Z923,Z923⟩,⟨(R u62 Z1538 62),Z5943,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u113 Z2708 113),Z7265,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3799⟩⟩,⟨⟨⟨Z88,(R Z4130 u78 78),Z88,Z88⟩,⟨Z1105,(R Z5076 u78 78),Z1105,Z1105⟩,⟨(R Z1859 u40 40),Z6414,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u64 Z3071 64),(R Z7655 u88 88),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4566,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1279,(R Z5247 u93 93),Z1279,Z1279⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6784,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3432⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4806 u8 8) u72 72) u103 103),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1409 u92 92),(R Z5487 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2528 49),Z7002,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩,⟨⟨Z968,(R Z4911 u78 78),Z968,Z968⟩,⟨Z1583,Z6014,Z1583,Z1583⟩,⟨Z2807,(R (R Z7332 u16 16) u88 88),Z2807,Z2807⟩,Z3861⟩⟩,⟨⟨⟨Z161,Z4194,Z161,Z161⟩,⟨Z1140,(R Z5099 u78 78),Z1140,Z1140⟩,⟨(R Z2018 u40 40),Z6506,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z7737 u92 92),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z483,(R (R Z4741 u8 8) u72 72),Z483,Z483⟩,⟨Z1315,Z5313,Z1315,Z1315⟩,⟨(R u109 Z2323 109),Z6897,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3467⟩,⟨⟨(R Z747 u16 16),(R (R Z4828 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1426,(R Z5569 u103 103),Z1426,Z1426⟩,⟨Z2575,(R Z7128 u92 92),Z2575,Z2575⟩,Z3677⟩,⟨⟨Z995,(R Z4941 u93 93),Z995,Z995⟩,⟨Z1615,Z6158,Z1615,Z1615⟩,⟨(R u113 Z2924 113),Z7406,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R (R Z3980 u8 8) u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4039 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4981,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1654,(R (R Z6254 u16 16) u92 92),Z1654,Z1654⟩,⟨(R Z2994 u126 126),Z7459,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4338 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R (R Z5147 u78 78) u93 93),Z1161,Z1161⟩,⟨Z2202,Z6594,Z2202,Z2202⟩,(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1343,(R Z5396 u102 102),Z1343,Z1343⟩,⟨(R u49 Z2490 49),Z6937,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4856 u8 8) u72 72) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1520,(R (R Z5722 u93 93) u100 100),Z1520,Z1520⟩,⟨(R u120 Z2661 120),(R Z7236 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4080 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1093 u93 93),(R Z5014 u103 103),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R (R Z1780 u100 100) u102 102),Z6358,(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨(R u107 Z3044 107),Z7579,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4458,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1197 u88 88),(R Z5213 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u107 Z2230 107),(R Z6719 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3359⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4791 u8 8) u72 72) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1371,(R (R Z5455 u93 93) u100 100),Z1371,Z1371⟩,⟨(R u113 Z2512 113),(R Z6973 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3582⟩,⟨⟨Z930,(R (R (R Z4882 u8 8) u72 72) u102 102),Z930,Z930⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R Z5966 u16 16),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2720 113),(R Z7294 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3813⟩⟩,⟨⟨⟨Z113,(R Z4142 u78 78),Z113,Z113⟩,⟨Z1109,(R (R Z5080 u78 78) u102 102),Z1109,Z1109⟩,⟨(R (R Z1939 u102 102) u103 103),Z6434,(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7669 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4626 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1302 u93 93),(R Z5258 u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6806 u88 88),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3439⟩,⟨⟨(R u109 Z659 109),(R (R Z4813 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1414,Z5507,Z1414,Z1414⟩,⟨(R u49 Z2532 49),Z7007,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩,⟨⟨Z979,(R Z4920 u78 78),Z979,Z979⟩,⟨Z1587,Z6102,Z1587,Z1587⟩,⟨(R u120 Z2818 120),(R (R Z7338 u16 16) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3874⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4206,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1144 u88 88),(R Z5105 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2102,Z6526,Z2102,Z2102⟩,⟨(R u62 Z3183 62),Z7772,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z500,(R (R Z4745 u8 8) u72 72),Z500,Z500⟩,⟨Z1319,Z5346,Z1319,Z1319⟩,⟨(R (R u109 Z2328 109) u111 111),Z6913,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3493⟩,⟨⟨Z755,(R (R Z4832 u8 8) u72 72),Z755,Z755⟩,⟨Z1430,Z5588,Z1430,Z1430⟩,⟨(R u49 Z2590 49),Z7141,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3683⟩,⟨⟨Z999,Z4949,Z999,Z999⟩,⟨(R Z1619 u93 93),Z6178,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨Z2946,Z7415,Z2946,Z2946⟩,(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4009 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1004,(R Z4958 u102 102),Z1004,Z1004⟩,⟨(R Z1624 u93 93),Z6198,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u62 Z2963 62),(R Z7429 u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R Z4222 u102 102),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1149,(R Z5124 u78 78),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6542 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3237,Z7792,Z3237,Z3237⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4753 u8 8) u72 72) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1324,Z5357,Z1324,Z1324⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6922 u16 16) u92 92),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3501⟩,⟨⟨(R Z775 u111 111),(R (R (R Z4840 u8 8) u72 72) u100 100),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1437,Z5614,Z1437,Z1437⟩,⟨(R u113 Z2613 113),(R Z7179 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4054,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z4990,Z1044,Z1044⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6309 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2999,(R Z7522 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z239 65),Z4348,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1185,(R (R Z5162 u78 78) u100 100),Z1185,Z1185⟩,⟨(R u43 Z2210 43),Z6638,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3323⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4773 u8 8) u72 72) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1354 u92 92),(R Z5434 u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2496 49),Z6950,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3557⟩,⟨⟨Z904,(R (R Z4862 u8 8) u72 72),Z904,Z904⟩,⟨Z1527,(R Z5762 u102 102),Z1527,Z1527⟩,⟨(R u120 Z2672 120),(R Z7248 u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4090 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,Z5044,Z1098,Z1098⟩,⟨(R u43 Z1793 43),Z6382,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u64 Z3059 64),Z7607,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z300,Z4503,Z300,Z300⟩,⟨(R (R Z1226 u8 8) u56 56),Z5223,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6754 u92 92),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3380⟩,⟨⟨Z613,(R (R Z4799 u8 8) u72 72),Z613,Z613⟩,⟨Z1397,(R (R Z5473 u100 100) u102 102),Z1397,Z1397⟩,⟨(R u113 Z2519 113),(R Z6979 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩,⟨⟨Z936,(R (R Z4893 u8 8) u72 72),Z936,Z936⟩,⟨Z1573,Z5986,Z1573,Z1573⟩,⟨(R u62 Z2751 62),(R (R Z7322 u16 16) u92 92),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4158 u78 78) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R Z5089 u78 78),Z1114,Z1114⟩,⟨(R Z1965 u40 40),(R (R Z6454 u88 88) u92 92),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7697,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z459,(R (R Z4734 u8 8) u72 72),Z459,Z459⟩,⟨Z1308,(R (R Z5278 u100 100) u103 103),Z1308,Z1308⟩,⟨(R u45 Z2308 45),(R Z6843 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3456⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4818 u8 8) u72 72) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1419,Z5526,Z1419,Z1419⟩,⟨(R u113 Z2553 113),Z7029,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3652⟩,⟨⟨Z988,(R Z4928 u100 100),Z988,Z988⟩,⟨Z1592,(R Z6129 u92 92),Z1592,Z1592⟩,⟨(R Z2839 u103 103),(R (R Z7360 u16 16) u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4016 u8 8) u72 72) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1008,Z4965,Z1008,Z1008⟩,⟨(R u64 Z1632 64),Z6218,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2976,Z7442,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z199 1),Z4266,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1153,(R (R Z5130 u78 78) u102 102),Z1153,Z1153⟩,⟨Z2174,(R Z6561 u92 92),Z2174,Z2174⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u43 Z516 43),(R (R (R (R Z4757 u8 8) u72 72) u78 78) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1330,(R Z5374 u102 102),Z1330,Z1330⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6928 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3517⟩,⟨⟨(R u112 Z813 112),(R (R Z4846 u8 8) u72 72),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1471,(R Z5660 u93 93),Z1471,Z1471⟩,⟨Z2626,Z7193,Z2626,Z2626⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,Z4999,Z1067,Z1067⟩,⟨Z1742,Z6322,Z1742,Z1742⟩,⟨(R u107 Z3028 107),Z7536,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z265,Z4383,Z265,Z265⟩,⟨Z1189,(R (R Z5175 u78 78) u103 103),Z1189,Z1189⟩,⟨(R u43 Z2218 43),Z6678,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3328⟩,⟨⟨Z568,(R (R (R Z4777 u8 8) u72 72) u103 103),Z568,Z568⟩,⟨(R Z1359 u92 92),(R Z5443 u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2505 49),Z6962,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566⟩,⟨⟨Z908,(R (R (R (R Z4869 u8 8) u72 72) u100 100) u103 103),Z908,Z908⟩,⟨(R u62 Z1532 62),(R (R Z5799 u100 100) u103 103),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u49 Z2688 49),Z7258,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,(R Z5070 u78 78),Z1102,Z1102⟩,⟨Z1852,(R Z6402 u88 88),Z1852,Z1852⟩,⟨Z3067,(R (R Z7650 u88 88) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z340,(R Z4554 u100 100),Z340,Z340⟩,⟨Z1275,Z5241,Z1275,Z1275⟩,⟨(R u43 Z2250 43),(R (R Z6767 u16 16) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3415⟩,⟨⟨(R Z617 u92 92),(R (R Z4803 u8 8) u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1404,(R (R Z5481 u102 102) u103 103),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z6996 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3603⟩,⟨⟨Z959,(R Z4906 u78 78),Z959,Z959⟩,⟨Z1578,Z5998,Z1578,Z1578⟩,⟨(R u120 Z2773 120),(R Z7328 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3849⟩⟩,⟨⟨⟨Z141,(R Z4186 u78 78),Z141,Z141⟩,⟨Z1130,(R (R Z5094 u78 78) u102 102),Z1130,Z1130⟩,⟨Z2008,(R Z6494 u92 92),Z2008,Z2008⟩,⟨(R u109 Z3143 109),(R Z7733 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z475,(R (R Z4738 u8 8) u72 72),Z475,Z475⟩,⟨Z1312,(R Z5295 u103 103),Z1312,Z1312⟩,⟨(R u109 Z2316 109),Z6852,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3463⟩,⟨⟨(R Z697 u16 16),(R (R Z4825 u8 8) u72 72),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1423,(R Z5558 u100 100),Z1423,Z1423⟩,⟨(R u113 Z2557 113),(R Z7063 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3671⟩,⟨⟨Z992,Z4938,Z992,Z992⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z7390 u16 16),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4026 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,Z4969,Z1025,Z1025⟩,⟨(R u64 Z1640 64),(R Z6238 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2988,Z7453,Z2988,Z2988⟩⟩,⟨⟨(R u1 Z213 1),Z4320,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1157,(R (R (R Z5140 u78 78) u93 93) u102 102),Z1157,Z1157⟩,⟨Z2178,Z6582,Z2178,Z2178⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z4761 u8 8) u72 72) u78 78) u103 103),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1340,(R Z5387 u100 100),Z1340,Z1340⟩,⟨(R u112 (R u104 Z2476 104) 112),(R Z6934 u88 88),(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z4851 u8 8) u72 72) u93 93) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1489,Z5669,Z1489,Z1489⟩,⟨(R Z2653 u56 56),(R Z7229 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4074,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1089 u93 93),(R Z5009 u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1756,Z6342,Z1756,Z1756⟩,⟨(R u107 Z3037 107),(R Z7571 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z272,(R Z4440 u102 102),Z272,Z272⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨(R u43 Z2225 43),Z6702,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3352⟩,⟨⟨(R Z586 u16 16),(R (R Z4784 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1363,Z5448,Z1363,Z1363⟩,⟨(R u113 Z2509 113),Z6967,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3575⟩,⟨⟨Z924,(R (R (R (R Z4876 u8 8) u72 72) u102 102) u103 103),Z924,Z924⟩,⟨(R u62 Z1539 62),Z5954,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u113 Z2714 113),Z7267,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4132 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1106,(R (R Z5077 u78 78) u93 93),Z1106,Z1106⟩,⟨(R Z1862 u40 40),Z6418,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z3076,(R Z7656 u88 88),Z3076,Z3076⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4568,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1283,(R Z5249 u100 100),Z1283,Z1283⟩,⟨(R u107 Z2271 107),(R Z6794 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3433⟩,⟨⟨(R u45 Z634 45),(R (R Z4807 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1410 u92 92),(R Z5488 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2529 49),Z7004,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩,⟨⟨Z969,(R (R Z4913 u78 78) u102 102),Z969,Z969⟩,⟨Z1584,Z6018,Z1584,Z1584⟩,⟨(R Z2809 u56 56),(R (R (R Z7333 u16 16) u88 88) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4196,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1141,(R Z5101 u78 78),Z1141,Z1141⟩,⟨(R Z2020 u40 40),Z6514,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z7738 u92 92),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z484,(R (R (R Z4742 u8 8) u72 72) u100 100),Z484,Z484⟩,⟨Z1316,Z5327,Z1316,Z1316⟩,⟨(R u109 Z2324 109),(R Z6901 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4829 u8 8) u72 72) u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1427,Z5574,Z1427,Z1427⟩,⟨(R u49 Z2576 49),(R Z7129 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3679⟩,⟨⟨Z996,Z4942,Z996,Z996⟩,⟨Z1616,Z6162,Z1616,Z1616⟩,⟨(R u113 Z2928 113),(R Z7411 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4040 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1038 u88 88),(R Z4982 u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z6282 u16 16),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R Z2995 u126 126),Z7481,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4340 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1164,(R (R Z5148 u78 78) u100 100),Z1164,Z1164⟩,⟨Z2203,Z6610,Z2203,Z2203⟩,Z3317⟩,⟨⟨(R u107 Z547 107),(R (R Z4768 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1350,Z5405,Z1350,Z1350⟩,⟨(R u49 Z2491 49),Z6938,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4858 u8 8) u72 72) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1522,(R (R Z5729 u93 93) u102 102),Z1522,Z1522⟩,⟨Z2663,(R Z7238 u92 92),Z2663,Z2663⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4082,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1094 u93 93),Z5015,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R Z1781 u100 100),(R Z6362 u92 92),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u107 Z3045 107),(R Z7588 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4460,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1206,(R Z5214 u102 102),Z1206,Z1206⟩,⟨(R u107 Z2232 107),Z6722,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3372⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4792 u8 8) u72 72) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1381,(R (R Z5456 u93 93) u102 102),Z1381,Z1381⟩,⟨(R u113 Z2515 113),(R Z6974 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3583⟩,⟨⟨Z931,(R (R (R Z4883 u8 8) u72 72) u103 103),Z931,Z931⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),Z5970,(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2725 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4146 u78 78) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1110,(R Z5082 u78 78),Z1110,Z1110⟩,⟨Z1950,Z6438,Z1950,Z1950⟩,⟨(R Z3102 u92 92),(R Z7680 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4628 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,(R (R Z5259 u93 93) u100 100),Z1304,Z1304⟩,⟨(R u107 Z2278 107),(R (R Z6819 u88 88) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3451⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4814 u8 8) u72 72),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1415,Z5509,Z1415,Z1415⟩,⟨(R u113 Z2549 113),Z7009,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩,⟨⟨Z983,Z4923,Z983,Z983⟩,⟨Z1588,Z6110,Z1588,Z1588⟩,⟨(R u120 Z2820 120),(R (R Z7339 u16 16) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3875⟩⟩,⟨⟨⟨Z175,Z4208,Z175,Z175⟩,⟨(R Z1145 u88 88),(R (R Z5107 u78 78) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6533 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3211,Z7774,Z3211,Z3211⟩⟩,⟨⟨Z501,(R (R Z4748 u8 8) u72 72),Z501,Z501⟩,⟨Z1320,Z5349,Z1320,Z1320⟩,⟨Z2329,(R Z6917 u16 16),Z2329,Z2329⟩,Z3495⟩,⟨⟨Z756,(R (R Z4835 u8 8) u72 72),Z756,Z756⟩,⟨Z1432,Z5595,Z1432,Z1432⟩,⟨(R u113 Z2602 113),Z7147,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3684⟩,⟨⟨Z1000,Z4952,Z1000,Z1000⟩,⟨(R Z1620 u93 93),Z6182,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u62 Z2952 62),Z7419,(R u62 Z2952 62),(R u62 Z2952 62)⟩,(R (R Z3998 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25714 ok25714)
