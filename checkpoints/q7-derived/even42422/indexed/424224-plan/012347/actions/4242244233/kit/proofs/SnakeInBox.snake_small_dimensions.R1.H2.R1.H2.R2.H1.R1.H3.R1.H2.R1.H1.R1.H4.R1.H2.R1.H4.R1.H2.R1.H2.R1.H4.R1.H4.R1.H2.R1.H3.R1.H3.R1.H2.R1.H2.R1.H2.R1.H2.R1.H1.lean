import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26144 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217431) (lf 3589) (lf 3589)) (node (lf 13838868007) (lf 13766462820380) (lf 13838868007) (lf 13838868007)) (node (lf 8470158879) (lf 5780013988191244) (lf 8470158879) (lf 8470158879)) (node (lf 27562537) (lf 8390122273298482) (lf 27562537) (lf 27562537))) (node (node (lf 7048438653193348) (lf 28505319452) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14641550885) (lf 8949358694788126) (lf 14641550885) (lf 14641550885)) (node (lf 102985) (lf 8388193027661836) (lf 102985) (lf 102985)) (lf 64874163)) (node (node (lf 12853773) (lf 54085198) (lf 12853773) (lf 12853773)) (node (lf 5478632320136138768) (lf 8951009841290284) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 108227) (lf 6908251439390740) (lf 108227) (lf 108227)) (lf 130687)) (node (node (lf 20574709896) (lf 12389920552984) (lf 20574709896) (lf 20574709896)) (node (lf 8668436843023510) (lf 34140126266) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 17209452237978) (lf 9023576535522340) (lf 17209452237978) (lf 17209452237978)) (lf 200999))) (node (node (node (lf 83603) (lf 216433) (lf 83603) (lf 83603)) (node (lf 86569) (lf 12805997094940) (lf 86569) (lf 86569)) (node (lf 25684700831) (lf 8313701114325004) (lf 25684700831) (lf 25684700831)) (node (lf 62772907) (lf 16248963387448) (lf 62772907) (lf 62772907))) (node (node (lf 72205) (lf 51206188) (lf 72205) (lf 72205)) (node (lf 62216869) (lf 34132786206) (lf 62216869) (lf 62216869)) (node (lf 8177095005538440) (lf 6274107298039822) (lf 8177095005538440) (lf 8177095005538440)) (lf 126583)) (node (node (lf 13380115) (lf 6062176698642448) (lf 13380115) (lf 13380115)) (node (lf 5516420955041973266) (lf 8738941802938414) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 42567) (lf 8386957150813204) (lf 42567) (lf 42567)) (lf 17557085609150)) (node (node (lf 3899402765) (lf 22588444696) (lf 3899402765) (lf 3899402765)) (node (lf 8739115545) (lf 8953900622737486) (lf 8739115545) (lf 8739115545)) (node (lf 52837) (lf 8386959566732326) (lf 52837) (lf 52837)) (lf 212277))) (node (node (node (lf 51726981) (lf 211867) (lf 51726981) (lf 51726981)) (node (lf 14103628297) (lf 54041628) (lf 14103628297) (lf 14103628297)) (node (lf 17071673) (lf 7329775639088140) (lf 17071673) (lf 17071673)) (node (lf 29138479) (lf 8317831799152708) (lf 29138479) (lf 29138479))) (node (node (lf 10611335695) (lf 45647406) (lf 10611335695) (lf 10611335695)) (node (lf 5444222897855679502) (lf 7471616398224424) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 6020685853485732934) (lf 12251140482062) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 127609)) (node (node (lf 28628560517) (lf 6344751189086224) (lf 28628560517) (lf 28628560517)) (node (lf 15717393957) (lf 25011713076) (lf 15717393957) (lf 15717393957)) (node (lf 23374409) (lf 8174203796737060) (lf 23374409) (lf 23374409)) (lf 220075)) (node (node (lf 8139281) (lf 8949220450527256) (lf 8139281) (lf 8139281)) (node (lf 50165419) (lf 5991532002289672) (lf 50165419) (lf 50165419)) (node (lf 124611) (lf 8386136275182640) (lf 124611) (lf 124611)) (lf 213313))) (node (node (node (lf 20573393543) (lf 51191824) (lf 20573393543) (lf 20573393543)) (node (lf 7931189803) (lf 6415534129699870) (lf 7931189803) (lf 7931189803)) (node (lf 26513989) (lf 8385994004389900) (lf 26513989) (lf 26513989)) (lf 33873457)) (node (node (lf 27824823947) (lf 14594750326842) (lf 27824823947) (lf 27824823947)) (node (lf 8386960926004366) (lf 8951421621282856) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 41551) (lf 8596276678510612) (lf 41551) (lf 41551)) (lf 17625670871272)) (node (node (lf 40185479) (lf 6556819495873552) (lf 40185479) (lf 40185479)) (node (lf 16791892478100) (lf 25817546806) (lf 16791892478100) (lf 16791892478100)) (node (lf 47691) (lf 12254093272100) (lf 47691) (lf 47691)) (lf 211229)) (node (node (lf 7125357093) (lf 27688737816) (lf 7125357093) (lf 7125357093)) (node (lf 8740697655) (lf 6697143594672136) (lf 8740697655) (lf 8740697655)) (node (lf 60132005) (lf 8319478382252080) (lf 60132005) (lf 60132005)) (lf 218445)))) (node (node (node (node (lf 69253) (lf 217435) (lf 69253) (lf 69253)) (node (lf 5299825683971458054) (lf 12530044393500) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5730834862954798110) (lf 9776970865676) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 17073763371208) (lf 16243326221368) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 3938827) (lf 13216058474526) (lf 3938827) (lf 3938827)) (node (lf 14642600461) (lf 8949633572697118) (lf 14642600461) (lf 14642600461)) (node (lf 5912387943877871624) (lf 9023435875342348) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 16271067733)) (node (node (lf 28089589389) (lf 17483252431956) (lf 28089589389) (lf 28089589389)) (node (lf 23802499729) (lf 34136456236) (lf 23802499729) (lf 23802499729)) (node (lf 15725791765) (lf 8597101312237588) (lf 15725791765) (lf 15725791765)) (lf 6886012574026480702)) (node (node (lf 29031214216) (lf 6344065068055576) (lf 29031214216) (lf 29031214216)) (node (lf 16255315509) (lf 28504533056) (lf 16255315509) (lf 16255315509)) (node (lf 47645) (lf 8174891259944998) (lf 47645) (lf 47645)) (lf 203051))) (node (node (node (lf 5511685) (lf 203659) (lf 5511685) (lf 5511685)) (node (lf 14103629349) (lf 12806265531420) (lf 14103629349) (lf 14103629349)) (node (lf 34275686047) (lf 5992632050796556) (lf 34275686047) (lf 34275686047)) (node (lf 55915) (lf 17624968783928) (lf 55915) (lf 55915))) (node (node (lf 11811341) (lf 12805219316782) (lf 11811341) (lf 11811341)) (node (lf 6589011495) (lf 6556272961281064) (lf 6589011495) (lf 6589011495)) (node (lf 40523) (lf 8314800894396430) (lf 40523) (lf 40523)) (lf 33353319)) (node (node (lf 47000211) (lf 20438855696) (lf 47000211) (lf 47000211)) (node (lf 25146779283) (lf 7473266470984750) (lf 25146779283) (lf 25146779283)) (node (lf 60951) (lf 9020688169994260) (lf 60951) (lf 60951)) (lf 33881665)) (node (node (lf 8138255) (lf 8737564460603416) (lf 8138255) (lf 8138255)) (node (lf 5622748059043647512) (lf 34156379256) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 118501) (lf 12117459623978) (lf 118501) (lf 118501)) (lf 214327))) (node (node (node (lf 37556871) (lf 219519) (lf 37556871) (lf 37556871)) (node (lf 14107824649) (lf 17488066179100) (lf 14107824649) (lf 14107824649)) (node (lf 50691761) (lf 9018625511934988) (lf 50691761) (lf 50691761)) (node (lf 34288291503) (lf 8390124689217604) (lf 34288291503) (lf 34288291503))) (node (node (lf 10615537167) (lf 13424772803636) (lf 10615537167) (lf 10615537167)) (node (lf 25682075279) (lf 7471891276133416) (lf 25682075279) (lf 25682075279)) (node (lf 6020685853350202382) (lf 8386956345506830) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 16271069753)) (node (node (lf 14588969297028) (lf 6133919832889360) (lf 14588969297028) (lf 14588969297028)) (node (lf 15718443541) (lf 26890768436) (lf 15718443541) (lf 15718443541)) (node (lf 23368217) (lf 6204153822991396) (lf 23368217) (lf 23368217)) (lf 203021)) (node (node (lf 17054233) (lf 7471614250740760) (lf 17054233) (lf 17054233)) (node (lf 49108635) (lf 5851894024521736) (lf 49108635) (lf 49108635)) (node (lf 30726757) (lf 14317294481456) (lf 30726757) (lf 30726757)) (lf 220481))) (node (node (node (lf 20573393541) (lf 13424765463576) (lf 20573393541) (lf 20573393541)) (node (lf 23533541003) (lf 8737702704864286) (lf 23533541003) (lf 23533541003)) (node (lf 30791797381) (lf 9019450145661964) (lf 30791797381) (lf 30791797381)) (lf 28627505)) (node (node (lf 6132957785691270) (lf 17068242825280) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 12869165) (lf 7259960945171500) (lf 12869165) (lf 12869165)) (node (lf 21271057) (lf 6696458010512404) (lf 21271057) (lf 21271057)) (lf 17625670340824)) (node (node (lf 41758343) (lf 8949631693648912) (lf 41758343) (lf 41758343)) (node (lf 8470687271) (lf 27696602166) (lf 8470687271) (lf 8470687271)) (node (lf 63051) (lf 13078728568868) (lf 63051) (lf 63051)) (lf 218397)) (node (node (lf 5263726380768838660) (lf 8951419473799192) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8740695599) (lf 8385993467518984) (lf 8740695599) (lf 8740695599)) (node (lf 62771943) (lf 9023440707180592) (lf 62771943) (lf 62771943)) (lf 216399)))) (node (node (node (node (lf 99973) (lf 197987) (lf 99973) (lf 99973)) (node (lf 24606232199) (lf 14591636559900) (lf 24606232199) (lf 24606232199)) (node (lf 34276212411) (lf 8383657542163468) (lf 34276212411) (lf 34276212411)) (node (lf 17073762832552) (lf 14319978842168) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 44898955) (lf 42810398) (lf 44898955) (lf 44898955)) (node (lf 45438629) (lf 8739489411272734) (lf 45438629) (lf 45438629)) (node (lf 31325523593) (lf 5850795318192142) (lf 31325523593) (lf 31325523593)) (lf 33484564149)) (node (node (lf 28089588361) (lf 65111672) (lf 28089588361) (lf 28089588361)) (node (lf 25950509713) (lf 24204830766) (lf 25950509713) (lf 25950509713)) (node (lf 8600134121530564) (lf 8597238751192084) (lf 8600134121530564) (lf 8600134121530564)) (lf 34560931519)) (node (node (lf 15481371) (lf 8736602387921944) (lf 15481371) (lf 15481371)) (node (lf 7664849433) (lf 28506630216) (lf 7664849433) (lf 7664849433)) (node (lf 48671) (lf 12254361707558) (lf 48671) (lf 48671)) (lf 216367))) (node (node (node (lf 39129733) (lf 215971) (lf 39129733) (lf 39129733)) (node (lf 7661178377) (lf 17479207775260) (lf 7661178377) (lf 7661178377)) (node (lf 34275679903) (lf 6696319497816076) (lf 34275679903) (lf 34275679903)) (node (lf 62248108) (lf 8387375104821310) (lf 62248108) (lf 62248108))) (node (node (lf 11839114384516) (lf 14179608861742) (lf 11839114384516) (lf 11839114384516)) (node (lf 8468585999) (lf 8948810281147432) (lf 8468585999) (lf 8468585999)) (node (lf 19696141) (lf 8385307078052878) (lf 19696141) (lf 19696141)) (lf 65400551)) (node (node (lf 11416121877) (lf 12526286288912) (lf 11416121877) (lf 11416121877)) (node (lf 8527149196461202) (lf 33331671086) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 111255) (lf 8390118246766612) (lf 111255) (lf 111255)) (lf 67501761)) (node (node (lf 21381065870) (lf 6767377047903256) (lf 21381065870) (lf 21381065870)) (node (lf 8471209515) (lf 5005819820644360) (lf 8471209515) (lf 8471209515)) (node (lf 117411) (lf 14316489175082) (lf 117411) (lf 117411)) (lf 201017))) (node (node (node (lf 43851399) (lf 13425300239376) (lf 43851399) (lf 43851399)) (node (lf 31317117577) (lf 6415121812836382) (lf 31317117577) (lf 31317117577)) (node (lf 34410429616) (lf 8315212942824460) (lf 34410429616) (lf 34410429616)) (node (lf 16455422287022) (lf 8390126299830352) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 27821153931) (lf 51210292) (lf 27821153931) (lf 27821153931)) (node (lf 25681548943) (lf 7050091124785192) (lf 25681548943) (lf 25681548943)) (node (lf 32132404879) (lf 5851895635134484) (lf 32132404879) (lf 32132404879)) (lf 6777925770117435448)) (node (node (lf 77335) (lf 8737563386861584) (lf 77335) (lf 77335)) (node (lf 47539877) (lf 33333243956) (lf 47539877) (lf 47539877)) (node (lf 65385173) (lf 6274934884556836) (lf 65385173) (lf 65385173)) (lf 203023)) (node (node (lf 18979) (lf 25004373016) (lf 18979) (lf 18979)) (node (lf 50689709) (lf 6274243931687944) (lf 50689709) (lf 50689709)) (node (lf 62247653) (lf 16791205081136) (lf 62247653) (lf 62247653)) (lf 211273))) (node (node (node (lf 27017941637) (lf 42807320) (lf 27017941637) (lf 27017941637)) (node (lf 8245123388097674) (lf 7049265148880926) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8036632260609156) (lf 8316587332369420) (lf 8036632260609156) (lf 8036632260609156)) (lf 12956659814027344)) (node (node (lf 7259959083474566) (lf 50366016) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 12869137) (lf 8738529217639468) (lf 12869137) (lf 12869137)) (node (lf 28105872017) (lf 9018626585676820) (lf 28105872017) (lf 28105872017)) (lf 32302651)) (node (node (lf 78361) (lf 26881331216) (lf 78361) (lf 78361)) (node (lf 5588619561984091158) (lf 34139077686) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 113363) (lf 16789594468388) (lf 113363) (lf 113363)) (lf 218399)) (node (node (lf 30783392389) (lf 11840967949340) (lf 30783392389) (lf 30783392389)) (node (lf 17062723119) (lf 13487288905736) (lf 17062723119) (lf 17062723119)) (node (lf 62770887) (lf 13080607617074) (lf 62770887) (lf 62770887)) (lf 212309)))) (node (node (node (node (lf 99975) (lf 216427) (lf 99975) (lf 99975)) (node (lf 8104935923207842) (lf 12392873352220) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25954180767) (lf 6202638773266444) (lf 25954180767) (lf 25954180767)) (node (lf 62248651) (lf 15970863194168) (lf 62248651) (lf 62248651))) (node (node (lf 53288587) (lf 14591120418856) (lf 53288587) (lf 53288587)) (node (lf 46488229) (lf 28495620126) (lf 46488229) (lf 46488229)) (node (lf 31329723081) (lf 8172963893356558) (lf 31329723081) (lf 31329723081)) (lf 17075377129652)) (node (node (lf 14313150027912) (lf 66684542) (lf 14313150027912) (lf 14313150027912)) (node (lf 91699) (lf 24473267246) (lf 91699) (lf 91699)) (node (lf 8600133718083732) (lf 16237689073684) (lf 8600133718083732) (lf 8600133718083732)) (lf 17626477227246)) (node (node (lf 49102491) (lf 6415121007530008) (lf 49102491) (lf 49102491)) (node (lf 8739121689) (lf 34143796296) (lf 8739121689) (lf 8739121689)) (node (lf 57782480) (lf 16240104992806) (lf 57782480) (lf 57782480)) (lf 203057))) (node (node (node (lf 43326085) (lf 199555) (lf 43326085) (lf 43326085)) (node (lf 6587435529) (lf 50364444) (lf 6587435529) (lf 6587435529)) (node (lf 8950050334530718) (lf 6274244468558860) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 29152847) (lf 8390123883911230) (lf 29152847) (lf 29152847))) (node (node (lf 23122482308) (lf 17065826906158) (lf 23122482308) (lf 23122482308)) (node (lf 14910510631) (lf 8738116363905064) (lf 14910510631) (lf 14910510631)) (node (lf 11688643993831436) (lf 6697144399978510) (lf 11688643993831436) (lf 11688643993831436)) (lf 66973415)) (node (node (lf 24333593235) (lf 6414432739015696) (lf 24333593235) (lf 24333593235)) (node (lf 7664330277) (lf 6767930561817652) (lf 7664330277) (lf 7664330277)) (node (lf 102039) (lf 9023574388038676) (lf 102039) (lf 102039)) (lf 203659)) (node (node (lf 13078081645710) (lf 6415945641256984) (lf 13078081645710) (lf 13078081645710)) (node (lf 11056284949046314) (lf 8313150821636104) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 118435) (lf 12255703884848) (lf 118435) (lf 118435)) (lf 215355))) (node (node (node (lf 70153) (lf 17068640497680) (lf 70153) (lf 70153)) (node (lf 15965644998792) (lf 22590017566) (lf 15965644998792) (lf 15965644998792)) (node (lf 102083) (lf 6908250365648908) (lf 102083) (lf 102083)) (node (lf 29153897) (lf 9023585662327912) (lf 29153897) (lf 29153897))) (node (node (lf 23529857679) (lf 51211318) (lf 23529857679) (lf 23529857679)) (node (lf 32123997839) (lf 26887622696) (lf 32123997839) (lf 32123997839)) (node (lf 16383207115918) (lf 11289873106964) (lf 16383207115918) (lf 16383207115918)) (lf 33485089513)) (node (node (lf 14433815) (lf 23391656976) (lf 14433815) (lf 14433815)) (node (lf 47532693) (lf 8738530559816758) (lf 47532693) (lf 47532693)) (node (lf 111257) (lf 8315628480913444) (lf 111257) (lf 111257)) (lf 205077)) (node (node (lf 84643) (lf 25809682456) (lf 84643) (lf 84643)) (node (lf 50427052) (lf 8596412506852360) (lf 50427052) (lf 50427052)) (node (lf 64346853) (lf 8176266991667248) (lf 64346853) (lf 64346853)) (lf 211277))) (node (node (node (lf 27022140041) (lf 26220194844) (lf 27022140041) (lf 27022140041)) (node (lf 6588487205) (lf 6767927609027614) (lf 6588487205) (lf 6588487205)) (node (lf 5876288089845695494) (lf 8316999649232908) (lf 5876288089845695494) (lf 5876288089845695494)) (lf 30729779)) (node (node (lf 6581132813) (lf 17069324955720) (lf 6581132813) (lf 6581132813)) (node (lf 12868113) (lf 26888671276) (lf 12868113) (lf 12868113)) (node (lf 43603) (lf 8596688995374100) (lf 43603) (lf 43603)) (lf 66975419)) (node (node (lf 14955017) (lf 8953892301238288) (lf 14955017) (lf 14955017)) (node (lf 16930540709030) (lf 27697650746) (lf 16930540709030) (lf 16930540709030)) (node (lf 108187) (lf 9020278000614436) (lf 108187) (lf 108187)) (lf 202021)) (node (node (lf 8034428933981316) (lf 11979749609500) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 17062196791) (lf 8386955540200456) (lf 17062196791) (lf 17062196791)) (node (lf 119401) (lf 8316592432643122) (lf 119401) (lf 119401)) (lf 221525))))) (node (node (node (node (node (lf 5639) (lf 218455) (lf 5639) (lf 5639)) (node (lf 5298136284355380230) (lf 17065010286620) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062194735) (lf 5850382732893196) (lf 17062194735) (lf 17062194735)) (node (lf 16267907625) (lf 9023578414570546) (lf 16267907625) (lf 16267907625))) (node (node (lf 7048439726935172) (lf 83484) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14641550861) (lf 7471889933956126) (lf 14641550861) (lf 14641550861)) (node (lf 5912387943877872708) (lf 8319473550413836) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 8813030826419378)) (node (node (lf 12853769) (lf 54101582) (lf 12853769) (lf 12853769)) (node (lf 25950510765) (lf 28499290156) (lf 25950510765) (lf 25950510765)) (node (lf 124627) (lf 8174888844025876) (lf 124627) (lf 124627)) (lf 17347436095)) (node (node (lf 14863981684872) (lf 13214557419544) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739122741) (lf 26893914176) (lf 8739122741) (lf 8739122741)) (node (lf 113245) (lf 6274935152992294) (lf 113245) (lf 113245)) (lf 202023))) (node (node (node (lf 99987) (lf 218023) (lf 99987) (lf 99987)) (node (lf 6587436581) (lf 14180391872540) (lf 6587436581) (lf 6587436581)) (node (lf 34275686071) (lf 8384069859026956) (lf 34275686071) (lf 34275686071)) (node (lf 65918635) (lf 16386939738168) (lf 65918635) (lf 65918635))) (node (node (lf 6047408653) (lf 12392902453294) (lf 6047408653) (lf 6047408653)) (node (lf 62216845) (lf 8737566608087080) (lf 62216845) (lf 62216845)) (node (lf 8177645701663880) (lf 11289067800590) (lf 8177645701663880) (lf 8177645701663880)) (lf 33354359)) (node (node (lf 13381139) (lf 6132545443344400) (lf 13381139) (lf 13381139)) (node (lf 25146780339) (lf 25815449646) (lf 25146780339) (lf 25146780339)) (node (lf 61011) (lf 8598063384919060) (lf 61011) (lf 61011)) (lf 131713)) (node (node (lf 7612941) (lf 8948395816800280) (lf 7612941) (lf 7612941)) (node (lf 16257413673) (lf 34145369166) (lf 16257413673) (lf 16257413673)) (node (lf 58983) (lf 8390120662685734) (lf 58983) (lf 58983)) (lf 219445))) (node (node (node (lf 6907426824589445) (lf 213375) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 7663276553) (lf 55617564) (lf 7663276553) (lf 7663276553)) (node (lf 17071665) (lf 8174200575511564) (lf 17071665) (lf 17071665)) (node (lf 17074789935) (lf 8319481066606660) (lf 17074789935) (lf 17074789935))) (node (node (lf 10615529999) (lf 51207214) (lf 10615529999) (lf 10615529999)) (node (lf 23802500751) (lf 8738253802859560) (lf 23802500751) (lf 23802500751)) (node (lf 6020121941324106766) (lf 8315762967077902) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 16271600185)) (node (node (lf 28635902613) (lf 7048438636105744) (lf 28635902613) (lf 28635902613)) (node (lf 15717393941) (lf 8738942608244788) (lf 15717393941) (lf 15717393941)) (node (lf 31765077) (lf 8314941286140964) (lf 31765077) (lf 31765077)) (lf 222127)) (node (node (lf 17055257) (lf 6767926803721240) (lf 17055257) (lf 17055257)) (node (lf 50165403) (lf 6202638236395528) (lf 50165403) (lf 50165403)) (node (lf 124579) (lf 8597242509288496) (lf 124579) (lf 124579)) (lf 215361))) (node (node (node (lf 22720877191) (lf 26212317208) (lf 22720877191) (lf 22720877191)) (node (lf 7931188747) (lf 6556271619103774) (lf 7931188747) (lf 7931188747)) (node (lf 19171845) (lf 9019312706707468) (lf 19171845) (lf 19171845)) (lf 29139505)) (node (node (lf 23529856647) (lf 48842298) (lf 23529856647) (lf 23529856647)) (node (lf 8386960926002318) (lf 33330098216) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 21274185) (lf 9018489146722324) (lf 21274185) (lf 21274185)) (lf 17625670871256)) (node (node (lf 48050839) (lf 24465402896) (lf 48050839) (lf 48050839)) (node (lf 93751) (lf 8950049110786102) (lf 93751) (lf 93751)) (node (lf 63069) (lf 8315765919867940) (lf 63069) (lf 63069)) (lf 212253)) (node (node (lf 5262036981152760836) (lf 8951007156935704) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8740697647) (lf 6908249828777992) (lf 8740697647) (lf 8740697647)) (node (lf 8601235784829092) (lf 8600953361059888) (lf 8601235784829092) (lf 8601235784829092)) (lf 210255)))) (node (node (node (node (lf 71301) (lf 218459) (lf 71301) (lf 71301)) (node (lf 5299825684776764422) (lf 12804923349020) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25954186935) (lf 6694807669316620) (lf 25954186935) (lf 25954186935)) (node (lf 17073763371176) (lf 16380765699128) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 11279883) (lf 13426109218846) (lf 11279883) (lf 11279883)) (node (lf 14641547789) (lf 8738939655454750) (lf 14641547789) (lf 14641547789)) (node (lf 27030030985) (lf 9023573314296844) (lf 27030030985) (lf 27030030985)) (lf 16271059509)) (node (node (lf 23794622089) (lf 65073187) (lf 23794622089) (lf 23794622089)) (node (lf 25950510737) (lf 6415948594047022) (lf 25950510737) (lf 25950510737)) (node (lf 6128983214411523140) (lf 9019313780449300) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 6886012573489609790)) (node (node (lf 29031213192) (lf 6414433812757528) (lf 29031213192) (lf 29031213192)) (node (lf 8739122729) (lf 33336389696) (lf 8739122729) (lf 8739122729)) (node (lf 113365) (lf 8315628749348902) (lf 113365) (lf 113365)) (lf 211245))) (node (node (node (lf 9705989) (lf 211321) (lf 9705989) (lf 9705989)) (node (lf 7663276583) (lf 14592978742300) (lf 7663276583) (lf 7663276583)) (node (lf 25683648159) (lf 6203738284902412) (lf 25683648159) (lf 25683648159)) (node (lf 55909) (lf 7331843934292030) (lf 55909) (lf 55909))) (node (node (lf 4829408839209325572) (lf 13425308103726) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 8468586023) (lf 7259960408300584) (lf 8468586023) (lf 8468586023)) (node (lf 28089931) (lf 9018488341415950) (lf 28089931) (lf 28089931)) (lf 33353271)) (node (node (lf 7400970914441363) (lf 8947295231422480) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32664022707) (lf 27694505006) (lf 32664022707) (lf 32664022707)) (node (lf 6165082517612825622) (lf 8317825356701716) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33878593)) (node (node (lf 16530959) (lf 23125317656) (lf 16530959) (lf 16530959)) (node (lf 5624718865320142888) (lf 18275397640) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 120549) (lf 6697148158074922) (lf 120549) (lf 120549)) (lf 219447))) (node (node (node (lf 39654023) (lf 221567) (lf 39654023) (lf 39654023)) (node (lf 22726658697) (lf 66649116) (lf 22726658697) (lf 22726658697)) (node (lf 67470015) (lf 6204150601765900) (lf 67470015) (lf 67470015)) (node (lf 34288279215) (lf 9023443391535172) (lf 34288279215) (lf 34288279215))) (node (node (lf 4865508142411944966) (lf 17066632212532) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32124526223) (lf 8738528680768552) (lf 32124526223) (lf 32124526223)) (node (lf 32132931271) (lf 8390117441460238) (lf 32132931271) (lf 32132931271)) (lf 17345860153)) (node (node (lf 14592728181394) (lf 6345026066995216) (lf 14592728181394) (lf 14592728181394)) (node (lf 15717386773) (lf 8739904680926260) (lf 15717386773) (lf 15717386773)) (node (lf 31765017) (lf 6696735035905060) (lf 31765017) (lf 31765017)) (lf 204045)) (node (node (lf 17054225) (lf 8738251655375896) (lf 17054225) (lf 17054225)) (node (lf 65894059) (lf 6203737748031496) (lf 65894059) (lf 65894059)) (node (lf 28625445) (lf 15966568214576) (lf 28625445) (lf 28625445)) (lf 222127))) (node (node (node (lf 22720877189) (lf 13425302336536) (lf 22720877189) (lf 22720877189)) (node (lf 31590276779) (lf 23395327006) (lf 31590276779) (lf 31590276779)) (node (lf 15696547384002) (lf 13075507343372) (lf 15696547384002) (lf 15696547384002)) (lf 33872433)) (node (node (lf 7258857692533894) (lf 17068653080640) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8737021481) (lf 23398997036) (lf 8737021481) (lf 8737021481)) (node (lf 41489) (lf 8174201649253396) (lf 41489) (lf 41489)) (lf 128635)) (node (node (lf 48053911) (lf 8738937776406544) (lf 48053911) (lf 48053911)) (node (lf 8470160935) (lf 28501911606) (lf 8470160935) (lf 8470160935)) (node (lf 38427) (lf 15964957601828) (lf 38427) (lf 38427)) (lf 220445)) (node (node (lf 5263726381305709572) (lf 33325903896) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8740695583) (lf 8597099701624840) (lf 8740695583) (lf 8740695583)) (node (lf 64869095) (lf 8601365677923376) (lf 64869095) (lf 64869095)) (lf 218447)))) (node (node (node (node (lf 71303) (lf 200035) (lf 71303) (lf 71303)) (node (lf 31052354215) (lf 17065547159580) (lf 31052354215) (lf 31052354215)) (node (lf 25954184879) (lf 9016976244481036) (lf 25954184879) (lf 25954184879)) (node (lf 6525512327493358634) (lf 15969252575288) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 53287563) (lf 41453086) (lf 53287563) (lf 53287563)) (node (lf 23264578189) (lf 26885001246) (lf 23264578189) (lf 23264578189)) (node (lf 31327621829) (lf 6202639041701902) (lf 31327621829) (lf 31327621829)) (lf 33484548789)) (node (node (lf 28097979021) (lf 17488075881592) (lf 28097979021) (lf 28097979021)) (node (lf 25950507665) (lf 6556823522405422) (lf 25950507665) (lf 25950507665)) (node (lf 7755433910044820) (lf 9019451219403796) (lf 7755433910044820) (lf 7755433910044820)) (lf 34560929471)) (node (node (lf 15482395) (lf 21246262296) (lf 15482395) (lf 15482395)) (node (lf 16255315497) (lf 8951425916250184) (lf 16255315497) (lf 16255315497)) (node (lf 67484369) (lf 13078997004326) (lf 67484369) (lf 67484369)) (lf 220463))) (node (node (node (lf 43324037) (lf 217465) (lf 43324037) (lf 43324037)) (node (lf 14107824679) (lf 14593515615260) (lf 14107824679) (lf 14107824679)) (node (lf 6768549873409182) (lf 8314800625960972) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 31871060140) (lf 8317830993846334) (lf 31871060140) (lf 31871060140))) (node (node (lf 19364385924) (lf 14182430317614) (lf 19364385924) (lf 19364385924)) (node (lf 14914708015) (lf 6415947788740648) (lf 14914708015) (lf 14914708015)) (node (lf 28609037) (lf 9018625780370446) (lf 28609037) (lf 28609037)) (lf 65400503)) (node (node (lf 11422413333) (lf 17061789054992) (lf 11422413333) (lf 11422413333)) (node (lf 8527424074368146) (lf 8953896327770158) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 126675) (lf 8601224480872468) (lf 126675) (lf 126675)) (lf 67498689)) (node (node (lf 25543128214) (lf 7471064494922776) (lf 25543128214) (lf 25543128214)) (node (lf 7932237339) (lf 6202088480577544) (lf 7932237339) (lf 7932237339)) (node (lf 120551) (lf 16240641863722) (lf 120551) (lf 120551)) (lf 205113))) (node (node (node (lf 52240007) (lf 13216054804496) (lf 52240007) (lf 52240007)) (node (lf 31319216777) (lf 6555859302240286) (lf 31319216777) (lf 31319216777)) (node (lf 35395) (lf 6274931663331340) (lf 35395) (lf 35395)) (node (lf 17486886575278) (lf 8601232533936208) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 21378702983) (lf 14592999467062) (lf 21378702983) (lf 21378702983)) (node (lf 32128196267) (lf 8738940997632040) (lf 32128196267) (lf 32128196267)) (node (lf 32132402831) (lf 5992633124538388) (lf 32132402831) (lf 32132402831)) (lf 6777925770117427256)) (node (node (lf 8139287) (lf 23123220496) (lf 8139287) (lf 8139287)) (node (lf 47539861) (lf 8953897133076532) (lf 47539861) (lf 47539861)) (node (lf 56994457) (lf 12116654317604) (lf 56994457) (lf 56994457)) (lf 204047)) (node (node (lf 20003) (lf 7261195211407384) (lf 20003) (lf 20003)) (node (lf 49113773) (lf 11425701448712) (lf 49113773) (lf 49113773)) (node (lf 64344805) (lf 17615841947696) (lf 64344805) (lf 64344805)) (lf 213321))) (node (node (node (lf 27022135941) (lf 51195928) (lf 27022135941) (lf 27022135941)) (node (lf 8245948021818506) (lf 8738115021727774) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 15696546595972) (lf 8386956077071372) (lf 15696546595972) (lf 15696546595972)) (lf 12956659814015024)) (node (node (lf 7259959083209862) (lf 51216448) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 6588486161) (lf 25009615916) (lf 6588486161) (lf 6588486161)) (node (lf 54894225) (lf 6204151675507732) (lf 54894225) (lf 54894225)) (lf 32298555)) (node (node (lf 7656975881) (lf 27686640656) (lf 7656975881) (lf 7656975881)) (node (lf 5588619561984085014) (lf 25818595386) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 113355) (lf 17614231334948) (lf 113355) (lf 113355)) (lf 205089)) (node (node (lf 6345029317903492) (lf 12528165338140) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 17062723103) (lf 15961199505416) (lf 17062723103) (lf 17062723103)) (node (lf 62770855) (lf 16241715605554) (lf 62770855) (lf 62770855)) (lf 214357)))) (node (node (node (node (lf 75403) (lf 205711) (lf 75403) (lf 75403)) (node (lf 8104385361822854) (lf 17065815596060) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 34276212399) (lf 6273007517968396) (lf 34276212399) (lf 34276212399)) (node (lf 62248619) (lf 16245742149688) (lf 62248619) (lf 62248619))) (node (node (lf 44906123) (lf 14594745608232) (lf 44906123) (lf 44906123)) (node (lf 46488205) (lf 8951420279105566) (lf 46488205) (lf 46488205)) (node (lf 31327621769) (lf 9017388829779982) (lf 31327621769) (lf 31327621769)) (lf 17075377121460)) (node (node (lf 14317311564940) (lf 10464695169040) (lf 14317311564940) (lf 14317311564940)) (node (lf 7933291059) (lf 8738529486074926) (lf 7933291059) (lf 7933291059)) (node (lf 45639) (lf 16787446984724) (lf 45639) (lf 45639)) (lf 17626477227198)) (node (node (lf 49100435) (lf 6555858496933912) (lf 49100435) (lf 49100435)) (node (lf 16257413685) (lf 28508203086) (lf 16257413685) (lf 16257413685)) (node (lf 67221720) (lf 16377544470566) (lf 67221720) (lf 67221720)) (lf 204081))) (node (node (node (lf 51714693) (lf 201607) (lf 51714693) (lf 51714693)) (node (lf 14105727525) (lf 17069305270300) (lf 14105727525) (lf 14105727525)) (node (lf 8950050333482142) (lf 11426238319628) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 29150799) (lf 8601230118017086) (lf 29150799) (lf 29150799))) (node (node (lf 23123270276) (lf 17068648362030) (lf 23123270276) (lf 23123270276)) (node (lf 14914706983) (lf 24203257896) (lf 14914706983) (lf 14914706983)) (node (lf 11688645606020108) (lf 8315625528123406) (lf 11688645606020108) (lf 11688645606020108)) (lf 66973367)) (node (node (lf 28628560531) (lf 7047751441333264) (lf 28628560531) (lf 28628560531)) (node (lf 7664330261) (lf 7471618008837172) (lf 7664330261) (lf 7664330261)) (node (lf 126615) (lf 9023986704902164) (lf 126615) (lf 126615)) (lf 206083)) (node (node (lf 8141337) (lf 6767789364766744) (lf 8141337) (lf 8141337)) (node (lf 11056284949046298) (lf 6202225919532040) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 124651) (lf 6697286402335792) (lf 124651) (lf 124651)) (lf 219451))) (node (node (node (lf 9804452357) (lf 37766672) (lf 9804452357) (lf 9804452357)) (node (lf 15966585310344) (lf 8948396622106654) (lf 15966585310344) (lf 15966585310344)) (node (lf 104131) (lf 7330462833860620) (lf 104131) (lf 104131)) (node (lf 33873517) (lf 9023997979191400) (lf 33873517) (lf 33873517))) (node (node (lf 27824824975) (lf 17480967322678) (lf 27824824975) (lf 27824824975)) (node (lf 6697148857535630) (lf 7473265665678376) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 16383071587470) (lf 6696320571557908) (lf 16383071587470) (lf 16383071587470)) (lf 34559355625)) (node (node (lf 14429703) (lf 6415944567515152) (lf 14429703) (lf 14429703)) (node (lf 64318117) (lf 25012237366) (lf 64318117) (lf 64318117)) (node (lf 65385161) (lf 8385997225615396) (lf 65385161) (lf 65385161)) (lf 213273)) (node (node (lf 85667) (lf 26883428376) (lf 85667) (lf 85667)) (node (lf 48851116) (lf 11700579357704) (lf 48851116) (lf 48851116)) (node (lf 62245573) (lf 8317004481071152) (lf 62245573) (lf 62245573)) (lf 212301))) (node (node (node (lf 27022144137) (lf 26221245468) (lf 27022144137) (lf 27022144137)) (node (lf 6588487181) (lf 7471615056047134) (lf 6588487181) (lf 6588487181)) (node (lf 54366919) (lf 8387368393934860) (lf 54366919) (lf 54366919)) (lf 64875251)) (node (node (lf 4464137) (lf 52512328) (lf 4464137) (lf 4464137)) (node (lf 17064489) (lf 8950597524426796) (lf 17064489) (lf 17064489)) (node (lf 58963) (lf 6274932737073172) (lf 58963) (lf 58963)) (lf 65922747)) (node (node (lf 5047131659050690568) (lf 34129116176) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16930540709014) (lf 28502960186) (lf 16930540709014) (lf 16930540709014)) (node (lf 128715) (lf 8319476771639332) (lf 128715) (lf 128715)) (lf 204069)) (node (node (lf 8034429470852228) (lf 12392068042780) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8471207455) (lf 8390116636153864) (lf 8471207455) (lf 8471207455)) (node (lf 31773287) (lf 8386961177345074) (lf 31773287) (lf 31773287)) (lf 210263))))) (node (node (node (node (node (lf 9739) (lf 210267) (lf 9739) (lf 9739)) (node (lf 5299825684777029154) (lf 44060700) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062194719) (lf 6202226456402956) (lf 17062194719) (lf 17062194719)) (node (lf 33481411241) (lf 14319173532728) (lf 33481411241) (lf 33481411241))) (node (node (lf 7048439728771718) (lf 99868) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6588484109) (lf 8738527338591262) (lf 6588484109) (lf 6588484109)) (node (lf 5911824443228325896) (lf 8390117173024780) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 125557)) (node (node (lf 4902734445166467080) (lf 55658068) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 23802501777) (lf 8951422158153772) (lf 23802501777) (lf 23802501777)) (node (lf 108179) (lf 8315626333429780) (lf 108179) (lf 108179)) (lf 6886012574028586078)) (node (node (lf 29031214228) (lf 39860248) (lf 29031214228) (lf 29031214228)) (node (lf 7664855593) (lf 27699223616) (lf 7664855593) (lf 7664855593)) (node (lf 47701) (lf 12116922753062) (lf 47701) (lf 47701)) (lf 207143))) (node (node (node (lf 6836920372497540) (lf 219505) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 7661178405) (lf 47212572) (lf 7661178405) (lf 7661178405)) (node (lf 25684696735) (lf 9017388561344524) (lf 25684696735) (lf 25684696735)) (node (lf 61707947) (lf 16799526607928) (lf 61707947) (lf 61707947))) (node (node (lf 7610893) (lf 13424502794286) (lf 7610893) (lf 7610893)) (node (lf 8315629705185420) (lf 23129511976) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 8177645701662856) (lf 6696319766251534) (lf 8177645701662856) (lf 8177645701662856)) (lf 31780407)) (node (node (lf 39660179) (lf 6343651677450256) (lf 39660179) (lf 39660179)) (node (lf 24609384083) (lf 8950048037044270) (lf 24609384083) (lf 24609384083)) (node (lf 60999) (lf 9020275853130772) (lf 60999) (lf 60999)) (lf 33881721)) (node (node (lf 9998687764228108) (lf 6415395885439000) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 16257413657) (lf 33341632596) (lf 16257413657) (lf 16257413657)) (node (lf 52803) (lf 9023439365003302) (lf 52803) (lf 52803)) (lf 210231))) (node (node (node (lf 10231303) (lf 215423) (lf 10231303) (lf 10231303)) (node (lf 14107828777) (lf 17483234322460) (lf 14107828777) (lf 14107828777)) (node (lf 17068593) (lf 8314938064915468) (lf 17068593) (lf 17068593)) (node (lf 34288293583) (lf 8389849811308612) (lf 34288293583) (lf 34288293583))) (node (node (lf 10611334667) (lf 17478143769646) (lf 10611334667) (lf 10611334667)) (node (lf 32124526251) (lf 24471694376) (lf 32124526251) (lf 32124526251)) (node (lf 6020685853485732878) (lf 8386131711779854) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 17345866345)) (node (node (lf 28635900549) (lf 22586347536) (lf 28635900549) (lf 28635900549)) (node (lf 7664323093) (lf 25817022516) (lf 7664323093) (lf 7664323093)) (node (lf 23374361) (lf 8385310030842916) (lf 23374361) (lf 23374361)) (lf 198925)) (node (node (lf 17055249) (lf 7049401782529048) (lf 17055249) (lf 17055249)) (node (lf 65896123) (lf 10188750858248) (lf 65896123) (lf 65896123)) (node (lf 8530729332999330) (lf 13080339181616) (lf 8530729332999330) (lf 8530729332999330)) (lf 217409))) (node (node (node (lf 22722974343) (lf 13424497027096) (lf 22722974343) (lf 22722974343)) (node (lf 5372023466279846922) (lf 7048852832017438) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5840189336398889988) (lf 8315762698642444) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 33872489)) (node (node (lf 27824823943) (lf 51213370) (lf 27824823943) (lf 27824823943)) (node (lf 90673) (lf 8953895522463784) (lf 90673) (lf 90673)) (node (lf 21274129) (lf 6203876797598740) (lf 21274129) (lf 21274129)) (lf 17144231350488)) (node (node (lf 41758355) (lf 8949356815739920) (lf 41758355) (lf 41758355)) (node (lf 8470687283) (lf 26891292726) (lf 8470687283) (lf 8470687283)) (node (lf 42571) (lf 8597240898675748) (lf 42571) (lf 42571)) (lf 215325)) (node (node (lf 5263726381306497570) (lf 8740313239693336) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8740697631) (lf 8174887233413128) (lf 8740697631) (lf 8740697631)) (node (lf 29151847) (lf 8390122004863024) (lf 29151847) (lf 29151847)) (lf 213327)))) (node (node (node (node (lf 75397) (lf 207763) (lf 75397) (lf 75397)) (node (lf 24607806119) (lf 13766999693340) (lf 24607806119) (lf 24607806119)) (node (lf 25954186927) (lf 8172551308057612) (lf 25954186927) (lf 25954186927)) (node (lf 16042568028328) (lf 16793084132408) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 37558923) (lf 14594742986782) (lf 37558923) (lf 37558923)) (node (lf 10562739784406028) (lf 25811255326) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 31327621831) (lf 9023985631160332) (lf 31327621831) (lf 31327621831)) (lf 6705586425683814452)) (node (node (lf 28089589385) (lf 65095288) (lf 28089589385) (lf 28089589385)) (node (lf 25950509737) (lf 6556686083450926) (lf 25950509737) (lf 25950509737)) (node (lf 6128138514200037396) (lf 12251945788436) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 6885977045520137278)) (node (node (lf 79387) (lf 7047752515075096) (lf 79387) (lf 79387)) (node (lf 8739122713) (lf 34141699136) (lf 8739122713) (lf 8739122713)) (node (lf 48719) (lf 8597103728156710) (lf 48719) (lf 48719)) (lf 219437))) (node (node (node (lf 9710085) (lf 213369) (lf 9710085) (lf 9710085)) (node (lf 6587436553) (lf 17066889341980) (lf 6587436553) (lf 6587436553)) (node (lf 34275684015) (lf 6274107029604364) (lf 34275684015) (lf 34275684015)) (node (lf 55853) (lf 8176268870715454) (lf 55853) (lf 55853))) (node (node (lf 23257750155) (lf 13767291998254) (lf 23257750155) (lf 23257750155)) (node (lf 6589009423) (lf 8737704047041576) (lf 6589009423) (lf 6589009423)) (node (lf 54367883) (lf 11426506755086) (lf 54367883) (lf 54367883)) (lf 65400563)) (node (node (lf 76309) (lf 11839088900112) (lf 76309) (lf 76309)) (node (lf 6556824359486610) (lf 28499814446) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 111303) (lf 8388194101403668) (lf 111303) (lf 111303)) (lf 67501817)) (node (node (lf 5155429569463331854) (lf 8948670694709272) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5624718383880622104) (lf 22033494052) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 124645) (lf 8315629286219818) (lf 124645) (lf 124645)) (lf 220471))) (node (node (node (lf 43848327) (lf 13420736819216) (lf 43848327) (lf 43848327)) (node (lf 31317118629) (lf 6133646834028574) (lf 31317118629) (lf 31317118629)) (node (lf 34544647857) (lf 11701116228620) (lf 34544647857) (lf 34544647857)) (node (lf 17486886587598) (lf 9023580830489668) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 21378702987) (lf 17068649934900) (lf 21378702987) (lf 21378702987)) (node (lf 23533014671) (lf 25008567336) (lf 23533014671) (lf 23533014671)) (node (lf 28105870991) (lf 9023573582732302) (lf 28105870991) (lf 28105870991)) (lf 17345851961)) (node (node (lf 14592727393412) (lf 6415394811697168) (lf 14592727393412) (lf 14592727393412)) (node (lf 10840642020722708) (lf 27696077876) (lf 10840642020722708) (lf 10840642020722708)) (node (lf 111317) (lf 8315216164049956) (lf 111317) (lf 111317)) (lf 206093)) (node (node (lf 17052177) (lf 24467500056) (lf 17052177) (lf 17052177)) (node (lf 8809174868251802) (lf 8174062599686152) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 30722629) (lf 16241447170096) (lf 30722629) (lf 30722629)) (lf 204101))) (node (node (node (lf 27015844485) (lf 13426107645976) (lf 27015844485) (lf 27015844485)) (node (lf 6556273527833738) (lf 6415946446563358) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 14595424355460) (lf 16236615331852) (lf 14595424355460) (lf 14595424355460)) (lf 28615217)) (node (node (lf 7259957204161670) (lf 50364451) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 12869161) (lf 24204306476) (lf 12869161) (lf 12869161)) (node (lf 21271057) (lf 8314939138657300) (lf 21271057) (lf 21271057)) (lf 33355371)) (node (node (lf 48049799) (lf 25807585296) (lf 48049799) (lf 48049799)) (node (lf 5586648824694721558) (lf 8951423500331062) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 63003) (lf 16239836557348) (lf 63003) (lf 63003)) (lf 213279)) (node (node (lf 24338846373) (lf 8953893374980120) (lf 24338846373) (lf 24338846373)) (node (lf 17062723127) (lf 9019312169836552) (lf 17062723127) (lf 17062723127)) (node (lf 61198023) (lf 9023578146135088) (lf 61198023) (lf 61198023)) (lf 221519)))) (node (node (node (node (lf 75399) (lf 207203) (lf 75399) (lf 75399)) (node (lf 24607805063) (lf 45111324) (lf 24607805063) (lf 24607805063)) (node (lf 25954184863) (lf 5780426305054732) (lf 25954184863) (lf 25954184863)) (node (lf 62773995) (lf 16244131530808) (lf 62773995) (lf 62773995))) (node (node (lf 40705675) (lf 51199006) (lf 40705675) (lf 40705675)) (node (lf 45438605) (lf 27690310686) (lf 45438605) (lf 45438605)) (node (lf 28104297097) (lf 6273007786403854) (lf 28104297097) (lf 28104297097)) (lf 32943483573)) (node (node (lf 28097979017) (lf 17488084270200) (lf 28097979017) (lf 28097979017)) (node (lf 13217941772432) (lf 7471617203530798) (lf 13217941772432) (lf 13217941772432)) (node (lf 8600134121530516) (lf 13076581085204) (lf 8600134121530516) (lf 8600134121530516)) (lf 34560925375)) (node (node (lf 41760403) (lf 6133646028722200) (lf 41760403) (lf 41760403)) (node (lf 16255315481) (lf 33338486856) (lf 16255315481) (lf 16255315481)) (node (lf 67482321) (lf 13491315437606) (lf 67482321) (lf 67482321)) (lf 198961))) (node (node (node (lf 51712645) (lf 219513) (lf 51712645) (lf 51712645)) (node (lf 14103629321) (lf 48788508) (lf 14103629321) (lf 14103629321)) (node (lf 8950050334534830) (lf 8385169370662924) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 62245036) (lf 8388199738548286) (lf 62245036) (lf 62245036))) (node (node (lf 11839114384516) (lf 14591925725230) (lf 11839114384516) (lf 11839114384516)) (node (lf 14911036943) (lf 6767791512250408) (lf 14911036943) (lf 14911036943)) (node (lf 11688645606020164) (lf 6274931931766798) (lf 11688645606020164) (lf 11688645606020164)) (lf 66973427)) (node (node (lf 11422415381) (lf 37763088) (lf 11422415381) (lf 11422415381)) (node (lf 8527424342803602) (lf 34136980526) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108183) (lf 9023436949084180) (lf 108183) (lf 108183)) (lf 34560667840)) (node (node (lf 25543128206) (lf 23393754136) (lf 25543128206) (lf 25543128206)) (node (lf 16524273195) (lf 9638995040264) (lf 16524273195) (lf 16524273195)) (node (lf 124647) (lf 8316591358901290) (lf 124647) (lf 124647)) (lf 210235))) (node (node (node (lf 43855495) (lf 13426105548816) (lf 43855495) (lf 43855495)) (node (lf 12117354301576) (lf 6766965536346142) (lf 12117354301576) (lf 12117354301576)) (node (lf 36419) (lf 12113433092108) (lf 36419) (lf 36419)) (node (lf 17486885526702) (lf 9023445002147920) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 23526186631) (lf 14594749278262) (lf 23526186631) (lf 23526186631)) (node (lf 32123999887) (lf 25813876776) (lf 32123999887) (lf 32123999887)) (node (lf 16383207118022) (lf 6203739358644244) (lf 16383207118022) (lf 16383207118022)) (lf 6777925770114281528)) (node (node (lf 14430743) (lf 8948669620967440) (lf 14430743) (lf 14430743)) (node (lf 64318131) (lf 34138553396) (lf 64318131) (lf 64318131)) (node (lf 111305) (lf 6697147352768548) (lf 111305) (lf 111305)) (lf 211217)) (node (node (lf 22051) (lf 7472301445513240) (lf 22051) (lf 22051)) (node (lf 50686637) (lf 6907562634005512) (lf 50686637) (lf 50686637)) (node (lf 61196997) (lf 8316592164207664) (lf 61196997) (lf 61196997)) (lf 214345))) (node (node (node (lf 22722978441) (lf 17480959458328) (lf 22722978441) (lf 22722978441)) (node (lf 8245948290253962) (lf 24200636446) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 101959) (lf 7331837223405580) (lf 101959) (lf 101959)) (lf 12956659812966448)) (node (node (lf 74257) (lf 17480969944128) (lf 74257) (lf 74257)) (node (lf 12868137) (lf 25814925356) (lf 12868137) (lf 12868137)) (node (lf 54891153) (lf 11702189970452) (lf 54891153) (lf 54891153)) (lf 66975475)) (node (node (lf 6564361) (lf 28491950096) (lf 6564361) (lf 6564361)) (node (lf 25683644055) (lf 26892341306) (lf 25683644055) (lf 25683644055)) (node (lf 128733) (lf 8316590553594916) (lf 128733) (lf 128733)) (lf 198949)) (node (node (lf 8034429471640226) (lf 17063668104220) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8471211567) (lf 16236078460936) (lf 8471211567) (lf 8471211567)) (node (lf 64868007) (lf 16791473516594) (lf 64868007) (lf 64868007)) (lf 217429)))) (node (node (node (node (lf 83595) (lf 211313) (lf 83595) (lf 83595)) (node (lf 8104935117636742) (lf 45636636) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34276212383) (lf 6695219986180108) (lf 34276212383) (lf 34276212383)) (node (lf 65920747) (lf 16383181627448) (lf 65920747) (lf 65920747))) (node (node (lf 53302923) (lf 44123688) (lf 53302923) (lf 53302923)) (node (lf 62218925) (lf 33327476766) (lf 62218925) (lf 62218925)) (node (lf 8177645701663940) (lf 5851894829828110) (lf 8177645701663940) (lf 8177645701663940)) (lf 16868812368052)) (node (node (lf 14317311564936) (lf 5569595485728784) (lf 14317311564936) (lf 14317311564936)) (node (lf 7932765715) (lf 25010140206) (lf 7932765715) (lf 7932765715)) (node (lf 61017) (lf 17612083851284) (lf 61017) (lf 61017)) (lf 17626477223102)) (node (node (lf 49100427) (lf 6766964731039768) (lf 49100427) (lf 49100427)) (node (lf 16255314473) (lf 8951426721556558) (lf 16255314473) (lf 16255314473)) (node (lf 67221712) (lf 16789862903846) (lf 67221712) (lf 67221712)) (lf 197939))) (node (node (node (lf 43330181) (lf 213919) (lf 43330181) (lf 43330181)) (node (lf 7661177353) (lf 52465692) (lf 7661177353) (lf 7661177353)) (node (lf 8949980942916766) (lf 6696456936770572) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 33349199) (lf 9023992342046782) (lf 33349199) (lf 33349199))) (node (node (lf 73231) (lf 45636643) (lf 73231) (lf 73231)) (node (lf 14910508559) (lf 6556822717099048) (lf 14910508559) (lf 14910508559)) (node (lf 11688645606017036) (lf 8597100506931214) (lf 11688645606017036) (lf 11688645606017036)) (lf 64868023)) (node (node (lf 28635900563) (lf 21244165136) (lf 28635900563) (lf 28635900563)) (node (lf 15718443571) (lf 8738255413472308) (lf 15718443571) (lf 15718443571)) (node (lf 16934037458070) (lf 6203878945082404) (lf 16934037458070) (lf 16934037458070)) (lf 209815)) (node (node (lf 8141329) (lf 8738114216421400) (lf 8141329) (lf 8141329)) (node (lf 11056284949042202) (lf 9016975707610120) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 120515) (lf 6908392636441648) (lf 120515) (lf 120515)) (lf 205119))) (node (node (node (lf 9804456457) (lf 42803216) (lf 9804456457) (lf 9804456457)) (node (lf 15966585309320) (lf 8737565265909790) (lf 15966585309320) (lf 15966585309320)) (node (lf 100933) (lf 8174887770284044) (lf 100933) (lf 100933)) (node (lf 29153841) (lf 9023586199198828) (lf 29153841) (lf 29153841))) (node (node (lf 27829019279) (lf 13426116558906) (lf 27829019279) (lf 27829019279)) (node (lf 8386960926004390) (lf 27692932136) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 107089) (lf 8314801699702804) (lf 107089) (lf 107089)) (lf 33484559065)) (node (node (lf 40185491) (lf 8738113142679568) (lf 40185491) (lf 40185491)) (node (lf 64318101) (lf 8949636793922614) (lf 64318101) (lf 64318101)) (node (lf 56988313) (lf 8597103459721252) (lf 56988313) (lf 56988313)) (lf 218393)) (node (node (lf 87715) (lf 8950594840072216) (lf 87715) (lf 87715)) (node (lf 50423980) (lf 6274931126460424) (lf 50423980) (lf 50423980)) (node (lf 64342725) (lf 8387373225773104) (lf 64342725) (lf 64342725)) (lf 215373))) (node (node (node (lf 5921439234722948) (lf 26222821404) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14642600491) (lf 8738252460682270) (lf 14642600491) (lf 14642600491)) (node (lf 52792967) (lf 9020687096252428) (lf 52792967) (lf 52792967)) (lf 65923827)) (node (node (lf 12853775) (lf 52528712) (lf 12853775) (lf 12853775)) (node (lf 12866065) (lf 8739903607184428) (lf 12866065) (lf 12866065)) (node (lf 42515) (lf 12114506833940) (lf 42515) (lf 42515)) (lf 65918651)) (node (node (lf 20574972553) (lf 11565283686424) (lf 20574972553) (lf 20574972553)) (node (lf 16929599868054) (lf 8951424037201978) (lf 16929599868054) (lf 16929599868054)) (node (lf 104091) (lf 8390120394250276) (lf 104091) (lf 104091)) (lf 207141)) (node (node (lf 85543) (lf 12529507520540) (lf 85543) (lf 85543)) (node (lf 17062196783) (lf 9023985094289416) (lf 17062196783) (lf 17062196783)) (node (lf 31773257) (lf 9020279879662642) (lf 31773257) (lf 31773257)) (lf 213335))))) (node (node (node (node (node (lf 4650039322884967428) (lf 212315) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5299825134215644166) (lf 17477328719900) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062190623) (lf 6272595201104908) (lf 17062190623) (lf 17062190623)) (node (lf 33481396905) (lf 15968447265848) (lf 33481396905) (lf 33481396905))) (node (node (lf 7048439728771716) (lf 34142485532) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14642600485) (lf 25005945886) (lf 14642600485) (lf 14642600485)) (node (lf 5912387943877872648) (lf 8601223407130636) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 16271074901)) (node (node (lf 19499129481) (lf 55674452) (lf 19499129481) (lf 19499129481)) (node (lf 25950510761) (lf 33331146796) (lf 25950510761) (lf 25950510761)) (node (lf 109141) (lf 8385995078131732) (lf 109141) (lf 109141)) (lf 6886012574028577854)) (node (node (lf 14863981684872) (lf 6062590089247768) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664855577) (lf 8951012525644864) (lf 7664855577) (lf 7664855577)) (node (lf 24422941) (lf 6908253855309862) (lf 24422941) (lf 24422941)) (lf 208167))) (node (node (node (lf 68101) (lf 205173) (lf 68101) (lf 68101)) (node (lf 5513169417) (lf 17478939338780) (lf 5513169417) (lf 5513169417)) (node (lf 34275686063) (lf 5851894561392652) (lf 34275686063) (lf 34275686063)) (node (lf 121453) (lf 17624163474488) (lf 121453) (lf 121453))) (node (node (lf 11805197) (lf 12530341407790) (lf 11805197) (lf 11805197)) (node (lf 89647) (lf 6415535471877160) (lf 89647) (lf 89647)) (node (lf 104011) (lf 8174063404992526) (lf 104011) (lf 104011)) (lf 33353331)) (node (node (lf 40708755) (lf 6414020422152208) (lf 40708755) (lf 40708755)) (node (lf 25146254995) (lf 26889195566) (lf 25146254995) (lf 25146254995)) (node (lf 36375) (lf 8387369467676692) (lf 36375) (lf 36375)) (lf 17347441217)) (node (node (lf 81439) (lf 7259820821862424) (lf 81439) (lf 81439)) (node (lf 16255308313) (lf 34146942036) (lf 16255308313) (lf 16255308313)) (node (lf 6381115388755739682) (lf 9023576803957798) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 213303))) (node (node (node (lf 18632199) (lf 217471) (lf 18632199) (lf 18632199)) (node (lf 14105727497) (lf 65073180) (lf 14105727497) (lf 14105727497)) (node (lf 11267803901882416) (lf 8385306809617420) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 34288291535) (lf 9023168513626180) (lf 34288291535) (lf 34288291535))) (node (node (lf 10611334663) (lf 17480965225518) (lf 10611334663) (lf 10611334663)) (node (lf 32124526247) (lf 8949360036965416) (lf 32124526247) (lf 32124526247)) (node (lf 6020685853485730830) (lf 16374323245070) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 17345866297)) (node (node (lf 12389946041476) (lf 8948394743058448) (lf 12389946041476) (lf 12389946041476)) (node (lf 15718443557) (lf 8739492364062772) (lf 15718443557) (lf 15718443557)) (node (lf 31765065) (lf 9018628733160484) (lf 31765065) (lf 31765065)) (lf 199949)) (node (node (lf 7614993) (lf 7260508016634904) (lf 7614993) (lf 7614993)) (node (lf 49112747) (lf 8313700577454088) (lf 49112747) (lf 49112747)) (node (lf 27576869) (lf 13492657614896) (lf 27576869) (lf 27576869)) (lf 219457))) (node (node (node (lf 27017941639) (lf 12528862129176) (lf 27017941639) (lf 27017941639)) (node (lf 25144679083) (lf 7471065300229150) (lf 25144679083) (lf 25144679083)) (node (lf 28641168005) (lf 8386131443344396) (lf 28641168005) (lf 28641168005)) (lf 28627537)) (node (node (lf 27829026447) (lf 17480968371258) (lf 27829026447) (lf 27829026447)) (node (lf 6589012497) (lf 34135407656) (lf 6589012497) (lf 6589012497)) (node (lf 41545) (lf 11427312061460) (lf 41545) (lf 41545)) (lf 17625670865112)) (node (node (lf 48049811) (lf 25002275856) (lf 48049811) (lf 48049811)) (node (lf 7664854567) (lf 8950598866604086) (lf 7664854567) (lf 7664854567)) (node (lf 63059) (lf 9019453366887460) (lf 63059) (lf 63059)) (lf 217373)) (node (node (lf 5263725831013024772) (lf 28494047256) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062723131) (lf 8315624722817032) (lf 17062723131) (lf 17062723131)) (node (lf 29150759) (lf 8601228238968880) (lf 29150759) (lf 29150759)) (lf 215375)))) (node (node (node (node (lf 83589) (lf 220075) (lf 83589) (lf 83589)) (node (lf 23532490375) (lf 14179318126620) (lf 23532490375) (lf 23532490375)) (node (lf 25954186911) (lf 8313288797461516) (lf 25954186911) (lf 25954186911)) (node (lf 17073763356840) (lf 17617720998968) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 40704651) (lf 41436702) (lf 40704651) (lf 40704651)) (node (lf 46488235) (lf 7472852006637598) (lf 46488235) (lf 46488235)) (node (lf 28104298121) (lf 5780426573490190) (lf 28104298121) (lf 28104298121)) (lf 33484564181)) (node (node (lf 28097979023) (lf 65073219) (lf 28097979023) (lf 28097979023)) (node (lf 23801975441) (lf 8738117169211438) (lf 23801975441) (lf 23801975441)) (node (lf 6128983214411523092) (lf 8315763772384276) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34560931567)) (node (node (lf 8141339) (lf 7258858749180952) (lf 8141339) (lf 8141339)) (node (lf 16257413687) (lf 27701320776) (lf 16257413687) (lf 16257413687)) (node (lf 65119) (lf 9019316196368422) (lf 65119) (lf 65119)) (lf 210223))) (node (node (node (lf 37032581) (lf 214393) (lf 37032581) (lf 37032581)) (node (lf 14105727527) (lf 47737884) (lf 14105727527) (lf 14105727527)) (node (lf 34275683999) (lf 11288799365132) (lf 34275683999) (lf 34275683999)) (node (lf 62248164) (lf 8317006360119358) (lf 62248164) (lf 62248164))) (node (node (lf 23257750149) (lf 13770113454126) (lf 23257750149) (lf 23257750149)) (node (lf 14911036967) (lf 23397948456) (lf 14911036967) (lf 14911036967)) (node (lf 16108059722890) (lf 8314938333350926) (lf 16108059722890) (lf 16108059722890)) (lf 66974455)) (node (node (lf 7121154581) (lf 12388846811152) (lf 7121154581) (lf 7121154581)) (node (lf 8527424343074466) (lf 8951422426589230) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 126681) (lf 8319474624155668) (lf 126681) (lf 126681)) (lf 34560930497)) (node (node (lf 25677344399) (lf 6415533324393496) (lf 25677344399) (lf 25677344399)) (node (lf 95803) (lf 15968447276606) (lf 95803) (lf 95803)) (node (lf 117443) (lf 8597104265027626) (lf 117443) (lf 117443)) (lf 198969))) (node (node (node (lf 52236935) (lf 26210220048) (lf 52236935) (lf 52236935)) (node (lf 31317118601) (lf 6344753068134430) (lf 31317118601) (lf 31317118601)) (node (lf 67470001) (lf 7330050516997132) (lf 67470001) (lf 67470001)) (node (lf 17486886587566) (lf 8319482677219408) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 23526186635) (lf 47269428) (lf 23526186635) (lf 23526186635)) (node (lf 32123999911) (lf 8949634914874408) (lf 32123999911) (lf 32123999911)) (node (lf 32132931215) (lf 9023985899595790) (lf 32132931215) (lf 32132931215)) (lf 6777925770117435480)) (node (node (lf 14592728181380) (lf 7259819748120592) (lf 14592728181380) (lf 14592728181380)) (node (lf 10844765592773652) (lf 28501387316) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 56994505) (lf 8596691142857764) (lf 56994505) (lf 56994505)) (lf 197903)) (node (node (lf 10137501241978896) (lf 8949357889481752) (lf 10137501241978896) (lf 10137501241978896)) (node (lf 50689717) (lf 6203875186985992) (lf 50689717) (lf 50689717)) (node (lf 30722597) (lf 16378886647856) (lf 30722597) (lf 30722597)) (lf 206151))) (node (node (node (lf 22722974341) (lf 14594741413912) (lf 22722974341) (lf 22722974341)) (node (lf 8245948290520738) (lf 6767790170073118) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 15694935983236) (lf 16374054809612) (lf 15694935983236) (lf 15694935983236)) (lf 27566641)) (node (node (lf 7259959083474570) (lf 50415168) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 17064495) (lf 24472742956) (lf 17064495) (lf 17064495)) (node (lf 54894281) (lf 8385307883359252) (lf 54894281) (lf 54894281)) (lf 33355323)) (node (node (lf 6414433838244998) (lf 7261743893483536) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5588619561984091174) (lf 33333768246) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 6237280849675981850) (lf 16377276035108) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 217375)) (node (node (lf 24337795717) (lf 34131213336) (lf 24337795717) (lf 24337795717)) (node (lf 8740691487) (lf 13074970472456) (lf 8740691487) (lf 8740691487)) (node (lf 61197991) (lf 9023990462998576) (lf 61197991) (lf 61197991)) (lf 211285)))) (node (node (node (node (lf 83591) (lf 209251) (lf 83591) (lf 83591)) (node (lf 6415535501558918) (lf 17477865592860) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 34276212407) (lf 5850795049756684) (lf 34276212407) (lf 34276212407)) (node (lf 65919723) (lf 17618526308408) (lf 65919723) (lf 65919723))) (node (node (lf 44899979) (lf 11979780283432) (lf 44899979) (lf 44899979)) (node (lf 62216875) (lf 8740314044999710) (lf 62216875) (lf 62216875)) (node (lf 31325522569) (lf 10189556164622) (lf 31325522569) (lf 31325522569)) (lf 17075377129684)) (node (node (lf 12114126772360) (lf 66668158) (lf 12114126772360) (lf 12114126772360)) (node (lf 13217941770384) (lf 8738254608165934) (lf 13217941770384) (lf 13217941770384)) (node (lf 8599858840176788) (lf 14313536385044) (lf 8599858840176788) (lf 8599858840176788)) (lf 34291441343)) (node (node (lf 41760395) (lf 6344752262828056) (lf 41760395) (lf 41760395)) (node (lf 8739121705) (lf 8953899817431112) (lf 8739121705) (lf 8739121705)) (node (lf 34417520848) (lf 15965226037286) (lf 34417520848) (lf 34417520848)) (lf 201009))) (node (node (node (lf 39131781) (lf 221561) (lf 39131781) (lf 39131781)) (node (lf 7663276581) (lf 14594320924700) (lf 7663276581) (lf 7663276581)) (node (lf 8950050334534814) (lf 6203875723856908) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 122479) (lf 8319480261300286) (lf 122479) (lf 122479))) (node (node (lf 23123270282) (lf 14594747181102) (lf 23123270282) (lf 23123270282)) (node (lf 6319525391) (lf 7471478959269928) (lf 6319525391) (lf 6319525391)) (node (lf 11687544482203660) (lf 12113701527566) (lf 11687544482203660) (lf 11687544482203660)) (lf 64874167)) (node (node (lf 4973805503337735172) (lf 5921851526102032) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 92725) (lf 6556824327711796) (lf 92725) (lf 92725)) (node (lf 126663) (lf 8601361919826964) (lf 126663) (lf 126663)) (lf 201987)) (node (node (lf 25543126158) (lf 8948808133663768) (lf 25543126158) (lf 25543126158)) (node (lf 11052161375425562) (lf 6694669693491208) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 118467) (lf 8601227433662506) (lf 118467) (lf 118467)) (lf 212283))) (node (node (node (lf 52252295) (lf 17064345530384) (lf 52252295) (lf 52252295)) (node (lf 15966585310372) (lf 7470652983365662) (lf 15966585310372) (lf 15966585310372)) (node (lf 101059) (lf 6697144131543052) (lf 101059) (lf 101059)) (node (lf 8953285932850350) (lf 9023448223373416) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 27821153927) (lf 47793718) (lf 27821153927) (lf 27821153927)) (node (lf 32128196263) (lf 7472853348814888) (lf 32128196263) (lf 32128196263)) (node (lf 14321487285390) (lf 6274108103346196) (lf 14321487285390) (lf 14321487285390)) (lf 6777925769845846072)) (node (node (lf 14429715) (lf 8737700825816080) (lf 14429715) (lf 14429715)) (node (lf 32930883221) (lf 7471893155181622) (lf 32930883221) (lf 32930883221)) (node (lf 127705) (lf 8174890991509540) (lf 127705) (lf 127705)) (lf 216337)) (node (node (lf 26147) (lf 8738938850148376) (lf 26147) (lf 26147)) (node (lf 50427060) (lf 8174200038640648) (lf 50427060) (lf 50427060)) (node (lf 61196965) (lf 8386960908909616) (lf 61196965) (lf 61196965)) (lf 216393))) (node (node (node (lf 27017945737) (lf 26218093596) (lf 27017945737) (lf 27017945737)) (node (lf 88621) (lf 6556821374921758) (lf 88621) (lf 88621)) (node (lf 20746823) (lf 8176262159829004) (lf 20746823) (lf 20746823)) (lf 12956659544530992)) (node (node (lf 4464141) (lf 14595423774792) (lf 4464141) (lf 4464141)) (node (lf 17064493) (lf 8739491290320940) (lf 17064493) (lf 17064493)) (node (lf 28105609360) (lf 8315214016566292) (lf 28105609360) (lf 28105609360)) (lf 66975467)) (node (node (lf 14955029) (lf 33323806736) (lf 14955029) (lf 14955029)) (node (lf 13081309170838) (lf 7473268081597498) (lf 13081309170838) (lf 13081309170838)) (node (lf 113307) (lf 8386959298296868) (lf 113307) (lf 113307)) (lf 199973)) (node (node (lf 8033879178167428) (lf 41434140) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8471211551) (lf 16785836371976) (lf 8471211551) (lf 8471211551)) (node (lf 60657319) (lf 17616110383154) (lf 60657319) (lf 60657319)) (lf 218453)))) (node (node (node (node (lf 99979) (lf 215409) (lf 99979) (lf 99979)) (node (lf 8104935922943110) (lf 12531118139420) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25684700847) (lf 6906326220285964) (lf 25684700847) (lf 25684700847)) (node (lf 62772939) (lf 16795500060728) (lf 62772939) (lf 62772939))) (node (node (lf 7118946179815563) (lf 45172268) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 45435533) (lf 8953894180286494) (lf 45435533) (lf 45435533)) (node (lf 7614145052117128) (lf 6203738553337870) (lf 7614145052117128) (lf 7614145052117128)) (lf 17075373451444)) (node (node (lf 14317311563912) (lf 5921439209238544) (lf 14317311563912) (lf 14317311563912)) (node (lf 5516420680164066322) (lf 7261198164197422) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 45591) (lf 8316588406111252) (lf 45591) (lf 45591)) (lf 17626476174526)) (node (node (lf 12803069781130) (lf 8737289582694424) (lf 12803069781130) (lf 12803069781130)) (node (lf 16255314457) (lf 33340059726) (lf 16255314457) (lf 16255314457)) (node (lf 67219664) (lf 8316590822030374) (lf 67219664) (lf 67219664)) (lf 208179))) (node (node (node (lf 51718789) (lf 210303) (lf 51718789) (lf 51718789)) (node (lf 14107824677) (lf 17070110579740) (lf 14107824677) (lf 14107824677)) (node (lf 98881) (lf 6907563170876428) (lf 98881) (lf 98881)) (node (lf 33349167) (lf 8177094309748804) (lf 33349167) (lf 33349167))) (node (node (lf 6316368399) (lf 45696558) (lf 6316368399) (lf 6316368399)) (node (lf 5444222897855681574) (lf 6767928951204904) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 106063) (lf 9019312975142926) (lf 106063) (lf 106063)) (lf 8953906156129462)) (node (node (lf 24333593221) (lf 6133644954980368) (lf 24333593221) (lf 24333593221)) (node (lf 7126927893) (lf 24474840116) (lf 7126927893) (lf 7126927893)) (node (lf 111193) (lf 11429459545124) (lf 111193) (lf 111193)) (lf 218023)) (node (node (lf 17055261) (lf 24199063576) (lf 17055261) (lf 17055261)) (node (lf 50165427) (lf 5850794512885768) (lf 50165427) (lf 50165427)) (node (lf 120483) (lf 8315767530480688) (lf 120483) (lf 120483)) (lf 211265))) (node (node (node (lf 9808654857) (lf 37783056) (lf 9808654857) (lf 9808654857)) (node (lf 87595) (lf 23126890526) (lf 87595) (lf 87595)) (node (lf 22319685) (lf 8315625259687948) (lf 22319685) (lf 22319685)) (lf 29151793)) (node (node (lf 23529856651) (lf 13770116599866) (lf 23529856651) (lf 23529856651)) (node (lf 8385998717799566) (lf 28498241576) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 21274185) (lf 8385170444404756) (lf 21274185) (lf 21274185)) (lf 9024343486091480)) (node (node (lf 41759383) (lf 24196966416) (lf 41759383) (lf 41759383)) (node (lf 32930876053) (lf 8738942876680246) (lf 32930876053) (lf 32930876053)) (node (lf 65385113) (lf 9019315927932964) (lf 65385113) (lf 65385113)) (lf 220441)) (node (node (lf 91811) (lf 7473263518194712) (lf 91811) (lf 91811)) (node (lf 97855) (lf 12112896221192) (lf 97855) (lf 97855)) (node (lf 64342693) (lf 8388197859500080) (lf 64342693) (lf 64342693)) (lf 216397))) (node (node (node (lf 7047339141565572) (lf 28496930844) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6051088909) (lf 24469072926) (lf 6051088909) (lf 6051088909)) (node (lf 8106588688450694) (lf 8317824282959884) (lf 8106588688450694) (lf 8106588688450694)) (lf 64349875)) (node (node (lf 4463113) (lf 17481641819208) (lf 4463113) (lf 4463113)) (node (lf 17064465) (lf 27693980716) (lf 17064465) (lf 17064465)) (node (lf 109267) (lf 6697145205284884) (lf 109267) (lf 109267)) (lf 17488499299514)) (node (node (lf 29165431433) (lf 11840162641944) (lf 29165431433) (lf 29165431433)) (node (lf 16930540702870) (lf 33334816826) (lf 16930540702870) (lf 16930540702870)) (node (lf 128667) (lf 8601226628356132) (lf 128667) (lf 128667)) (lf 197927)) (node (node (lf 7394316839) (lf 12804386476060) (lf 7394316839) (lf 7394316839)) (node (lf 17062196767) (lf 5217064030575628) (lf 17062196767) (lf 17062196767)) (node (lf 31773225) (lf 9020692196526130) (lf 31773225) (lf 31773225)) (lf 214359))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7bfcaae2cd5efb06c83322128369760c85e7944d7335c9d817bdca760c25ef323d8a797bbc30a0c482767915eeb22e893d248c92229e5ee717e8ce97b8c0ee7b7c2be7445edb2fc8dcd3f0d01e3f05e372a09e353e9cfa63ed5ed70b1830d7b4cfe2241419b06681a60125ecf29c8945797c2867975ecb3a0888d783c3b27835ec775e888d3eac5f62234f974188fa93b5cf963b5507f36a90564208b1e41f8e0d764cdde2c787f23558e0d3dbdd923db5ec302c9ce57afcd663735ebb37787f27895eb708e836203080d20ca8c3d7acc7267abcd4a36a5eab2178f5d7a9cfc63e84a1b27c8a197a8c8be723503f23b890d33bccee417906240f5e9f3738bda29e5e9b3578dc57a5c8be2414e77003901a39d5d772119d757a4caba03b823e08e811a05c807601b893e29c83057a3c1ba73d5e8b36a8c7a79cde724194fef4078fed7a1cab22cd5e8302981d93f1d0823f15def0af9ded79ecb1e3519e7979fc8067995e7b31f8cea3859db240e4a3f28f8a3a1b95e7727c8a8609a8d162c38a1d79cccea410d0464105e6f2989e6b29d8dc575dc64675d5ceb2149d713f5c2be0d883120c2819a3f544936c4849273a4fd709c9e453c9cf963c94f532c78f563d4901e4188fd6422898a2b48e19799c3fe1b94f234118f2128ac9fe28a5e637928da53d8ca7229b86f51bcc8163988f611bbc6ee29d86f1797c2c6796caa60c25e572118f61077c99e0775e532bb9dbd793c0ee7445e4b7439059791c0d20308049790caba0c25e3f1dd8f4f3d39e3b41e8f6d78dc9f222f8a153d2d0823d25e3376c90553fdd0823fd8a553e4cf963e45ccb4238fd34118fd1190cd4a1c49cc9091c6de1b982461905e2f38d9e2b29d8365789c6367385e232149cd128ac28628a5e1f2a38bfa36a5e1b2818b01785dcc20125e133598dc5783cbae0fa5e0b20a9e06024836d781c82a7708bee780c32a0125dff29d9dfb2079cd174ec9fe74e5df70cb836177cc36277bc21a0c45deb4188f5175edd7a41f5de720e9de338d8afe0d95ddf37b8dea2e25ddb01b828e775c03605c5dd337c88523904a2327f8a29043c9fe288410b04280120435dcf2e88c19772cabe0c25dc71c386e1770c82a76fc2d60d95dbb2af9d7d76dc32e06683613d6cf963d65db3420907d76bcd660b59dab19186f5768cb1e35587da3834aa32a88b167685da723d8945768ce662cd5d9f2448fe33f88fa741e8fa5766cabe7614fe74188fe5765c8420b59cd1764d07a4214eb73f8907a3ad5d8f37c8d5e397882238d5d8b2ab8e362ba8b35761c2be0c25d832f48e3175fc2c60c24ee34078ee13b1d07a3b15d7b4208f7d75dc2c635d86f575cc2be7345d6f3578d262a88dc52fbc32e0d94beb2fb8bea29e502f3108c9d3d8cdf23d7cd7638d4dd30ed8bee3744eff180902e3bb4c671b48bce75b4b8f2f78b8d05dcbb2319416f05b801605d4b8f028843d1dfca760c340030e88f5e3d9907240d8efe3bd840a1018b4200083d115bc3be15b47572ee8d311abc77e21c456f09486ae74d43cb0e88b8e36583ca1d584cb3bb90763d84117045856e1325d6f0e8844a15d840975ac0120a348cb3c18ee9229c8a628488c907cc11207c8155759ca9e29e5d632e98c19374c0ae10e4dc33708a5e3744f130ce83360124e8f41d8e8d0eacf1239c83a9757c07205c4f3b3118b013afd0723ce4e873a18ebd756c2020555d5702b8a79754cbd2306504f2f48c153e6cf9a40d904d239c8ae2395d4f028843540bd0763cb4f0741c8efd39cce723c14e7b2d38e7a40b4ee740d8ee5269c8b202989a62f888fd30ccc5e30b8c322c04f2b3bf90723ca5d4b0ec8bbe1ad83e9751cf3a41c8f5d750c8ae0208bc22375d3f22b80822f088e53a6d01a3a65d3b2c58a2974dccfe1995d330ec80822f083ed3bcd0523bc5d2f2e5805a0f55d2b312813a1395d272c58a9a2cc4c6b1518c633188b5631a43ab0ea808a15b840d078cbaa30441df077802607852df27389d627092dd727c7461c7874a4cc55ef1c9874e4e155472738bfa7274faf5518c0257b4ebb12d84aa2eb8c113a0d05e4188f8539fd06641a8e7e3a08fae3ae890e29382f5748d066747d0463eb4c232aa89ea2cc4c1f3088b523075d1b27f8a9a29e5c431678cdf3108ca1333ccce3378cda7104ccf6e58cce6e64dfb37e8df62e25d17736837230fc32e012494b62a855a61d49432528a5a2504c3b30f8c3a2c05d132ae8311743d07a3f85d0b0cb813d741cfe64188ec9740c95225b44b30ec83b612c5cff3a08fd573ec8f626c5cf723d89de26b5cf337c8e3973bcb1654c5ceb5e797be11997c932acc4213a4ca732a8b663295ce72af8311738c3221dd43173128b010c0c3162988301737c79204d84e5736c2ca0ca8371735cba63045cd30cc8365733c7061f09ccb18d86e1731c6361a756872a5872a369567b731967a5af870e5a15cc74eb93961c1937959ec7321c69679730c11e0498b0172fc25219843cf0e883cd) (ReplayFast.packedGroup 6 0x7645f2f2548989418c9ce25488ee4185e7f273895279f9f2d829c1b20da60a30dd953978fc6361fb9e3e3d1609f2b68349826c9e62ce6093398a0914f9c2aa0a993e5518cd4a35194615ced73a320965d825c83206c836d824de2a2cd9de72978a627794f9f3e78da9823caaa27a8945822ce4a4bd5e2b2bb8aea20e9e2a20e8e35821c38e4af60830dd94e981fcaaa27a8b3d81ec1ce0da4f470ac8f4581dc95e2c06073064a01f80783597cacb0a22f9f293d1c7ee190469f3d1869d3a4cef23a4606f3528d465b8606b2988b350b7c24a0b7606701e83f72ef83f5818e06220387fa53b606353087fe589605b81687f220294c5817cbfa409605b20087ea2019511815c1ba08e4bdb2c289527b48cca7cb49333859e3236a491b24c891a29e4bd72f68bd629e60532739d9d813d6d654c880a5d3599f6f781fa667604b2a1a0473458b0a7de604322f8a1980fcd164af56db3518d4a5b64fef3518d4a4e74f5b3d690953d1cfee3d1603b34593cd80dca620d9603378c9d913ddc2aa3d3c6361fc8d567ae8f4e1b84ed303d82c6744429f3b48f750a5c29e0068295195cbde10f4647195864634e602f00580fd80acaae78460272a09f2d808cc7e385459f310859e138601f3b7898d806cdde1fe8e0d805c122138601322d8b017d6c7fa7d6600f183a00b10684ad107c41e12a5e9b3979e99323cc0e3734c8b3238c8a2e2600709a9ed1800c04a7ffc32e070836141acbfa2a38d462c7895223b8c7a2608fce3f4906a4238ace3825ffb41483017fdc8fe29e5ff32ac83097caca167ca89797fbcb0a7409f2a2855feb2859fc77928d9d41acf963fe890e0a89fc53e7cf9e41a5fe72e99cd67f8cb6a34c5fdf2ee88d57f6ce5a7a65fd733e8d317f4c7123695fcf37c8e417f2c2c67f1c0b20c45fc323d89a97efc2c60c45fbb2ff873a36b5fb72b489757ecc952400477f297877d7ebc0762365fab23b9d2d06bc1ae0125fa706f81c60125fa33019eb17e7c0ea0c05f9b3578e317e5c0ea0c44a071958a057e4ca760c45f8f0af83117e2cc6e3905f8722e8d0a0435f8321783657dfcfd24238e15767c8be2c29d9e2865f7b7988a1d7ddc9827328e097dcd05212e416b04681697dbdd0e2875f6b35d885e3904ecf25d8fbe3b34c0b3038c0a2375f573519f557d9c8527d75f6303f802a0a35f5f37c8e353b7cfd23b75f5b31f8e117d5cc7a3825f5329b8dcd7d3c06e0585f4b2159e797d1cad238250372a69035250c9f2251894223a88ba39b9d0e2855f4300d828d7bac9123f8cfe22854c3b7ba8a15268cc3a268895d7abc72a7ab5f3f01a88d97ceca7226b5f3704681717ccdcca2605f2f22f8a1a25a9f2b3ef8fe95fac2ea5fa5f272639cca3845ed32c288be7b48a19338c982338904b73f90493e9c9063e989697c8c24e0d85f1f2be89b57c6c3620cc88697c5ce6a2cf5f132ee88dd34fde4a2854d3734f8b5a34d500f22f9c2139dce764035f0f3778e0d7bbcbaa2375e7f32c898179ec41a1bf5e077818d9d782cc421394bc30208bc20fd5e07292890574bc9522605cc719186ed57bcfc626050830438a220a288dd41ec07e237507731f8806385507310686ed418cc7a260505f3598dc9414c06201a8a25411c09e29e50372c58b2d40cc96a2608fc63ec502b2a99eed409ce4a79e50230b59e05407c2d678243cb11f83c939fca9239f501b3559e7d405c70673141170e9811518fc74657b43a30e89d2d101c3a610143af0eb863d103c3a610344170e98415102c3a610243d70e883d5261cb1a2614a1f27c8a1d285c9f22854e0f2c78e0d0d6cb220d64e132c78e11382cb1e3824e1b2c78e19264cb1a264498f2c6898d260cb1a260498b2c689890f4c3a20f443c70e883c5401d01e4014f9f4078f9d3b4d01e3b4400f414800d402d0764024eef41d8eed309d0463094fbf4118fbd3abd0463ab4ffb4188ff9404d0624174fff41e8ffd3edd07a3ed4f4341e8f41400d0824004f6b4208f693c7d0823c748f340688f13ded0363de4f6740d8f653acd0363ac4b4f41c8b4d3a7d0723a74c2740c8c252d3d0222d3500f40a8b4d402d0262d34adf4048add401d0162b750034028add3ffd00e2b74a574008a553fecffe2954f9f4018a5539bcffa29548f33e788f1003ce6e00344130e984117afc2be0d94e172c78e155a1cd4a5a15d4f2af9ebd2e3c3b62e35d370ed9d4d710c3be74d4d072f99c4132ac3ba32a43f70ec83f50fcc3b20fc48d722b88d5238c8ae2384a072818d05737c3ba737425728282550fac3b20fa43ef0ec83ed0f9c3b20f9443b0ed843910fc3b610f44db0ee84d910dc3b610d44330ed843110bc3b610b4a3327f8a31289c9fe2894a2f27f8a2d257c8b625748db22b88d9237c8ae23748ff22c88fd13ac3ba13a44df0ee84dd139c3ba13944e30ee84e1199c3be199466b0ef8669198c3be198465b0ef8659197c3be1975cbf0ef9cbd7c2c2c67395d2b0ee9d297c1c2ba0c15f032aa8b35)) (q (ReplayFast.packedGroup 6 0x767620f3519fbb31e8e167329f2d79ccd162a185f62ff9e727ee4d3f34f8dad882c2c67e55e7b2168d760b19e79881d12244a8049880c2c20338305798ca8e2c288be3459e6187fc84a734606b0da836e2bba06987cc9ce87c61fb3518dde31e9f7587dcb2225488ee2418fa23f18ff60d4898587ccb0a22f8a967878bfa41690667439d1e28682ea24461ef17b888d87acaaa2778b31879ca96099a0457e2c8ee25489f22c288be2418fa23f190022608dd67e261df0db836a2988aee2cc60630b588560db49b306e8c9626c605b2888ada34288ba36b9d222414afb2798b322968a6226b8afa0d85d5f2c2a04116ecb720ed83ba2df8c9a16e55031f087ce5404ccf3339d5d78fc32678f60532a0a051767ca827675ed32a09ed141dcd5641d5eaf8188e0281648f32a59ead22ac8aa23c45af393a1dd0b7c0aa16b409702582dd162cc421624527048852580ace6680a5fdb2ab9fd97e0c2d67e061e30af9df92b6ca9a2b660671afa065877cdde1f3a1d1876c2c67fc61d731ea0e638461d33518e0d759c9fe7595e637988a15268cb0204c89a1245c09e24588fd40cc95240c61cf0cc8361872c2be0c49db679161c728088b22af8d5e29e61c3316914186fd1a2345920d79ac0ea3065c8b8729e6a86fa1c63989c8926aca9a2c5810d22dc8b62de88b22db89e626a89ad722c93a8709c8a48361c32c5a1b2870493b22b88b22db8b5e2aa89ea24e893e03c8c15722d23248888ae2de8b6e2d78c1247e89ce22f8bfa71f89e64818c9a31e9c89871c8ae2db8b5e841a07e304922248391fa2fe88be7219c8e3358c5a6ec86224505e6b8708e662ab8aa200880462db8b5e871a1ca81f8c1a03a9f9e0c4829a1ae9e69872d0c20de9109871ce668708aa22e08b5e1b78dc229d8d3a1ae9ff1870d10a0dd90e586fcb7a2d78c5d86ecd5e39786dd86dc83622861b322b8b822d78aa6289810e0a18d3186bcabe7a661ab0be8a79869cdde47249ab06e8c9e26a59c36869a3619c99c1868cc8231e918d867ced60d2619b28088b2864cd76864589b62a98da13e9899865cabe28088b2359a1930b18a79323c2d61bf4ab72ad8c8d6fddc166bb86726fd613347f88be4845793068895a26b4c2f84a8c5e30b8e31574c8ee2c48a9222f82622869ed23f78fc679f448312097925749ad61219799574d7926ab4adb2c58a251dcc84e7d7476f1dc8ada1db52934a495d205f929d4a4c192060929180cc12e310a1314b4ca9680c9ead21cc87210686f94b2d2d21fb92c90fbc4da13780160fb618f75e8e15862c3ba1398b7a012618700781710fbcb560fb618304884d985fcbae01c83ed85bc936041548b2eb84a201983ed519c49e85b545751594661fc948985ec37644a61771ff87f253f4e933a483d585ccbde10e41f30d181f185bcbde026843985acc7a59540a3028842d859c06204061630268435857c09a10b615b0268bde10d555731f8c7a55548cb232a151855c7e61f687ce53b4e933a48155854c08a15ea149526d55255887fe526614f1658ca5852cbce103614703a84b9850c12e32a613f2f99d35294c0560f146df2af8dcd1b6c6de29486d90b7c2fa0b7613b04b859a138613701583cd84cc5aa1384f771c38f75829c832829612f3218e111bacd463928e0916bca7638c8e362f985ae1ba843d347cb6a3479cd50d7c35e2286103017820e8405be71a286766a85ac76f9868a19d9ac56f9dada19f9be584acc2a317612302582fa8485f2b2a09f292e8cba22ec8dbd849c24e04a80497d6cdde7d65f7f0b5882a0db492f31e90623559f7d01ac06a2ea892e2375d5f70d9b923349c31149c52675760d3834870a1c3933d834d37a1c895716b2cd46834579f1818c9d162c58a13857970ff9b115e4d792112847a5eb57935f9844e6cb54032ff9401120c48211d845e1239791120d79612084525e757976b29795805cc428054faf5528bfe3eb61230188105847c01200a8291846c33e2c061171b383c9844db726e287626d45a9f6a79afe13e9ab974ac58a6fa5cdf74a8c427378b016facc421375acb11a9a796b0c0360a65a1b6869ac26b2869266b5ac31a3868a6885a1b6fa9a1a1a59ac1843c06e0a6610b2c481520d261072c58a9a2cd5f0f3519f0d840c11a05960ff01e8a3180dcaee80d8a2d83ec07a0208a2583dcb6e2de8ca183ccb620078b860a38d3228860ef2d58ca183acc5a5764acb2b28981839cad226060e30db8afa29c89b5836d08e3f490612eeca9a2c5a0da33f9cbe2ee60df2ec8d31835c10e8358a212eecd322ee8a25836ca220438252835c07e0a360d33699e3238260cf2019f31832c06e01d8a257cccc8623b89527cc8e19066c2ca06660c73f48a55066c19a830c2ca0db836a0b48c3d06ac19e06a804982fc0d6031804982ec11a07660b70cc83696a5c50e6a5553776495350b2c32a0b283653d5c7ee0ac8f460c98f563b8835982cc81e0da60af0b29df91a7de7609a86361a760ab7ae8f6e) (ReplayFast.packedGroup 6 0x35822d079c8fa079636731897e90d4c38a0df926a0e1837e4c28ab20d487461c7a3658c5de4a36a43530df83864c283528c582865218a8609f825a2aca0428e99479810c9ce81063170e1837e4c28ab275f945e1f5a3158e7ce6a81f63172ac9d7e5179f9e8e7940a17d8bfe8c594862a19eca7ac63177498b1626e89ea279947a5208a8e8c563a727a80ee8e8c8e629c9e4d8e7c7461c793f97e8ca8e7e8639b0a982b24e6639752188be51e63238c896e98e4d2ea22f92e1095c336095638f03b94798e2c7461c795898e1c5de17f92b18e0c0ea187831212e84aa0b086558dfc0de8dec27e0c0562759581824ac487321c86f51f7c7de58963773ba83d58bcc8be8bc9fa9233e0ca05940872339052832a0fa0215fab26f9fa98dcc41a35d885a1bf636f17f85de491636b39a9e85816c9c633a5c538418d367145f6f2a38bfa23b89f23e75ef327a9d25798ccea412898d73fcd760b19fce2658a790d4c35230e47572898756288464f13385490d4c3520df94490d4c64e21f8d822c887360e2837e0e1926a4c2a3067498a9a2c589ba27a89e651e94822a38bfa36b895223ba05a3f389820a089868bd8c6e34783560d4943a2139fce5d78d423e74daf2fe8a8e4048dae2929e1d3e3dcfe3e3464f1938c3b21f87ad193def27db8c3a0e2837e49a947a51287363458ab2798864e352a367502a20a5175e072739e0530ecc3a7dbc37e0e1930930ecc3a7bcc37e5215e430969e4179cc25a7db4c3b2c28aba0e2837e49a944a27a8c2203b87362b88c3a3508d4a351945e52582c63b488467bc940a7f38c6e52089c279c636334596998d6c7461cd95758d1c73a8d155831d1871e56055af2fe95ad568cbfe2fe95a18bce2f28d65e072c288be2fe9e058d7d68a1c496c18d6ca862c28a158b3cfde3fa9db23efa2ce383635735d88467f3635371f8bb62355e072a39e057faca867fa634f35183261ff8dde8aca1d2421908a78e9012367867a1dd5e972739e958d2cc5a7255e072858fea7439d1e4169e058d1cbfe28e6343312895d8cfe2f2285633b3e589058cdc8ee3e963332fe88f18cbcc5a4a9632b2a69d3923dcaaa23d89de24f56731cf872a59c60432c28bfa8109ed27438a4a4169e1d731c41a73163272a6a0ca8a25f87053991136bd0123e58dae7e189058c8c8be5bd631f35d885a390631b10684a98c5c8ee8166313275814e31689758c3ca423ff630b2799d258c1ce6a8414da7352871e369630325495ed8bfc9c274b49e32789cf98becbfa2738ce98bdc9c20649da53b7c9c2064835a3b79da58bccfd23fa62ef2909d2d34ccb622e18d318bac4ea1525fe32d49fe18b9cb5e2e08d3189ecb5289e62e32db8b8235f9b6d304cb622dc8c118b7cb5e2db8c112e3c4aa2e384b98b6c9ce22f9c7d8b5cb622dc83b60eca2d330484ad7deca867de62cf2b4896d8b2c09207462c71bf86ee35b86658b0d06223ba0c58afc2ee0bca2118aec7fe71762b71cf872a59f62b33518dde1ff907d8abc07a0fc62ab24d8c1d8a9c9e281562a303c84b58a7cb562d68dfd8a6c25219962832fea2818a5e0668a4dd4226a628f26a8cf733d8d322d48d7d10cc42e10c80aa2fa4d1f7bb8d1e26a628b2a69d3a7c48ad98a1c43602a86f5237c92a41488dd2b0cc5a25ec5f205398bd107c8fa75940c7031841d25cc9722b089795fad78e5fa5cd712e84aa2f79cd588fce62208a23e2cd6283178902556bcbfe56b627f279823d7bbc9267bb627b2d98c5d347cba63478d3189dcb562dd8d3189ccb7613a626f895a0dd89accfa37f8b567f552cb4b287fe20292c1697d78e52282ee69762671ff9c11898ce6220b8f5d897cd4a351958d896cb562dd8d2d5e3c2ee0bc978d0b3c6ee1bf82ce1995bc317a9bc1895cb5a2dd8c5d5fad7ea68c41af30d84dd068c1a206b62532ef83f1879c73e879464f3018b0a22f864d73cc82273c624f34d9a35892e03a4df62471ff9f0d890c8227d7623f2979f5d7f4cd4a7f4623b2ef8d31039c0e60f784a988dc4c21de623302c825a884615741483055aec5de1f18c822238cea4108f894a1cbfa2ff9285544c7d61f296b9540e15654095117edcc82769904a3395da73209f2d729caaa2779da533bccee36a5a577299a562849c81315cac67ed4c533158c524025cc720f9cc588bca961d28da97c1c95223ba1f95b1cd4a35196c56f3d68a34597116dbc8b22808a796d7cc5a339415b056815e0124d3f2a982767c1464f2a18d3d095c64e0955a9f6a79b5e14384f26db5b5f6f385026d742570ae82557bdca5e7bd622b3519e61889c3be0ed86f9888dc5268e8a1270b55031f29501239c94624f8baa239621f024805e040621b4219e3a1dd55ef27c8b0a3ff50ff43f910201254032fe940128dcc7a7a28cea28d95ee40e62177cba0474128ce97a2cd467a24fe33f88905368c2867e74c3b2a18d168118da6096905a0c19d0e29c8c39230c9ce31588c225a4a3b3688a3a36b62132738bfa))) (q (q (ReplayFast.packedGroup 6 0xae9d39210c84276b643b05e9cc906dc1b67df5f230af831287282167c85edf03d9edd90dc9d2901c8be7ba61af1b78ba686b5d472af8d5e0af8e5a7a18ae22ba8aee29e9f9a26983611d6c75a751a40590ccb96145a13590bc2be873642b3f19db2382dd2e2928e09909cd661bd64230a59a35849ddba7c280620a6607323ba071777e1260db4e3f2af82c6359a02a399a1da7a18d1a1b79f0a15b8ae22468ba62f586fa1278c19324ce5e38f9e9a38d8dce3248ba6777621f34e8cfe887641f898a2372ba9e85886c6368869d91707c32288d5ba79079c1e2249ba5707dc1e907c8962279b897aadeaa2bf9f81906c9a23906417177a05d8f8cab28f8a3a17a0cab20b58d762179f82760a3a22fb8af22cc8a7a2669e8176acd6676a40af02b8435033c2c20339d117c6dd7a76457932c58f9b414a2890eac7fa5e441170ea8115238cbaa2384dd324988d5346cab22cf48a728488a63e68d19232cdd210e80aa29e43d323283d1058df1a21d411f058811e0d864130e29269903c0260058101902c02600580f9901ccf20eb607b20ca079900c80a24b63ff3f79d5d263ddb23f18c7a263835687563fb3ff9086386429f0a783498fdc2be0c4a1ca8fcc21a0ca83617eecab23f549af27989ad6fbc2c206983616c7c9c27ee5a27689868a19f9bed689da3a19c9a25113c44e11c9b1d8fbc02a00d81d9880c01200a829a880620f270a20d0cfe19e3fc424f093833d8fac3b20ed84a98f9c4ba12b809a10f63e32eb8365511c1b651161272af8baf0c4830a024806284943f30198bae0fc63df04b84d98f6ca0a27f82998f5cb8200886660a69ef61bd61572a9828285562af33f865d7adc2be7ad4a9f1afa2ad243c01607642e70b9890d28acaa628a40872a78085311cc46139498f3f19db226363d3398a1058f3cabe37163cb022855a10363c76a99ad61179a7d1a1d9b21a19ae17fdcbea7fd63c335586e58efc24e0a35f471f8a021732c2be7c6a3a1729cc0e03d9ca52bec87e3938189263c98e2628a4a7d149af06d8afa2b98aee26b8a720d849933859cca26463af7328e198e8c2be0db5b4320183fe6d063632af82c67c29dba3599d4e784856e129a15a1be4fd73f5a35f0caa1c98bdcaae3968b35312cc4a13862870b19d12038901d887c6ee2da8d6e8a15da70b18d6688955032709da50d4c3525404a0735b8a05757ca82757420f083a21d880caba8805e7f23b9e7d8afc9c241a60f3010a0f12f6c9c62f65f3326f9f31833cd5683360072a0a0057baca827ba55d327095d17d4ccfe34e4a5b2969f5188cc84e7f361f32ec8d39875ce16292a1d5804c61e12e40c718480c559cd6724dd87124e15feb34596217f4ca028045fc78d897357e4cd167f45f175b58d1659f5f1306492e5786cb8a37e9e197b4cd7620b8e3d7accbfe5625e4b3459e767928a39799c61206a822d304cc124214a1f7f18a1d798c6ba0c05e173459e0574eca6a0b09e15176c5da40948e70c0831229c88e601f893d5e4cdde25055132ff9eb141fc2ba09c8305416c262287459305085912b3e2be87c4a33273906231e895223b8fce7dd8ace3fe4a232888a322a79d41304de3a1de44b330484b11f7cab288247d71f587dd3e7ca5e7e44f2b3ca840527eca267c48a21250cd4641f48c723b89c6798419f0679cc208b425709c825504cc13208b47030ef83b61c0485b182822d164c22e08f817a26e89850d4c7e6544418f1878239062c3528eb91e647793b2062971216497062fe8ab278189ce6f3818e56a80ea7e7a37e0c4825a09c8a720b09ed201288ee1dfd70a2799791063e3ae0d493b22ac85925c18bfa06396c235282b206297122a189f23608b227e887264158f9e3d288ea23b9e665c2964627989b27c545930d4818e5b0818a5c4a3ae4ec80ee2ae89ea3088b062509bce164a3a256a4593360a07e39a8c222ba89ea8eb83524ec8aba03b818e5b08d4a0ac818a5c48a8627c8b221c98bfe7ac8f9e41588ea3d2893e2399e6601f8076591877e08c823e1658592390418f0d4818a5c4a3ae4ec8ab28ec97067efa23275f418b8eb83524ec91da4788b2274989ba27a89e65c1970a51c8a8e2fe88ee2548b1221696c20ac8d4a74e8d0a367905641690663f18ff63ed9d1e7ea898627d89fa230890631d8c72062818e2315d3b5b08d4a2fe8a8e2a99d3a26a828622ea35e2419d237489e1d216c3528eb93b274989e65c289ea5c189ba2c58d828c18aa6797a20a35d968a56a873a36b8fce8bd9faa5918c6e2169fce1eb494303b89ea2a189f22ac8b220ac8d4a250a3be2fc9fe98e8e37e8e863bf03b8d9e2fca3bb7938a72823490b23b89be2425ffb2c58a9a0a19ffa8a263b72fea337254a3358ecc2c67935feb7fa905622e8ff623a893d799c2b22009e652edcbb62ec810d8ebc3520dd94716d4c9c623b81926d448c72318e758eaca961ca8d4a3e74a173f78a15807c61e1ee5b531fd8c828074c4f313989a14185126d448fb) (ReplayFast.packedGroup 6 0x52f4def3429fed1c9ce46109872657a942a2c492a67bf8dee2c58e4281f89e63918e4226e905a58195f257f88be2a0a4764188d0a8cf4def50a8e467bf8b16390a07e2798d9b4d5960657c95d257f47273949059183c952400a3fd04fce02416813e92f95e912dc39650a413f04f92a682494be109c37a50a413f380905a391a07e84195f258188be10993562ac9e862ba813e3078d7218980ea7e582de3ae413f391a07e84184b27a18aea2ac813e380905a7098fae18980ea7e582de12d44b39389f3e0c04427824a4e504fce02416960e391a106581925a8248d8e36694be04f84262cd8b3e2ba8b0650aa2620c795de1ca87260ac9356552862618389ee575929203d88020d6830279c8ed9109c13e4a88a5e2988ab24d5872a1d395de552a26220ba3721bf8dee1098ca104fe09252f8e4604f95de8988aea7a1a4a104fd2a282494be3638d96380905a391a106581925a1ca87121c993565528ab27a18d1a189942a2b88ae62bb8b0626e899e26589de05b95f222fa45a7baa24229e80b274a82ba0b084b204f9c8a0de804a8df92954a8cd96391a1065819ed2577872a1c993565529e863468aea26e8e3229d9ef63e7a46209680b276795f1496ce464f98e02416925a4a895fa380905a82494ba39188a21ef882220b941a57852a3380905a496a09252e8e46228882e4d3935234692a2509525b504a09252f8e46228882e577872a4d58d1a50a89e6496541350495d682494be39195fe22887be208882e579941b5778326505c2b23b75413391a1b54f9e1b657553e32798d194d6e4d24d4534f930872a0dd94114a8c9e64a8505b41694294d2dd567fd530f0ff87166c24fe32a088be26f88ee3f8505b416930e58492a657a8e46929a07e751a4b14c3d05a0e595e9416dbf24169612391a09249092ff50a94be496c37a4a95243390a1ba7a18aea7e68b4620d8d72357a1ae841a07e2798c1a3289f9e2dd86ba34e505b6fc8d0a2ab8e463908b362ba905a3579d8e8248b468988dce1ef8836575925a4bf930e4d2831e3b7934e2799241496cbf2391a10692e93e250593e650883263b7941e27789e6506925a02ea435416ce462ab8b362c1a1066fc8d0a50b935a5828a8a4168fde3f1a4da391a10658282622a28aae2cd8b06390a07e27995f65809e7e9325bf33919fda370942e2fc9bf230395f679b935a932ce46390a106582826281495d202e960227992a979bdfda3918dc26fc8c0e57da106390960a26ea4756fcdfda3918aae3718d623708bf250b9e6e5529bf2582a4ca7fc8e420c4825a26e80b224d9d9e57d64cb5828e464d68e4226ea4ca57d89ea9365bf340d89aa2ea89263065b7f6df88926fc4f6f3558dde7ae8f6e38643170c58799856c49e85664f720688a193cda7e19f9b2193bc826858633b20988a1135c4d61e64d7b2da8d7a199c6661bd5f630189f611a7cd161c4869d362cfce362a3398a8c6268a844776cb84766c24c933578c9193acaea8bd64e792e9429938c07e23664df0e392a5936c38e4aa64d757787f2579534b4d282b24c364d30dd94b9933c38e4ba64cb02f826276764c70de92e94a8c37a4a864372c2a435490c37a4904eb73ad82f5928e4a24d564c30dd942592fce5658364bb0dd94bd92dcc8683f64b34d5a4af57a839250a64ab3919e85929c37e52f64a30dd942948dc15248d649f053815249943f71ad83f548dc14e48d635f8d78361926c0ea7395d177e99d15800c2be8dfa4620c4830a27b80ca09ca001923ce5606260ff9239d5d020c08283f5f6b7e08afe7da649706ca061758cd662af9d4e7588dc5164c8ee25485927405f273219f25924cdde5a05d872ac9d85212c84a75c4a1b0988a19923cfde3f19fa97d7ce5a3579f5d922c1b2066a0ca414822d906de222148df229da41a0da40870a2808503fc05e03f802605964872ab8e662cf64833578e5a7d95eff3999efd91fcabe3f5647b0c09ef624d86dd91dcdc28f38bf2916430f18588a1037c0de0c364731fe908678e9c1d91bcba62f58c198fcc2be76da3f279163e319a86c1762cc9638e4c9320d8abe3244dbf2ea8dbd529c99e32947f752987f61fe94b5529d4a6203959d2efc2be8f84a9f2ef8a9d2d1cd5e76244130ef83b61bb43af00280061b383ae2d1841191ace4e3518e1524cc7e23218e4e3518931390caae2cf4af721881ce3908af62bf89b629c83711d6c67a1d664673459f797d4cd662af9d4e3718ba67d4646303d9d11917c2ba09c9dc9916def63e7825a02c9d9d915cd161cf9f797b9cbfe7b95e8b2729e89914d4c253a644f0ef83ba1e6644b2fe96c9911c2be0d864434b585e259054ef3e3888d531d8be07f97cd530d53a34595311f2c7ca53194ee1f194c1531c7c21f494c590fc1f607b9765411cd7629e47d70b090451f2c7ca1f5603f04481ee3a4c5162e58e916a4c5066a45feb4bba03e4ba5bcf6f39715027c91e02788fd16fc3b60ee85bd5ddd77607f980976bdfea5965d3b)) (q (ReplayFast.packedGroup 6 0x874908a4049dea58c82aa1ca951223ca3c2787955e2fc83fa8a8964d183c60e20c9369183d0ee18382be20a883a2aca2e246350ef18382be793881e20a883220e918a453915245691723929d9242290122ac9fa27e5912d183c8320af9e4e43b915a45a8a0e26b860e45850ef0af9dca0969146793916a207883220ea47e45790ee26b9156459514745a8a0e0af91464528abe772831203495d60118299452c81e20c963a20a883258c9146452883245d918d452d14620c95e2452918d578d16a1a795e1451d16a207882a20c883a462914e454914657c91722a195e557cc042007916a28382be0a69dc9579ce4a7649e327e4516b0af9e4e20e883220a82be2ac95e626b8312030918e2dc8b8645a88fe7468aa235f55e745b8aa28b8460f20c860e45b916a463460f2c682be207883220e89f25788b0e7fc825a455918e4629152377860d463c2be2ac83128fc889634651572c389f22c69156463a1a6183c32218355e320c9439170c1b27bea0a682586165778af20cb8a6229d88ca2d98be613985c1577c1b27bea0a618585b6171832e78255db2bb9efd575e3f6921465712a865612e54bf0afa49950bc7f23558f5a764542b4238fd27ea542303282720129fa677d541f2fe96b91bac8ee2718c7a83986e9506c25e2c3a4554d5c8ee801535336b8fcd4aac44a6e552a72158bbd450c9da25fc7e290544b725f95de45094be76595e612d935604f842650a83920e395ea4a99f7e82481b6925817a58495fe5758dde4a5c8ee1fe89c67c9514312da4a125fc4b64d5897e9394f5b3d6913d25fc4b64d582aa25f960e35291424a9838e50a514326b95fe2c6897e58384262a384b64d5813e28c9612824a4ad44fc2aa18d9dc5412c28628b4d87849865290944b736192a641284b657a504b50a84264aa95da2409ffa58188be12c92a6276897e5838bfa2ac914244f814a05b98ee63a8c1e0dea00252f4d8725f960e1098a8e2408ab2450913e04f942a41295ea4aa95da7fe84b23f596062fe89ce52f89f222f9e064a58b3e70b89e6361a1f657f52974a5842650a904a57a89024aa95da7fe960622f89ce25f960e2fe84b22ac914244f813e3988b265849c7e8af8c1e57f9f96189a37e03a82ba06882394a5d42a41295ea25f960e2ac842604f9e862cc8e624a552ab50a92aa4a9866e0de94be4d3e1e21ed52ab25f960e2ac842604f9e165819d268f4929727996128af95fd412c13e0df94be25f8ab210989ae58395fe412a2be584504b0df94be26b95fe25f960e109813e26395d6366c862285c1b28e8498f23b89be1778c828be904a74b497f25f92a650a92aa4d3497f50a84262ab89ce2408d82450913e04f8b124a595ea399897e2a88b3e2a088be27995fe36692428fda47658494be342898e2855297109890204f837e0e494be4d589ae75195fe5848c7a41892963f4892e42395de3848dde76595e54aad2a6360914244f813e0e38396109935657a89020af9d46399a4867bf897e2a88bbe5848aee12c88320d895d652988be4a8cc7e72652974a587ce579529f76c8fc631e89ca87552971ef9f5e584929639995ea1f987da52f9d9657752971ef9f5e5848aae4a7929681fa1062cf95d650a89e62038d9a75c94bd4a7d2a604f84268418902581816e50a88be05298fa4a6dfde2358baa37052971ef9f5e5849efa52f87e657a861639988a1416c0f6739442757c905a4a5842657a84b610995ea4a6837e50a529b10994be73a9d7290b9d9621287be05e95d67b895ea177813e4aa929a3558c7e7d19b1e423929e3c889de1608d1a0ff8e6a7299549109e1e252f88e610992a54a5d5f241692964a852ff05283494a5d29650a49773ec89754a5d2fe4d488e605b929657953e73428a294a5d3e674989ba2c5a1ea283832204f8b1258495fe25f8b1e377895231e92961ba53e70c8837a04f93e62c4961244f914257f960652f8b1e377895227ca28640195de4249d91504c93637053e7277a1ea3468aee05289d652fa07a7af95d622685e262d48e77bc88e54d4d3527bc92a54d4d2a6239cab227a80ee23952ff398a09281f92fd4d3c37a52f52a357c905a50a92a257a83964a952a33088aee03ba07e57a92a250a837e4d38e5a7b894b94d3ce6a7c294be0af83660d881b221a52a304f818a7b894bd4a5e1fa4a4e30e42152433998ab24909e99416d356416a4ad496c06e7758291416d5f250a905a82496124d5a4de81f8c2227a89ae3998aee57f960e770a0a62708c7a5778ca61ca9c39416d42a92e935525fd60e2a896051c9c9ee921413f04f8726584459324280b21644727392872625f960d3b6cd562019f3125fd05a25f8e5257a4ebb0b58d667d2497f3918aae2cd8aee770a48626e942a416913e45095de355897e8fd82be8788bbe4a983620c495e69358832052817a02c8dde57585e231f8eab0828e1a76c8ea925fe48650a935625f95fe279a4dd25fd356391a10650a897e36689ea93747275838726) (ReplayFast.packedGroup 6 0x2c688be83f95ee0d0896d03ec0fa4589c8a45491e5402c84e7d74bf731e8e52385495705398fd03ec0fa2fd900a22c89560e590f5255d00a2558396431500b22c90a2255909a0e4909d03ecbf648890c2402a09222c80fa44391ce0e3a1e243a40fb22c920631e91ca2d78b7a317a48627b802200f81662dba0923268e6600ca1e277f8ab61e880fa870990a07f97f5402d0fa42a88b246e89560e390d92fdd22243588b22fd900a47aa48246e500b82492312fdc8b24818b7a2db8e023268bf67be91c92fdc9c231e91864728aae2fd900a27aa486479500b46c88ae20191fa8338dd640291e62c5881e48388be71850d748888b248190d62ab8bf64729efa46c91562ab8bf61f68d56380887e732817a45a9b1d435d22222c920648c915a45990d6396904a81f90f647095d246f51674889efa4594663300903d133c4ce2138df22e080461e986611dccd5e1dc51ab185a4f5459cd5e83d9dd144bc33282c495700f803290b884a0764663198879922cc95622c922124ecdde7d548b322c895644b893a4428e4a43991b648c493b3918ab27a1893a459512f44b920e44b895646a88ae00880462b689aa1ae828d46de09285e51ab3ef920d44bd12e2c3910944bc8b227c92062c6910a0c891aa48c912e7d590862548ffd46ae092459517b20e9ebd24ecaee78a9dc245e45536e785526cd48b325588b224e91e64308396442518f0e592e9457ce52457518318787b122cc956479920646088b2455d10a0e490e5280c2aa8ea48b3455922247e8bfa27188b22808ab28648022011803e00c910a46c871e0df96ba881918621883968e881b243051834798956481918247c922a394918b836915d460d1e63958b7a2db8c9a255a2de48188ae39a918247f8bfa723a10684c51833958c7a72c8bfa47e517b0afa2e1455ce5648850c745590c545dc1b2911516f2b6a06626a4cb30c99b511a1ccb2686867a1a0868543fd98a66386ce658495725590fe479511b91e8d1943fd0fe2ab8e663469e862bb911a459c022011803e00c9c8a881511b00f80327af82be7e388320d8821a07650ff2ab89564818022011803e00c91664798e6641290e645d911a43fa4868248bf626e912e4849efe46a8aee0e392ea81fa0a647ba0ce45b51774598022011803e00ca2064818956479910a2aba09244b8bf62548b1a0c895ee421923246c8c7a1fc8d5638651672559c8a436837643e49572559162454c37e44249574548956459512f3779231255c7ce1f0912e357915a25590d1459d152439916648151731c58fa9459d15a45aa19645991b145ace5248c51670af916644283964309e4e24b91f9459d15a48c5163011802200c803e881515f1f38e11456c2be87151570e6909d384cdde31e8e11454c392442512f46d82d612851030e49101412c8ae00880462b689aa349828d128cd6612849572ab8955258c9620d24f0b3498f09402c3327f450030088046876879e0a64fbf2c5a1b13c2caa64124cb368699c219d867e6b844a32ab9b6d0fcc4a20fc4c271fe9a412fdcd66255c2d66db48f35c38c8259248ab1ea813d1d9e0ca05a46e31e88c61183c07a1ac83e5103dd122ae9ecd063c0f206343f714883f5023c82a20c883a1ef915232c8fbe400966a81b918245e96323929f0e4229012183965a2a19512557808e7b79369023ce4a7c3908a4048a8654489f277a908e4218dde2c782aa1ca968623ca3c21b88ffa3448d0e2fd808e1038f023c2900a31488aa2558c72309876657b460f1ef8fbe20c900220e966a392882a58c860e4ac8d82749a106277889a329965644b8c7a883936a1ca81fa6e7512f7498aaa0af9f8e43b891e24aa28e759500332c88325934fbf20c8fbe5988aa25964fbf20e88324548cb259a882a1ef89f258c8d565988dde2c78e667bf8e4250e8b0659389de0c8965631e89528fe4977400897532cc83220e966a44b91523779156183882a20c87be392963235592b259889da2ab943a22f838e052915e4da8fde3fa82be7729db23ef83120968e1a25c80b232c9d9d44bc82a20c9632456860e20c82e244b92b1456d1527649086743915620c915a4da515f4da82be5989dca0969d5d456c2be757825a7fc51574558832596515720c883a59aa1063918aa22c5915220a88321ef8dde58c96623559d922a38bfa422894240487121ca8d9e58893e64da5153207883258e4eb72a08eb67575147451927d243c29a004890d242c8ee22f89522429ea6261514f3ef896d451d1464ca514b1ada251451c38e4fc512f50e838e4da50ef0a19e5939bc2867664a571ac948a85f978a0d19769164cb1a164460f20c883a1839669164c9be23b89f22c288be39b8ff62958fb63e88fd2164460f43b8e462c7860e20a883226ba10681f9632595965a59382aa35589f22a28b0a23b88be39b9d0e286943943bc81e20c963a183883243b89ae2a88e66596943a81f9656574964d43bcdde183882a20c90ee20c966143bc7be3518a96)))) (q (q (q (ReplayFast.packedGroup 6 0x90c8a5219f9985044d9722d79969022c1ee044808a05581963a78e89001c00a1e8800214787aa14b852214a84ee07c9a7a001986d07cc26e0d3887e0e8984e64e8202014834607c8e963b9839e0bb9a7d0e8c26e0e882ca0db82d6196844a0db82d60af805a0e983464c082ee6cca03e65643a761d987a61c82ee1b293710e8c26e169882a22581c232a84ae00d832e19683621128a6229d82be373967e00383a261d9886365a0d10e8c346512400f0169b4a62499660d1a03d002c00214787aa14b87a2148852a13b800e672800a668400f09b887e00385a6023882a22581c232a803619683a6156991e64b993664a83a264c43a766a99f667e9a1668183a31b386720f2400f0e9826e0d3887e0b2836a0db832e0b58caa196854e0e8983266a9a0a64999fe67d80562e581ee044808a1b581963a88ea63bc8e723de83d6105881218e8b4a00343a321f83a266d982a64799ae080811202286d60658ea239c840611599b10e8c4460e8983a60d97fe0f1c6d607e808a3ca86010e8c44608080561808f323bc83ce90c8b42102426f16aa141070cbd2169883a40b400b000852e1e8852a13b887e60b99da08080562e599ce11b83ce3bb8cd23358f2e67599e21808bd2225854e6748caa33785620709921000c51e1ea852e148852a00083c600299de32e99d9002c52a148852e1ea851e00083c60029a8632e9a89002c52a002988e14a852e32e9889002c51e1ea852e08083460029b4609b925e0e8883a023944e15a8c86511995d0e8db466cf85662bd426f1a29b31002c3461ea87a2148800a20a944a1a5868a112a2ae6ce400b0d18202016851e1ea87a214884ee0b28a2e196844a0e894422bd8e9250f8ef600287ea3ac9b260bb826d112c68a93c43c769e986e67280070d199ca6c2868a512400314787aa14b87a214a84ee0018556000883a023883220a88960f19a166838cb668243c721f83c615e8576132834662f98aa60283a211282ee04b8ef613a8f662dd875219786ce629457719f86961a29b728ab9ba1132cc7e51343c76309b9e0d1868a0bb9d864c04003155800614787aa1e8852a0b280026309a0e0d19bae28b9b9e1a286d250f40030b28556001851e1ea852e1e8852214a84ee21f8a2e1968a7e00098ae6e29b760d1868a132400315d83c662a868a1b4844a0bb80021d443c70d183c63ba8f063199b722d7c6d619f943d0f1c3c61129b9a6dc867e0e843c701683c690c9ac529fd9fe67e983267d8c66112805619c8f023bb83c5155c00614787aa1e8852214a9ab661599aa0d185560b29aaa6a986d228b865a6f9943d28bc2d68b1455714787aa1e88522023883220a857a6a9993e04b84ea2dd865e6a89be6132400714787aa14b87a2148852a13b8006153855a155855e28b9aee6be88963359b0128bc7aa14b87a2148852a13b834e21f844629f882a2258a2e196865e00da27128bc3ae6429a627119ac67008346132c6ce50f43af1118b960eb984663798ce016868a1b382ee0f384ca1d443af111805690c8eea3be8f063af8e9a3359c066899c4e69c83ae28b4a7f6399a426649c72080a4320d18ef63b9839e33682ea71a97f21a4c21a49a400721f808e0b286920018a7e6429a6208083462bd868a7114a7f111887e29f82023bfa43129fcb96111887e61198e601683ce3bd8f66637868a1b482ee1d4400711182ca2f38a7e0018cba102c44668f9842080a1361808b9e3cc9a6639c9c4210286d66874007111805a0f183ce1a28b9663682021808f323cb8e723a3a14a0018a2d29fcbce3ba8eee3c18f2e10286021b1820232e865a63286d66384693023834e29f869232e99ba61982020d18af750c925e06c85c529fc87e66f986a0808a7e18084566b74a7f080834621f8f363b9839e0bb9add1a4c69232e99b91a4ccba6b69ac61a49c426bf4a2f0d19d5922cd3f60ff943d22bcc962bd437332582be21881ce2bd837229b9f1d222c0da06648872af9f8d133c29a01282c240a40fb92a8189008c02244280fa0df91e503edc8a008c8b244a9d96428802243990c20e39109008c4ce48180fa44a90a229f8a767bea0f6774a1a24798d820088b820118b5e28b8d2e0a4879e86f888671290d21c490c9221e1be71282ee69b44cf03e90a243184ce435887e3608e6a22b80222e080462d7a1060a4888634ba221221d10243744cf44a8a7e29d83322de8b6e2d788527f3836a3288c5e1338596870888322188822229ba9221db9a2219c11435ce4e48c4a7f44a9e2229f50c71d2871e4344a7f44a8a7e77e91e529fc0fa360912a8b88a9a2aa8a7e428920687f9cd21ef8b1a439920e46c918681b91fa48c89f20aa8c8623b8ffa422a469428d12a03e8d820af88b24318ab242850c744a9cea22cc8b247246eb3f3908a1ba4a2735282aa3fd46bf04386be2894a2f77e8a621e788ae00880460a3a2e628b50a3765a2e1427cc861f88e1525bc96e774509b7d9896f29d9e210d0dfaa3f28fb62c48952) (ReplayFast.packedGroup 6 0x4e88dd62ba8e627b4939a78fa2f64f546df1b78e1e1618aea1d59e864ec47572ba8dd631b8e1e1b79e8682493260de8b3a8419f0249489ba27993ce4ed83424f047530dd950d1b7ce1e1b78e2e37c86ca1eb46df3878df22ba8b361eb9de61b5c38e0dd927919ac5865a2866a82494e919ad44a19a85865a286cf398a2351b2c8a218887b51a5c37a4af466b0dd937d18ecbea02a45c73578aae7f685b32e98dcd16aca9a1d545a70df950d168c3924c9458737c8c3915ee4124fb457720f9da915ac9e68154567168a3dd158c59a8f745572ea8dd114bcae22cd452312b81c65524497125a161142c22a0888549132c92a7cf4493313989a13d9b65123cc4e6e6448b122850a14484f66a6448b11f986613c98a111fc4fa143985111ddd422a7810d11ac9ce81744670de9531118c7461c794a1117cb522d58c9d116d70622f9711074c02a00d81d1115d69e22f9691114d62605f9f11113c8d67f78dbd07cce4a07c41c323b81c1112ce4a24e44472c28fe1110c7f23db441721fa48d102ca8a28644072a697910fdce527d143ef3968b450fac8b6008413b04ea3410f9c13a31243e31669d362d9a1390f5c9be7e243d32c78a310f3e20a8e043cb3928a350f1ce4a8af43af2a18a1d0e9c84673f43a32a1a0410e7c9c27ed4237392a1f907cc9c27c141ef270a215070ca822f641af392a20d065cb0a80941232c5a32502ac43e02a9d55022cbde127a4ee51940833588bde1b7405b0178169014cdf6281404f21a808e21e400b16ca13d001d3d60e3948d000c052110800201381ee071800a003805a1368026005812276d82be001405b20c95dd003c1b28f7400b013805207b81c608d8442000800a225803e1398b562d98e66305400b0718442228808e20c81c206ba3de136832e048836200282be016a40a04f844e5de800e15697d9013c236014844200083ee7529d3207c883200f8032139804e01983e230d8082065889e02241972d98442228839e0e88195020e03602043a33978c15065cb661a886ee1109d320e784427528c1a305890236081960e883a60f183ae67e84625e143c76e884625f543af33c83c61189b9a0eb9b8d0f1d7ce5f183af2e488a50e9db7211897b90e8c44275284561168a565fb97e25f7978a2849455065c3a60e884866cc99ce6c89b2a6ce8b9206543a35ec97aa5e883a25df43a76c399ca6c19b1a0e8cb9a065439f0e783a2124848a12197ad0e8c39e5e99b0a1239b2d0e7c39e0e8845a11797e50e8c39e5ef846a6e5439f115846611897c9071c39e071a3c611584666ab439f0e7847611b847e6c4439f69f9a7a1229a81071c44611492a900cc3ba0b2803e86284da00c81c683042432c08a6a0d94237000866e1ed403f0ee801600f812e83041f30fa83e62d5801613941ef000889e224808a039e3de136832e0da408b161a069014c002014808a8f7858604b82ca071a18a1398b562d981ee1ed88a239983de039a2d107bc00202280528f781ce00881b20ee8bbe4a293420e39409065ccf22294157896a3e1044caba0388305022c052000836a2bb8af22bf832e73784da171889e81a4053000887e224808e20c882a22581ae137a3de1369bea2dd801600d832e048866a0d882be014800a0fd808a044815604f81966d3856a6594197157855a666408b065808a6c541970659b4615a995d065c55e1569995055c1121448156157855a6084157623856a601411302299ca61b9b0a0d182ee4c2408b044857a6e79a0e6f69b820229bd5044d92665f996e65a997a022c2ee09086ce3638759014c052016c05a143851661b98c215e9809016c05a6c59bca15e9975016c50a622855e642405304f9a2600380526f4855e72e40536898b960149a166f6997e01683d1003c00e678405315783ad002c00a022805204f9a8e1579b01022da7a6ad857a64f4053144984e1579869002dab26a1855a654400708da16e08b40030ee85221e887aa147800231b826e0028006044805232a8026005803600f832e408865a83083621ef883a02388960708a6229d82be12b8dce022815655c95ca56194063db9595055c15615699466558d9665341576af9aa63659aad022c3fe8f182ee1159be64dc405314787aa1e8852214a84ee0ee834e21f854e134883281882ca0558052615845661740530148346022993e1159945055c65a05580520d1808a64f994a65082021b590f249893fa82f822d055d862615985a0f19801044c00600287a2000851e1ea852e148852a13b826e21f8112169808e20a88960708caa12b803619681560d188b219f868a15d855a6604157055980e6049826606867e8454157156894a629857662ea1166314113016826e0ee834e21f82ca0da836e2bb832e29882be0b58caa196854e044815606598ae62986d619f9372464943e0ba826283097664149675065c44607e86023cc8ef239c83ce2d0a3c9055d81660386d619f93720bb9811044c05a0d1808a044844608086023cc8ef2)) (q (ReplayFast.packedGroup 6 0x36b8eca3f383aa5d188ee74ba10a32084b659a83761889542023a4890eacbfa1cf8a9682a86ea0eaa2b25b4965692595290b9d7025ba96f23518a8e2fe86ea0f188ee0f48f9636b82e64e84bdf2a6a26e2ed8a352f6d49651e946a2a7c1f2520493b2ac8a9d1b3c93a1b393052f5c0368434173004802605c4bcf0998eb52eacb0a78d403b00ea1852d7cb1a8c0403700d8b5d299ca6666a4ba7057822d2e6c01e01082992e5c26a79d8b93741a109022c08a1be42ff0bfa3da86a433f09a8b0e0cf9e752e0cbfa7924a2f7e9a0c123ee49617081b223e490f1068a2d20ec2c641c841a8b186fe0949ef5145c83a243450727388be25c411f04782ea0bb97b5047d7820bc99e9016c05e016811d122c48a14544fb0c884f504dc4da8f781360d844f737784c21fe8c12806449312484f61419a09124d83213e9841123c492123451713f850314085166a4450361585026254b7b2de961a1fc96152dec7fa201966d243c90e6aa4b5f0068171299c68613e99b919dda2619d99c51a2cbea2f581c519fca661a299fa19f9b711a2c68a19c99f5299daa66f999a9243dbaa1409b55226c0166b0483b20e9aea13c9b6920ec4fa6a5450f6e29c121439ad1126c49a78347f72af9e111a3c502682468767b99e614399a5199d9fa68c84fa67a41972548195197c8d68efa075196cd760b586fe186df6a002836d14cc2860c0448706195010d9cbfa56c41d31ea861a18881d212194b1074c1d22268606188861a84183663469e860af8ab22bb9ff20d88312093806202489de0404367074881e188861a4a283664cd838e4ff43671868622074882a20e83664a2808e1ef85324be93464cc856f31f844114cc38e4fe940e3558c7e3778f5a386436718695750b3d03a33941d32278606188861a17287a214c81d20d98b8219682ce2db856e5738e4a57142cf0b38f5d15bdba66bc86661a3868a71e856e692465b4a093f60de949d0d9d5768418d360d9890e571436784182ca2d2865a0a58685074c6061868366074955d0d9cd668418aae80a858688741d3186862218187a21fd8afa14c8b922978a762998d5a10c865e0d98b5e8418e4207482962de949e4cb83764fd4b7b2de86861178d39074cb5e7fc8312018829a00a81d204089de3298b965559bf50d9d5da0d94b93186862218187a21fd8afa14c8b9a2e98b925734ba739094a681a4b930b2865a2e44b9b186862218187a21fd8afa14ca1062ab8dce3718ba634e8b6a2dd979e8ab8b922d74b974a095665278c7e05f90fd2e4d5762decc7e6fd4b5f4a3940e0de94b51fdcafa2de8b5e3598b821fd82ce38d4b830b282d60db8a2e35e9d352ded5522de954e8d891452dec7f22be95612dbc7f65264b5f2d787fa1fa958d2d7d57a201959d2d2debe2bfcaee7a14afb357819238d44874a2837a502447b396819235c447311c847a1219aad11cdb9611c9ad52bdcb322ce8aae39a4a1b0af9dde7af490f55d940a56694b2562869e0ac871256f8f4e0df83762c595ce56a875a4d0406f01ba0163c48a7d1b2c65e8ab8d028f3424f8fb890d013c7de093804e1b288671f780ea2ac9f961899f9e0b082ba01e86551b2cab21f7824e03a9f8e219424f2d18afe1f780ea2ac824e1b29f9658e8af62289f9e0a882c239186561ac966a7ab96323779d924229dea5888642886832653446cb1f78b4609386ca7e780ea2bf9ce60b086561ac87ad1b2d6461b294d20df94351b2d6465358afa59a424f2bf87de03a8ab20939f9e0c482c21ac8655093c3ee2d1824e39886c9093d4d60938a1a062424f50d837e590412b2bc824e730812a08b4b4703a8b432ac9f8d2bfc626460407b01ea3d21ac82992bdce66490804e2284abb00486260f786552a7c2be0c14a8b0239ebd29fcdf21e644ff1229ab26d684fe62f44e34d286f90cec4e20f984de0ce8b01295ca3272787421c59395294ca522959b8619c9ab9295c68e19e9aa1294dba26a986826dc45d71cb85d62234a3726a907a8ca4a3328c933a727933d28cca3255f872a5694a331c69c9e5614a1f26789ed286d6623959645281c54a14846676e99af219c9bf90b3cdea37c8d760b39ed22f9843600a82da199494b2a6a0d51d8da4667c876268846776b986766b3493b09a825e4ea48d70059f4122dc37a4b546df88ea2911b3c26651b45b31cf82663459a35161c5b278441931b381921b7930a37c858651c8e6282486ca22cd3ee19ac38249a41931b386de4c28df251a858651c866a2ba8e2220b883620e945e50e93ee93a948e3d583820648b3a49a887b27994811b7caea7a186ce1618e6251c46cf2bf86de1b3917a37c87ad1b3c6de2ba9e861b7858621e86ce2ba8e5a5c580fa229c37a4b6487b2ba951a1d6ce627a147572ea8ba604346df21e86de3989ed21d6875619a8aea8bda3d20a58d36229873e1c396dd229c25e0dd94c268d487b1d6875616188130dd95191d6cdf282487ad1d5c6de19a85864ec875682493251d5cdf2) (ReplayFast.packedGroup 6 0x7e9836d045c71218d9e26190876e1b68ad23798a4e0458985137d74a5c89fa256f44af03b9e69120cf6a7894477377974d11cc7ea707446f75e90750f0c7da1f896290d9caf24d242e730a854909ec8160b19daa36141335b58802596412b0738021048c5f205198a9043c9c650741072ac80c37ef901e018a1d902fc0ea7e34097271874e74880bd006cbfe006400f7bc8a9a2c58096003807f0a388b9003e106227800d006c366571400f7bc8aa22c580962a6807e0418016414a0ca08b800e2c5801a1e887aa2f7a276152859a13a401b3078c620f8848a5528fae11c97ca5f9846e5e6400f2c58a9a0419052832822e006807e7bc8aa20258c1e0309d26279a3d284189fe22581223188522122813a003879e1e3810d003c01a0058c46003a119048e106225a3d22a887a21ea9c42043c6ee3078a9a27f9fe233d88ca1209575041def28a2807e11d8b1674989e62a889fe041810e89d8689043def28a286ba01f410774989e68f48b162d5807e34a8bb22d69ef28a28476048407f2c5a3d20fa9d262798a9a7bc89fe8ca810e28d807e2d58b62041827a0b9879e8a783c204a8b022579cc204c43c320a81990b9ca9a041a3d27bc8a362d48b5a2a8809630789fe35f88ca12080968f495ce8f480962a895c68979ef211d9d26279a106391958a56e95b2305934109eca9a2c59ef228d8bb62d68b56043a32a01f847674989e68f4812327f865e37f87a212d9dda1e58489041dd26279a3d22c59ef228d8b522d58a9a2d88b5a043a32a01f809611d83ea2a8a1220418916746802600a8d7e257901e83589fe1e7a29e84640972c5a3d20fa9d262798aa22a69ef227f86268b581220a382e60f0a32a28d827a2d48b562d6875612e822282f80961e7a00a1ea8c62137848a12d409718984ae8f988d2025832e82943c30a38d2a2379cd50b9c1222b686ba26a428f75086bd048def22c58aa2189847674989e62a689fe04882e68a286620a39ef22a68b1603086262a881220b9a28a2f7847674989e627f83c280388d68ef86de1e8850a04e8f3a13a46df2c58aa22f7a1061ed84b683a8c350a3def22a68b161898aa204882e68a284768f49d2627989fe0f084ae1b788d2092828d234d34a2fa8d7d1b7ca9a2c582e68a289fe2d68b7628d868b7f5865d0f0dd267bc8a9a2c586262a881220b9a28a11d89e627f83c1198c4ba0f0dd420f086dd180d6925a6a40259f44777bc8aa20309ffa5a89ef28f49d2627980c27fe96aa5a68a9a0f196910b9e0fa7dc41232c58a9a7f9875628d40c319b9d26279a106391a3d22a89ef2048972a5d4973e03093d62a482e65b78d562f642e72a8a3d25d49d26279973e7bc972a4188fd2423a10639182e654e9d9692596fe7d696610b9caa274989ba7bc972a2c589e65cfa3d25d490623f38f964f580be57186263f4908e2f7a1063918a9a27f82e62fc83aa5bf8a3a1e884ba12d84064148c5a29443ab1ff8e110b9e3d22a8975274989e65cfa1063919ef25ca93d62a482a60f48d5235389ba4188fce3e580be3f1903a2548c7a23b921e485887e07a8ce233a8c5a31484b63cb87a21808cb25bf40bf2a480be19840c32a88b16048a3d25d49d26279973e7bc972a4188fca3b1866e3048bde0faa1063918a9a27fa3f654ea4025b7a1da0b19fbe882948e096847640a80c208aa2aa571831e1a281c6842843612d84d214241232c59ef22a6a3d28418e4674989ba27983aa0b987a2048479352595420dd93dd13fc2825d18c8259a428331fa169048def22c58a9a8f4a1063919d2626e89e60ea82e60a084b63168aa219b8a3a2c59ef22f7a3d20fa9d26279a1062278b1627f812277684fe1e5879204e8b01048cc122c58ada048a32a8a288d213fa2767f8879204e9e1930dcc368ca84067354c372c58a9a27f8a5200690527358949305ca8e2f6c2aa0f44a53776828e8ef84fe09488961e583161974a3b74989e62c58a9a7bc89fe750a0fa1b78ada0f0c9aa2dd8cfa19742832c59ef22a6a3d28418e4674989ba27983aa0b98aa219b83c27e786260a08d1e85187a28a543c374989e68f48a9a7bc83c257395ba0f195b10f0def22a68b1619b88ba2a88c1e8f4a1063919d2626e89e60ea82e62f78bfe1e884b631683c26bd48bb83e84768948a211bacc5a6f0444b0a084cd0eacb168f483ea74989e626ea1063918aa22a69ef21d7844a0ea8bd9112cb161d79d26279a3d27bc8bda3088a9a8f4a1063919d2626e89e60b983221128c222a69d268f4a10639183ea26e89e60b99efe19b8c122a38bfa1ba97464f78b128fd954222e8d0a2948a3a41590663d29d1e3d1903e7f296e1294c73a1c495ce88296e122ec95223b866e74989ba2a68c228ca810e28d88ba7508b5a3e989068a68c5a3e884b63f1862274b8cba29446eb2fe8a8e391a34e1baa3f607c93c1304cb6234c8a351bac1f254a43ab19b82e283c83220ea844b5cc971e2c78dde2c4823711289524a482350eac25e1cf8322))) (q (ReplayFast.packedGroup 6 0x5bd85de39587c62238f7e3e18f4a4048e561f196d60ab95bd043c2b609e83e600a918e0df87de0438e5639a953281f89ae56b8c1e3298ad272c410f2ac87de11d846604344778668d760b187361d1a22655b8fd652b44677659531043ce5654c810e5bd42b709e82b60f9837e21295310f2c6121e98c6222042b70f9827a0ad918e0df846611d950656496ae36689ae1c585f62ff96fa5bb895227083c911dcb122ac832211d95320af8d9a06c8a160fa96da0d887be2bb832a30884961c791a68724497395888e3df8f8676c901216b9e1e5c9447717285f652b913644c8d9a26b81b27ad95c256d846b26e8235119c37e2d195060df8b4653d871e39584665b68662422901273b9e1e308951d119cd9a54c44030569e650adc3e609e802a4638ab2395818a92587de52b874617d8bfe0b19fbe793951e30789ce6e5822a70c42af0ff8a3e54440570c887d218d9cce789869a40586da1db82ae0ad8ac63788de62e78402131834a0158e7508dcdde2c78235106c84e2798c9626c8a6e7f343e700a97110cdcb1a352872a2fe89c678788ee4158a023f18ac909ec02a09e9711043dd8204342831778bfa231427b0e493cd043e49626b8c225969736043972100ac02a521413322798bd014cbfe176402b11d8132878802a763805254ca04e5b5831e0ac846692189ba3999d8e5d38476878953223989e646a97220a0973681c9659014c02a11d827a04c402b11d8132878802a01483361198d36232847604ca1e223995325d3974a5a7a04e5b597223558712273a402787973641589e676c9c0a70fa0222069dad0cdc79e04c431730086e9014c47604c802a1e78df2208a23e3988aee1e88e362289cf235a9ef62269cbe1628a7d00ac47604ca1e20b1881610484c21e78d36014846a2aca1da4009fbe22680620a6a3da00a86520cd86ee3d88bea13592ea059814a106a2ca10d84963b4849e1e886e212c8bc637e8b8a1e6831616783e62c989b64b78ad2640441b11d81321e78d36400a1da2ac9fbe018829a19483368f682c620586ee2fa84d64ba814a226816600aa1e210687a28598c622408426316837a914990d135c8161bb8ab27efa1da1e78d3601484128ec87de12c8c1e85887a2318860e2f18dfa1358b8911ac13211d881687888a25d38466172a3b2185965a54c974a5c8880e11a44c31bc813106dc4c2173989504cd6f606d92ea275814a11d81320af84de3808dde14688ca483920a7bf8e3e2218a1a2bb96d602c87be02383623558c7e178817a3aa451b38092ea05284760af851a399a4867bf88862d28aee02388320d88c7e84094a6645451b275851a2ac8e020afa2e2482974a5b587f2764908e4108bbe0238c7e1789ee681795be9189721146d20e04141b71468e0211d813206d86be232920e4828aae57546bf483920a5b5a0aa7ee969d146c132137e0925d341f3034a37906dc82a06d84120088bbd04cd53293196f604c81f254c8dde11d88e6137a48638f89e65cd965a5c88eda5b544df2ac87fe38088ca5c889ce596974a8178bfa2a386be174a34e56f84b65a783cf0f683cd07cd53204c8dde11d89861ff88e607ca48638f89e65cd97225b58c7a4188d568eb41f31858e02232851a5d2972289181f242290125cd96d6279a05603a84dd146ce02232a1da20987de096a4e2307974a1ff8dde2c78b1289195ae42190925d79c5a3b1896240144730548c5a13085d21468f163c68f6a3f08c5611c413304c846711992e904cc75a5d384762618e62346a41e279953259681325b594165cd475b11d8ab2483920a54c974e5bd8c922c8875a39888365d28aea8988e3a38d8a4e5b58c6e29d8d425cd82b21fb837a4ba88e67e5972230795ae7ea8a8e23b975e8314a4f20d9d8922ec0ee8a9447752193ce933847622e912e05e9d960cca09226ba0a62d68e6629393ca4f493924ef895e4d94a4f11d88ba2d68e66391a0920cc89ae0fa881e73482a23058aea913819a5d38a4e0368bd9293ca4e5cd4c1711d88ba2079cd2298912e2cc821a2f64a4f5c88a922934bdb1e787a21b882965fa8ba331684b52d6c81e7348a6244b8b3e0d7c21e0d74ad35ce8c7a31f9651294c9de2cf4a4f0f48d465d24a3b20c81ce81a48d33ff8fca4218e091b9d0864238ffe3f4a2ed11dc6e622e93ce5bda09211d834e39188d27bf8aee9339dc25b5a0925d389ae81fa0a65cd97223b696591b9d3ce22ea0921b98e667bf8aee77096f65b5974e764908e3f4a4ce824974e26ba07e82982825cd9faa5c846e722ea09228e96f65d296d65d3a06e4b482aa1ca9d921fc8bf22ff8bfa42295be5c89dea1b983fa8a8a4cd28ec8ba824882a794838e4ba96f65d2974e26b8c225cd81f25c849db3578ba230b49870c78322541495f20181ad245c08e81a48d354ca092232d74a392974d22ed5320dd93cd0c3c8360c34803023a3a1041c82a10481051b7e4727d646bf1fe85d91a2c9da8a0466354d94f5190dda6865a47d13ac2ca) (ReplayFast.packedGroup 2 0x43c10e5d242733559b1d06bc9522708b1231f8b1e0c89f5a37786e5031c3da7e780ea031a37e09c8401043c27a00a83e60ad810e463837e06b89ae54c41af0df84663958ca62b481ae17795327328e6a346821e6f641af597965253383c290e81ad119d65a54c9cea2d19582))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,6803388630646420),(1,33325903889),(2,32122162831),(3,55935633),(6,17069317878377),(8,105667),(10,55673428),(12,6697835649908356),(13,45164173),(14,45172365),(15,25546276491),(19,6556273120453166),(20,4476741065661993),(21,26763773519997483710133228516861834443284),(22,6062658566560393),(26,61180553),(27,161921789160684080065631732701830),(30,17549413919378),(31,7755433907409061),(32,17625666899609),(33,15146926041733),(34,2273153679652825934985),(35,25954172462),(37,2310108437757055513),(39,15833585258121),(40,12530342776463),(42,4439649310553496743),(43,15832234676391),(47,14866131530385),(48,3897949133696745113),(49,1792600950456353108625),(51,52769415),(55,7611458537465989),(57,6697835918612127),(62,7753776572461599),(63,13764334262921),(65,13357530562201),(66,13766483845257),(67,33341614109),(68,13833189533829),(69,55597364285749763201317478215978078237),(71,11702210941977),(72,6202077742381585),(74,26218413711),(76,4638017210427662348),(77,6556273527832214),(78,54105771),(79,45154860),(85,600772190535748494168238226),(86,3500891359399975558),(88,4582425770742852750),(90,11839114910340),(91,45162637),(92,45161095),(93,32945591468),(98,13213634720287),(99,7332185273344654),(100,66975412),(101,3805764099281428),(102,6838846670840452),(103,2309813577722072733320),(104,3735817411837107844),(106,3500961728144154244),(107,4512337619607069),(109,1626380856105914081804),(112,8876241752596),(113,15966584522793),(116,25950509608),(119,8423450695245967),(120,17073763356869),(121,3718051850314391178),(123,4511172749189134),(124,24333591173),(131,13766481484425),(141,2292092252676978202),(144,8811238468959898),(145,384501833071900366350083705890),(147,3826312857559310479),(149,25146241683),(155,32126883471),(156,4512337620397582),(160,1182775238656642014734),(163,7755433907415717),(165,28501422229),(167,11089403298981900),(171,1778471352994997955485225),(178,49888915),(179,14504772185923632),(183,17626477186711),(185,4313721689099290764),(191,4438520929086411396),(192,40183944),(195,17626462248593),(197,8319478373046825),(205,2310107888001248793),(206,4511847916955588779),(207,4263157299426316),(208,2201632751000261149),(212,8949636802314815),(214,10066995192540174),(215,4619052836433240719),(217,4439156040803366550),(220,17551295594137),(231,4511031946665486),(232,4511926111727636),(233,2355858382584357416601),(234,13449243297347103),(235,1182775522678407211540),(241,7610355528539721),(242,1755815759943657904193),(243,3897490429849186961),(244,2310319545199137302),(245,617715624475744648935805466),(248,11842745355919),(250,66684561),(251,66974398),(252,31320001161),(253,26267916730927),(257,28640880777),(258,11969020128410137),(259,15970888659592),(260,49901219),(261,19493323295),(262,17551298748049),(263,16933632420999),(265,45125676),(267,12530342776454),(268,7614279934628007),(269,15828877659782),(270,15829951401606),(271,15829952974470),(272,4475982331013661),(273,7985440267849),(274,1007656643328518358901386),(275,4620463861115490501),(276,14179603856911),(277,14595419834932),(278,14595422980672),(279,34154072750),(280,3284542377171382814),(282,3769486031162471962),(283,22076165221935),(284,2818811610552861),(286,17556947979956),(287,3068227619003849228),(288,7444243346351745565),(289,44849454609),(290,8315629300946989),(291,8315629294612525),(292,4257600687010240020),(294,16035842444965),(296,33471426198),(299,8213794818171529),(300,28506688153),(301,88108),(306,28509047433),(307,917802228369371332678788),(310,12805221734026),(312,2272848034045565428886),(313,16105367230090),(314,3501490389229841540),(317,2310319541298420250),(318,2310319541298420253),(319,34145393775),(320,3176526769737195565),(321,22829384110604),(322,4258763493333869193),(323,4258095195590520877),(325,4258095196422569005),(328,8174892081563692),(329,44911245),(331,67219667),(332,28635902600),(340,4293630716956139051),(341,31328412357),(344,12804953034383),(345,13150429730447),(346,14248599954056),(347,4472477100301853),(349,8773783801650838),(350,21244183068),(353,9024343482151095),(354,16447756654218),(356,1625929724084965118486),(360,10878095473693),(361,12803046143005),(362,8742383975229588),(363,26267917517371),(364,8595173534886425),(366,8951012270366371),(367,16378903742094),(368,1783539954434531475089),(369,34426712805),(373,5769115597763010089),(384,1903623935236419381279),(390,4600369248871464598),(398,4439156313267195542),(399,6767926818665001),(400,8773508649530001),(401,8635867705732787),(403,4257989643979802764),(405,3284824958128164998),(406,17549015994527),(407,1182753860344605956975236),(409,4257602199915354644),(410,19335493657),(413,9019453372170293),(415,6274934910249520),(417,2179892327468521247764),(418,4476740126137873),(419,2179891545427051039252),(420,14381599701008),(421,12388846812701),(423,4263158111562269),(427,8950050332695710),(434,4620459733375084185),(435,7472301440264725),(437,21244164633),(438,10911423485731878),(439,2310319816176327197),(440,62227131),(442,8319478381173289),(443,25549431974),(448,16930540701334),(457,17138851086992),(468,12803044293145),(469,16042431721685),(472,2253931787229804394004),(473,3970782156829040269),(476,17626476934831),(479,6979719311170624),(484,34132799614),(498,6556823548625471),(501,8670227166728839),(503,24606225041),(509,17625670315673),(512,13284239809582),(516,13215362726425),(526,3429292609879495321),(528,17136296487583),(530,25144671897),(534,6169173083887752),(537,8985301139927697),(540,1201753501491362787572886),(542,28089555996),(545,33461973640),(546,3627732947076719241),(550,28501420683),(553,13213483679261),(554,25951535660),(555,17556538482335),(556,21244164121),(557,4474336141520158237),(558,7297001305485969),(560,22828446422089),(563,7755433892715146),(564,158763969331689221216083416090),(565,24199113355),(566,28506688132),(567,4115038294071675529),(568,16040144767620),(569,52769425),(572,4582918419585228352),(573,27835861128),(574,913172348584087846721669),(575,15833181032070),(578,1588263248642448392),(579,1755797816258301607570),(581,17618131819566),(582,8671395412546198),(584,4439754863674731657),(587,4512337623284791),(588,1173551656132835307567),(590,21380802696),(592,1182883750150548782136),(594,8600133710196882),(597,4258726032875477521),(599,4476740929609230),(603,34288006815),(604,22829382797324),(605,577126531686144909259788),(606,8315625259686417),(607,4476741068554799),(608,11759150178276422),(610,11759150178276366),(611,4511925306425903),(612,605636407630738981682190),(616,8812546560177295),(617,32130567823),(618,64072388),(619,54345361),(630,17626476960472),(632,16383071298190),(638,7755433907398788),(640,1182775028582410907161),(641,2180901345306048796716),(647,16452058947727),(648,16797136145044),(649,3811435706829984263705),(650,16797136153241),(651,3501490389229839492),(652,4474338759325807144),(653,32809003720),(654,17620019797663),(659,9024756330103471),(660,34416467657),(661,4474338759325811257),(662,34425131207),(665,2179892327468521244692),(671,8985096728695962),(674,13284240077358),(679,7256724283356700),(680,65383105),(685,17625670849193),(686,1783395803992955359365),(688,16241455553041),(691,4511930544067097),(694,55937172),(695,7642403933415576602),(701,34149081280),(702,17626476936372),(703,67188377),(720,41759368),(722,34409627289),(723,7011619336587609122),(727,28672418684442),(731,4582213494395928104),(734,3357094071376838196),(736,2310106169204566557),(739,3284824958128168584),(740,23439388980244),(741,4263157303622170),(742,28501427861),(744,88173),(745,6204357455974533),(746,45664479817),(747,3897946999632505999),(749,16317309628629),(750,8740386001479320),(751,13357122403993),(752,26488166565),(755,1533796187879255048),(757,14592733424269),(759,8742040377856180),(762,15903245291158),(763,25543126155),(765,13449173369913918),(770,17142474166916),(772,17071071127715),(775,33347178664),(776,57774737),(777,2198590496517460352532),(780,16317175407770),(782,48851009),(783,3500504126356786308),(792,121516),(794,121485),(802,4602202692574348450),(803,16930540702879),(809,34154060974),(819,16248989638712),(823,16454879108267),(827,605581067329868977434672),(829,8953906156891316),(833,32132126375),(838,67215513),(844,33350314147),(845,33350330548),(847,28628559496),(860,17626477220583),(866,1583184770618934664924228),(870,17546996429457),(872,14661586334353),(873,6777925769841639991),(875,1990149329749390343049784),(880,34425137384),(891,4416629711480588300),(899,13449243308649534),(901,13449243307596862),(911,17137102581401),(912,67236560),(923,17139785612953),(926,7335878509758284834),(927,3479087575113048270856),(928,193345),(929,221977),(939,217873),(942,17135757513375),(945,213789),(947,10034980117845004),(948,27025822361),(949,221981),(950,4476809653808687),(951,2783832318948374),(952,219935),(962,17139789556377),(964,6838640511356036),(967,211759),(968,217903),(969,221999),(976,213813),(978,211767),(980,2870760691398346570766),(981,4261370867760654),(984,26759229106),(986,211771),(989,4472477100292633),(995,171841),(996,222017),(997,215881),(998,7755433907398793),(999,64828040),(1001,510976471268149705346116),(1002,11267803901882409),(1003,8739491302920748),(1005,213837),(1007,33341933209),(1009,211791),(1012,217935),(1013,3897948306243662481),(1017,215893),(1019,8949357888204312),(1021,7444104811786046486),(1022,7588219999861902358),(1023,7516303143849202714),(1026,34290890415),(1027,7331829841433144),(1028,215929),(1030,5588935808879710742),(1033,2292093077306236975),(1034,3843903803834835594),(1036,1985390081178635332),(1037,67218128),(1039,5912387943879447048),(1040,217969),(1041,8986886527348374),(1042,33476150936),(1043,17074569463976),(1044,15147331818117),(1046,17138171851414),(1047,17143959761079),(1048,44862053961),(1050,1995009075275844591177),(1052,13081309175465),(1053,26268053302831),(1055,14867740567176),(1056,4403550420481708213),(1062,34426680991),(1063,6886012573481468463),(1083,28635902614),(1094,17625659028116),(1099,25953123982),(1103,5588619562386745881),(1104,4476740126924305),(1106,32927468164),(1107,14959691086465036),(1111,26267906507323),(1115,28639844517),(1116,11267803901881897),(1117,12047289496209),(1122,4512337623286331),(1123,14587878474269),(1130,17618139176593),(1165,10464699625485),(1168,17556937454225),(1174,14591654439565),(1185,7048438648984080),(1189,1182883747260162399758),(1190,17625661935813),(1191,14539958832102417),(1192,4620073385215166511),(1193,6838367380127385),(1202,4582214040905596432),(1204,2310319753499799065),(1215,9998687764228113),(1219,3176379217596145193),(1234,4439156316495236758),(1235,13287063371417),(1236,1584025812222600854671928),(1237,1876493624794180125),(1238,4473633420460709917),(1272,34414080657),(1280,13766475698716),(1284,9024343208465033),(1286,2310108438557112857),(1288,240598826743872582915993178756),(1290,51434266185),(1291,4512334934207001),(1304,17479206497820),(1314,31317904009),(1321,17486880005263),(1327,17133874262673),(1329,4257600136734072849),(1339,11795569483214896),(1344,44849454606),(1348,13238136261865001),(1361,8319482680629321),(1384,7050091137651264),(1396,5851777874457),(1403,14680279575991322),(1436,3465180459479367737),(1438,4474338760936452153),(1454,1182467938349742845999),(1457,8950049109503552),(1501,3175539957498389006),(1507,8313700577473049),(1509,2142998694447963725353),(1530,16237696440345),(1639,4620283118937499665),(1685,2254761506879107541584),(1687,2179820092847758012953),(1703,4403828865614538797),(1714,1182883750152165175352),(1735,4512342859349006),(1744,2198591129836156902953),(1751,12956659806658605),(1759,4258200878629545008),(1769,13280055160880),(1779,8740318624148032),(1786,16448965138603),(1787,10947106513543),(1808,16861283575442),(1812,9024265877776440),(1839,16654588274325),(1840,17209452206731),(1841,12875151531689),(1842,4582425151189889678),(1846,25543124622),(1848,11056284949046301),(1849,33460399240),(1850,34274623129),(1852,17626474054331),(1853,27836125838),(1854,16383207117454),(1856,11687544483514380),(1858,7118946850904203),(1859,213845),(1861,917894696594267584400516),(1862,33073499286),(1863,217929),(1865,109264),(1870,2309813013807095421572),(1871,55675557),(1873,17556939292313),(1875,17625667169945),(1876,16455287541928),(1877,8670227170405511),(1879,45656347156),(1880,4620462759448760473),(1882,12389946041479),(1883,17626476948149),(1884,25550470809),(1885,17548613347993),(1886,196417),(1887,29039080084),(1888,34283548319),(1889,41759380),(1891,34290893499),(1892,26268053304887),(1893,49114783),(1894,33461973652),(1895,3665026609326088),(1896,13449243308622391),(1897,33468270233),(1900,211839),(1901,21380014731),(1902,33468265108),(1903,25549422234),(1904,25952075418),(1906,33460399252),(1907,16317849112744),(1912,9024755788758678),(1914,215863),(1915,7614208122626703),(1916,3898474558921190545),(1918,25953123990),(1919,33202468511),(1920,3500504126354689156),(1924,17625670332599),(1925,8812355686965),(1927,13238136269738552),(1928,34274623126),(1931,9024756325629594),(1932,196473),(1934,213819),(1936,27017948181),(1937,3500503712831706249),(1938,2310107476485237277),(1939,27017948305),(1940,29712019103),(1941,34426681015),(1943,28636441241),(1944,32930869896),(1945,917756237926429680013444),(1949,23380884744733),(1950,17548074373785),(1952,8984613942538896),(1953,67221657),(1954,605636461463447420297233),(1955,14252096446097),(1956,7332185676788369),(1957,11547632704197190),(1958,17556950855873),(1959,4620463863129810070),(1960,4619862278976612937),(1961,171849),(1962,34426678943),(1964,12529525117494),(1965,1921962380580056539790),(1966,11056628142729757),(1967,25543128217),(1968,33460399113),(1969,13484419343478832),(1970,13273313110945840),(1973,14868009003144),(1974,17625670856809),(1976,27019522705),(1977,6633810580958368273),(1979,31327619716),(1980,55939729),(1981,64828052),(1982,25144671889),(1983,65386689),(1984,67221705),(1986,33468265096),(1989,7471618018568758),(1990,22076165223991),(1992,1995749392059266837137),(1994,4088820295307788),(1995,22967090191886),(1997,23123008132),(1998,14321487261326),(1999,28506688137),(2003,11839786261130),(2004,4620461520215697049),(2006,26268053304879),(2008,7049264363806857),(2010,34288004767),(2011,605581066835980888338454),(2013,605636479971939107771462),(2014,1182775522676794748948),(2016,34273574554),(2017,4619999168175299089),(2019,29032788616),(2021,14866129955985),(2022,17626477228782),(2023,22722979985),(2025,3500961729889246852),(2026,44857597513),(2027,28506688141),(2028,7444245549811277338),(2031,29039080072),(2032,16383207118025),(2033,7473267286010446),(2038,66974452),(2040,33350340276),(2042,8740317004098064),(2043,2092772303757412364),(2046,28640897689),(2047,27824827531),(2048,1021962346228863578485392),(2049,1876493623988087325),(2052,8174685519946376),(2054,13449243307570735),(2055,13218345210513),(2056,13449243307572271),(2058,33484276407),(2059,7047339142091398),(2060,32123213455),(2062,7469548514339352),(2065,11795575534034992),(2066,2310108438557911572),(2068,7158253234184),(2069,7332597994431112),(2070,6633809824238572080),(2071,2292091427099271215),(2072,24607800974),(2075,34139075191),(2078,14250881662618),(2079,67211921),(2080,12390725859865),(2081,12388846811673),(2082,17474108322320),(2083,15969948344968),(2084,66945695),(2086,34417516177),(2087,10000826524510220),(2088,17063668103705),(2089,13286388872337),(2090,4512334934207005),(2091,25953123987),(2093,25550470798),(2094,7259957204163206),(2096,6838846670838916),(2098,15147331820165),(2103,17075377134260),(2104,8388131031955086),(2106,24204335668),(2107,16454885153966),(2108,4475326264253695640),(2110,15147331832453),(2111,7570571694612),(2112,37558921),(2113,131285),(2114,19522378806292),(2115,14592727393421),(2116,3429010652493803568),(2119,28494080647),(2121,8775501788295826),(2122,62773988),(2123,6886012574018337839),(2131,17486879220367),(2132,20218434833935),(2133,15146913442949),(2134,31318429321),(2135,12530342776457),(2137,7048439326118534),(2140,16036109831814),(2141,12528184491579),(2144,12805221734029),(2146,3356741605425482884),(2147,11302996610178110),(2148,8986886527348377),(2149,33471426201),(2150,17552508808857),(2151,15241159205464076),(2156,17072014067353),(2163,25140472974),(2164,13449243308651070),(2166,48050836),(2167,27967176334),(2168,25953123993),(2169,4511930544056857),(2170,57777865),(2171,11267803901882413),(2172,16868814727348),(2176,14595554095751),(2178,14868013200017),(2180,8326484338696),(2185,33065617046),(2186,2310319750953332789),(2187,6777925770114269721),(2188,17556546614959),(2192,17626476151483),(2193,13449243308357151),(2194,7471476821518872),(2195,4475042306634838036),(2196,16860475116164),(2197,124653),(2200,34291155639),(2201,4258091820819181599),(2202,8954112449541300),(2203,33350343348),(2205,33350342324),(2206,121575),(2207,14248592087176),(2214,16655125145237),(2218,17073757835401),(2219,16861284100275),(2220,1182883713795790499871),(2221,12531135705625),(2222,2180253316578169353759),(2224,1173497261093992305174),(2225,3429292609877126290),(2227,1611509854265965987003404),(2230,8177094309751369),(2234,1116640115896412990937226),(2236,4265295268322889),(2237,66974428),(2239,44857597510),(2241,34156423872),(2242,55942801),(2244,22827233729041),(2245,6147421822282412088),(2246,6450858252650632),(2247,17557083483823),(2248,14595421407802),(2250,64072340),(2251,23123253776),(2252,13238136257932825),(2253,998000920445606203972),(2254,17618138128559),(2257,13238136269204009),(2258,9023443391514669),(2259,1182883713795790498335),(2260,2190125986596186529860),(2261,34288006839),(2262,12392086143545),(2263,1995748864086720979598),(2265,11839649929241),(2266,17488090857625),(2267,6132545448337944),(2268,17548074373782),(2269,13658415309015556),(2271,24337789573),(2273,23391666737),(2274,12529525097017),(2275,10533577461788),(2276,14595410397712),(2277,28506622492),(2278,24467488279),(2279,17488085876881),(2280,25543127694),(2281,7614419918201476),(2285,1117976814518756217412),(2286,15969936548488),(2288,5588936221332884502),(2293,1002943681208161340304530),(2294,28367202948),(2297,4187445390393037476),(2298,23666706056),(2299,14179604701327),(2300,3771846210603000457),(2301,3898476965178192529),(2304,4512337623281183),(2305,2093335735418524168),(2307,13766481745545),(2308,19344408092),(2310,8987161402359450),(2311,17626462252697),(2312,4402984713133781012),(2314,7444458927820415055),(2315,25140474510),(2319,6202088480580111),(2320,4474338206340382769),(2322,13768354746934),(2324,8740317007768094),(2327,33467740819),(2328,27022144150),(2329,1182775521026580179476),(2330,13449173780693566),(2331,4421740465164996758),(2333,4620463715187466313),(2334,9024338508722836),(2335,4492423457056567953),(2336,34290890399),(2337,65380545),(2338,532949359870470989999062673),(2340,12806015219252),(2341,24607800977),(2342,17133872688273),(2343,17061789063693),(2349,4474267033165332),(2360,28506688149)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26144,get4 s26144 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26144 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f546332c69fb1175de46012827e24e45a70c7832254245830e59279146c2be7ff82b6146804912fcd0a7ca446f1f88e5217790761c19ec502bc0ae1be43fb21586f61bf864a10a9d15050c7da1f392c1049c46e04983c22c389f2169a38613085d6190839637787ce3948b1e0c88aae21f90ba43092b231f9f5a421908e0df8ec678e8ffe3c8927a1de877625382be12f86327728bbe7e3825a21a80620d28d6605086fa0fe809a160817a0d89d0a78046430e592f5175c3964b345a711b81260f084c20e580df4bd92ce42e90c203792c64a984ad037c7ce39490c242e8aae764a0aa42592be3e4837e45c927a4a29d9a0af9ce60379421146c51a1f5446f16981260f0839611b42cf2728c7a4a782cd11bd2f6175846e76584ad11bd2be39492c60df87da1c1927a212a3864ac846e22345d74bd8e5212b825643090ba4bd8842212a42e0af9d9a4b192b205e827e41d82b642392e63f4950115dc2c615d40af29e8bea02b45a704984c10f3c38e4bd43531f39639049c3c2283812617583520b187de76e9f0a1389e4e09680b20df86990d4c3ea190835220383ce169837e52c94fe39488cb7c691710f3cabe21f80ea1eb87b218783ce8fa80c5203c37e550464321f89ae52f820e1908e521c5832237788c620396d1231cdde0c89d9282a90862d7969922bc2be2af9f8e77280d22e69f22066a3f621a81b27ad471739496f256696b631e85f61c587da355a18e223464321f820e0af94be26b834e5d195ce06a96aa27081b20d88aee308973216fcc024d5422b2799c09083c2be26b83ea2afa47e7e38b720ed8b7e0838c9a732836216f8aee08a8af5138c9ae0af8abe359864276ea1267b88a0a09484e1175c12617583920df93a24c9832237789ae4f0880f1da915d1dbe12e1dacb5e42145d70f085070e493dd0ecc85676f41270f0837e1da8abe0499d960b19dba7c2a20a793825a02c8699049c76a0df812606a81ba53f94d61f68e5241d90864259d0e3e483b2103d17252c43b303a9f9e0969d5e54989ea303840d06ec3ea21f89ae7329d7252f817a02887be08384fe39481ba35596d258c967e56295023e385d506ece526c78e1659595ba5a69d7a17541ab21f96e2550966a26b9cca52f85de1f4974613f817a57395020ff8fda3c98581049c76a0fa837e2839efa53f954244887da3558e5206e812652c81aa53a826a45c8f7e3e09db27438bf63859d5e54a8c6e278952506adefa0df8a0e4488e521f68d5606e812652c87167be85f61f68d5639481ba45c87a63df8f8212d9db23ed81523168bf638581aa141952a31b89ba73e9525049c0ea1849f9e73982ba08b812684341bb05e81ba6c79529049c7a62e88125083d4be2afa47e7b89f8e2d88b720ec83ba2df82160838c5e306848a28141ab1e984b631881526369b9a0899c35049c0ea73982ba0b08a6a18487a68df83ca12d8c6201281aa3c49e6617b812608e9bd21e28b262c0476b0df83921da9d964c9476b0df83924c9939a4f789ae7be87da3558e5232984fe4f0936a0fd892e27085de42390964ed90423e489ea6d79bbe12d861e45c93411bcd5ce1d697311a6d4b21d6952515fcd660b19f521bd43c321f83c21bc87ad0f0c3c21a6857e1b98ab286682c635da2262178bbd1d6cc02814457f15f83c21b6c3964bb457f15f8e461a683c27a18d1a2bb86e6194cab20af9df115fc3c25b783960f092ee1db875a1a68ab20f383c257187161a6880e22b9cea26b865245c8f7e3e08f1e3d296620ff86da5bf973e0c88c822d7876a15f48af0df83c254e48832ac83cd203c5de17d95591dbc3c20df83961a6953a366886242b90b22ef475b1bc887e1ec46f31a683c273a86e70df95391b0c8be548465319496b21f49635037c27e03746bf17785fe4ab469b0f086630e493d5194c7c61f0962d185cd762178c8d11ec86211e82ca0088a2d11ec86222b81ce29d836d100ca5e2989de10efcbd283b904d017c8520cc8799010c05e9038165007c3be00780420ec82921b043c30f0847a21f84021eb447b0e58479183c26a070447b1008a0e171900a3578e5a0648e321768abe7f68dce34e847a2dd8ca24f884ad171ce5a1714403176839610084af0df9279100cd5e3968abe37385c67a18aea35c84ae1008301176ce5a2af8d5e0af9d463469e862b88a7a2468a59167c86213a451b2bc8361137c8ea8bf44d72bb83610f0c3c213044c74c9837a49444970e58495130c3920e59251125c37e48e43c32c383c29208aae39689ae81f8b3e8bd89ba2ba9f9a31b839212593c24ed9faa23b8a8222f8fce40c8f963328905125ce5a2ab8b3e26e839221f87ae7f68d0a12583464ed8a8222f9fee4f044973578a0e3968aae113849622f93b5125ce5a1009a5111dc50a12a44675bca0fe5ba44031ae9fd90f9cb7632843c30df8d5e0e48aae3968e4281f9fda37389e64c68d0a2fc84464c742b77ff81ca012427b2ac885e7949f827daa3a23088af2269a191) (ReplayFast.packedGroup 6 0x37887e0b580a639a81ba41140a701582d68419d262a689fe037887e39a9f822178d767da832e0db8a7a26580a6076a37214045971afa441161c27a7a04503217865911fc502144847d138cd6616140fb20c80f9017cdf2017440b2c38409133c0767bb40df36080dd077c59608781dd125c0be8004047011a3d50f5ca820f544633929e89045ca9628940fb92585c1027ce562634057027a1063919d2626e8b162a6812621f805603e9ef2279818a008849611894fe448952654a950e3528dae263828e1f09e1e3e18f723f394d631d905687b91723d284b652c811603194e9118c4e23688461125c05621f81268418e461b980fb1c580572c58a9a0498d8203e8fbe0afa1560159ef276d89fa0a1827630484cd0e9d6f226396e9015c0fa0af8396049805643b8495015c09e0e58b1603e82be8558126360a1063919d2626e8a9a21f8e6a10c92c642e90b642f92ce4af8d4a11e87c28e192b22238f7e3e08f863d28f6a3b18f4236b805679092e103ec3968418e467498a9a0498d8221f80fa1c7874a29590ce434924e7bc89e64e28e6a4e38a0a263935d03ec39274984c2279802221fa1060498d8239a9ef20278e4626e8b162a6939a43893a24ed86624f087c23e1898e45c936a2829341021c08627b409f03e87060b1a1067498a9a27f8126360887e39a83a68d5a1922f8809e0c440fb0e5a106391812621f80fa1c7874a1ab92c606284e21188da24c546af360887e8418b1627f86ad03ee1063919d2626e8b160498d8221f86c61c187167bca30a03e8e6a549952a53f8a8e2fe828e2638d4a7878c6e535906688c9d1e40f80b23e747170e584ad1c1c6c68418e46049887e0f086e706285a11b6d27a0dd92511b1e1062c589fe0498d8221f86af0d48e69198cdae4ed464373088cd176c8d61c59d6a07644e31c7873653644971c787364ad43072f0916d0a3c9c22c58a9a4d49fa9049c126037810e0a39d260df8b162a680de54e84960af8a2a0a1830634a88de2b64497037866110cc2be43b428f037828e0e493d60af8fbe10c9ef276d8c1240a443303786d90fecc8650a909d0d4c332906428f03786e50a2cc7a811906106ec85e0b58c227da89a60db41ab832a0fa15240df0df83960e481260a281aa03781ba49e887e02b9ef28c2a1063918b168bd828e55040af2c5a2f627f8aae35982c68828a0602b86ae1bf41bb037837e0e5927a0839ef28c2837e037a10639181ba0a3c9ca53f420f8c2806a7498aae35982c676e9f0a2819d1a1bf86fa027883e2daa29906ec37e2c5a2f655040df01a887e1eb83960e481ba037820e01a9d964b192be11b92b1083cb168bd92f5037c84a0e5839206e8b168bd80dd06ecb160afa2f67498aae21f9db612581ba77b9cc906ecb168bd83ea7bc8b160af9db61259efa8c2a106391a2f606e86c623f41bb0af9db648b902906ac1260df953204983964ba83920df828a21f84e2176820e1eb828e04983964ba83920df828a13885da06e81a90a3c1260e592ea0e4837e0a285da0fa887e138820e7be88ad0a2d3ce4c9828a0a383fa4948b168bda1063919ef226b93de4da93a20d493c24ed8dde19043fb412887e0fe87ad0a3c706494428b2859d9627f8aae21f828e0a284321c1923e8db924e491862e4c347078418e462c5a2f626b9ef21c193dd0a3ca167658b168bd828e4939246495846e492428f8418e462c5a2f626b9ef20a3870725893990a3d3824e7936e4f193ba1c185de1f48c8253b9fa90a2ca164948d268ca828a26a9d967498b162ab9ef20a38c0a28d8dca2d48a768f9821e8734a177be9251282c1b221886120da8aee9224a072c589fe308a30a4d242db0b684221be49cb54a880e549406b2af8d260a18f0a0c09ef601a49c7320a05926de01e6e249870af84a276992a51c0cf6a7ae43fb35982d6215870234983fa0a2a3291c5e3ee736406b01a8dc91b1c7da1b1896252f8e6e1c5a0aa2329575258d3c220393b523fd6b65b4918a5b2480f1f6892d0d4c7e20d4464b7a788fd190cc8650aa12d16dc9fe2ed8c31125dda686590290eec3b60ee85b50fec2d635983f90f0c39212541270f0812619b8c39049c3c21908126192837e598846e258464b261884a04986e50f0c37e0e5839219081260f092ba4669196539937a19289ae2ac880e5a5476f0c88dde1db480f5878c860af830a096a0fe7b8968d0f0c80e0f0434327183410f0c37e049953a04989b626183960f089c9278c4d62cc490b2a089be24249cb0af8ab221f8e6a7a18d1a2bb9ebe0d8886a7ef821a4bb49b7049837e54e89860e581260f0887e39a9e862bb91764bb480f0df8396049898620392ed26cccae0ff8152321988d261c39204993d5258d53a76596dd246c26a241cc7a83f480f095953a486a42e1dec1a6175c2be76d89ae00885d5190c1260f0887e0e483960df93da4bc953e190922648a96a609a864a59989ae5d08c8283fa39e5cb464b2ac82be06ca35d190cab2489922a)) (q (ReplayFast.packedGroup 6 0x5298d10e4cd4a091871200a800e4bd970259a85e21fa9ba50dfc2720a0d39a0a093dd0abd39a0a0d37e82a93a109cc7a200e951a00e82720509d7290b87be05e828226b819d0a0e42e05e82be00e827a4b6971659196c241d85e2275814a4238eae7b0820909ec03a5c64273360a30600e96c65c4968a5b082471c483f5067d71a5b082725c2414300e93b104acbf288b40df18480ea27f819e037412774e8311044cd468089e3254440df03a8d3e1129f9d02fe2f23629fa9015df3e9388939013e3a204a8bbd00ec37e049804e3518e4e015827a2ac80de54c8a8600e94fe0b181121f79d7e79394b209695261d180bd00ec5c203794ea015953209e803a049811205082ae543414309e811203785c2015953200e812601394ea1f68a8644a912205083c252c80c617b84b5050d4ea095875e1f6871e2a1912a44891264478d46393865a2238d0e3448f7e3e18f4a76c9012768a46a36a8dda2f28e7a3c38f3e09183c252ca15203180ea184a37e65b9f36799411316080df09e803a0138e02037887e0448856794a369044c87e037804e380827a00e86ae04981421c78111050c3960498056013803a09e884a21f80de38086ae4638a863938b1e05092ce0c88dde16b894242195ee2d7894e4b981ce73d8bfa4b8427b168803a1309efa0e489ae01580de043812601393c24e88322377876a16b41130e592c500ec5c209e8ab2044803a535917e58891863f5403b09e81120138e0204980de21f8e6a7a18d1a81f803a26e897e54940bf301a316757403b2bb804e1f88ab20498e4e17080560af89ae7af9bee0d8802205e803a76580be7ef9ee23f580b247d9202242920902fd69e5a0876e5a6403b05e89ae2ac804e38085c2015812621f886a0a080be09580a21e985d612d8b722df920246b913a00e89b10a0c7e23518e4e59f969e5a6871e2a18c8624c89520fe8bf2264969223a80ee8234113044827a160804e1f880de380887e39a8ab2170812634689ba0e592be43090ba12580524a2427b130827a013812639382820e4932626b9d964f081ae4e84283037804e380887e39a812639383924c9939a26ba07e258427b0e49369044c3964ac404f0df82822ac83ca140812617080de21f804e044827a55094ea54382ae53f9e7a0e942af44a91222a187c20ab952627a83c252c80c61849e910f0ce5619442af1c78d4a3959e1e0e8906e0968f927e7840d09ecd9a1ab411314081262a183960a0804e0f285c24af92f643090ba4b3927a0af92a6395859e4b1827e8df8112352871e1f0928a4a1858636a404f0a08ab214085c20ab83d6013827a1f783a775f9fbe09680b203b8699013c3ca0a085020498a860ab804e53587ca53f85de395871e1b9404f0a084de7b889ae0a08ab20f281261408a860e9804e14180be5c7a38a56c89c20f0404f013963255787c2194d512161ce8245c45072fe85de1f180be8e2888e3e18f8a404904278789c635296d1137ce46106de863468aee19443a70e996390f5cab20f542af04983960f282824bd92ce49e92b28e187c60af858639592c6352871e2238f7e3e18f4a40482ae787928a91892e10f5d54248b92323f596a90a0c37e16884c21418282140812626b886206c836a0dba1de0c68a7627a83924f093b62c68bfa0f542830498e561308506049841a0e493264da89ae0b5885e7da9d824f0836e31b8c2205e82824ed441b13083ca14081262a185a226b83924e8936a4e693c21f08d4a1c785de320888e3df8f863d28fc640482ae36a9e1e4d08bf24ed8aaa27a80f213789450f2c37e1b1839604985022a185c21c18662212927a55094ea448912a53f884e106952a270871652c80c62e883c91c5c71e3528e562ff85f633b8c5a1e984b5198c5c21b187060498e561984707765954275d94e9198c6c60e585020498a86170887e1989cea49e94d653f87d21c785de1b9c88e3528f7e3e18f4a40482ae36a9e1e52c8bf254980ea8ee46634bd954248b96aa1989cc91b1c37e0e581260e493de494932637c896e7889efa76589ae21483324268a6a4da939a4f0a0b626887d21c789c22c99c091afc3de8c646af45d8e6a2bf465b1c78659198c2561de465b7b28da5170c37e04985c20378056043873639583f63529e4a2ff8bfa0e5865a19886ae53f87de52c46af49d926e3b49271198c66e21f86621eb9d9673aa39e5b3466319b887e1eb9cea4bd465b19b80560378d36049810e1cd8d1609aa421170c1261cd80560378e4e35183f604344d71359e85140c056037810d12bc29689343f72c3826a91943c32ff96b90a3c5de0fd87e27b140a77d88405015ca9a2c58126037887e0159d268418e460299e5e39a81920f089e6308a20a062827a54aa35a549828e3208c6e8c794d50f0c0de841887e39a80a62c580560b1a1563ef839642e84ae06ec2c6161885e13a40a78418e460158126037887e39a80a606285a235d8a9a2c589fe0b581ba29e40a70f0a1060158a9a2c589fe) (ReplayFast.packedGroup 6 0x69a41434df807e12d837a050802a4f59e763f787a276ca2464e84143003925102bd6aa011807e02b8aae39993de841837a022814212d408b0b18d667ef857e7d4808a7534143399a10600a87a21b296e24bd970218d88e612c973222f9bfd02bc04601f93de02b814200a826a2ac82727ef80b24bd88e688286f1050c00e4bd40af0de804501fc03a5a2803a01f819e05082c602b971209a837a4b687de7939f0a56a970602c875902bc34e00e80ae229420f2c58aae28d8756372419f00e819d06ae106043419f5c5818a22940af08380ad01fc03a01f827a050837a5b092da81f93e25c1a4025c2407f00e95ea39a807e09e81420de91e647796c24b6880a1c295aa92680ea18782ba0b0819e056a27d01fc03a39a827a050807e037c80a5b0407f0de8aae00e95ea0d396c24b6807e03781aa591860a6e2819e336822906ac2b20c7803a41d908a4249dea3b8a3c2406835a56a855a26d407f00e91de47987ae21d87861e28782182807e5c4819e27988ba5c184b2273900d067d6c25c2819e24b817a5c180ee049c9ea08e40df7048c6a14e854289598d66e29ad20d19a2a72f9be21a09c1a36d8bb2703a12a32f9c1501fc60a2c59ef274980de16d807e06a864e14281250a0c03a2294237270823506bcc7e31e963d011c04606b82820f58e660e3927a003a07e921802a54989e657495290f5c2e27bf8aa22bb802a0a59dc20e383d612d96aa4af967e1e889ae23196810f5ce662a8802a098838e7bf8aee77084b61e883d60e989ae8298ca613f9a710f5caa200a8e660f4d2f626ba07e5d195d25cc43b32599a510a0c28253a828254e9542103802a003838e49e42830b883b212d96a25aa83d220a9d967709e525a0831a0a0802a2c383d65a48aaa87a8b3211a96990f5dd965a08dde20a82d60db817a0e392be26ba4965a69296588428376596825a8800e0f582824af969258887fa1a243d35a882e259fa2b60f3802a0a5826268e87a222596821fc9a290f3c00e82143b30b884b60ec83d220a9e5230883ce0f5802a103838e4bb43d720a9e5287a8c220b58bee0db9d960a081da176841e35b85a90f4c2e20f5838e0f443d70e382710ecc25e0b8838e0f5882a76583fa0ec802a0a5840e4bb96fe26ba4965cf8ca65988c7a309440f35194190fed7525cc92f61cf800e2e080290f5c2e209c83d30f4802a0a58d3616c87a20e443d300383cb4b1a0aa1e892cd09cd7525b892f681b824609c43b320a82ca7949d960b8800e0a0894a4bb92ce4ac8d0a2a5873e3778c7e6b243a74b1a0aa4b343935b7a0aa5bf4273003802906bc04600e951a00e968a00e82e2097827a06b82965c4838e4b689ae5c289c231e95d25c189ea69687ae7be8ca506bc27a00e82720e392da26b9d96925970a5b981ae591427300e96c20aa8d560e392da26b9ef25c297062a483d1094cbfe17e8461059cbfe07b41132a39e1e2fe867a367404712d8046044404f20c890d011c04e05980460948606399a339094c03a546803a26193b1011c27220980464c98ab20b1a1da7ef883a09680628f6832a00aa4520a68b0e09486f6350953a53a94b21ce9f790cae1da2ac9fbe018882620e841218182c62c5800e3ef9d2609da2c610a804a85984d224a89aa89aa26e4529cc21524047181a49601183b20c6828200a829634d8b0e4df93d6494826a80e9e766848ff2080a19d0a0e062073802220982ca79480460b586062a6a0f225284ea71086f68b18d6e166a0de06a427300e951a00e91e647792a64ec416709c804f0ca839218182820e9804e05943a7550804f153880220c81ce16e804d0e5c83281e81ce83843930ca827a00e96e65a2a0aa5b0432b0ca87a221282090cac7a205041130ca81110dfcaa686c8bad0cac2720ca837e0e4804653a439300e96890dfc7ae0118e3e550953a535950e3518dde1fe8e0e4219d0e79d802a0039d2649e89ba1a280525498ed252c40470b1882a04184a23ef80450cad37e09c81424c99dc20b5882a2bb832a0db9efe4f793a24da93d637787fa87490864229d0e4049e7600a800e749894a4948d0a529a34631f85e20749bad09cc7a2765820b00e9519044c2721eb837e0449542059d4fe53aa0aa543411305981120828ab25b796b658c91ae46ca48676683227d6a3f60968b1242183924b1420b04481662ac820a5a096a246791a20c89d929219d9a8fd90860968b124af83933b192fd082c2be2aca0aa472963a5bf91c692188867bf90768fd89ba02c8aee42392ce05283623ab85e205e8209044c166044967e35182be5ad963280687fa4219d0e0e49e7600a43930039d2626e92c6178a05e40996ca9189eb1044c2be2ac83922de96825889d9242390420e5802a2a1811255d9f9691892be1a296910e5cc7e0039d264af89ba1a29ee65a4a46255d4393351a0aa091871200a800e4b3963a17888066e941675b896aa2ac83925d4970248c922e9219d9a2218e662a886361b2a3f622680624bd8166))) (q (q (ReplayFast.packedGroup 6 0xffc39a49a43fb0f192d90fdc81251c43d700e93090f3d4720f2c37a54643c74ec838e51c43b30e293e9009c02680b410336c8dba24881010ebc6ce4dd43ab11494d50e9ce524ec43975238e4e52542df0e193ed042c4aa19582de7554103040810a2af87d50e4c0920868101079caaa23d81e624f43832a085910d6caee2ba886278b43472aa8a510cec2be13542870a184050c1c6c254b42af31e947d055d26a0e29471039d52622f953100fcc5a57a403349a93ee0e09309004c4ee0558175000c032039803e000859a00483de2d9a06210e429374f86a21ac86b613b8c620a485260ab86660c1837631693a21ff9a3d0c1c4ee4c9950e54e87623168d9269742af13b8c620988c5a4c993a21ff9c762849c5d0a4c4ee31881520878262090cc5a610421f13b8c6231693264e887fe638411f09884920474017003879e13b86b200581f28e880327cd8489005c2ca13b8292496801623e84da122421713b816e3188345058c6b61ac8a21021c0e600f8c4200c839602141570b2879e0008562039803e8188b76055403f00f84e500dc3ea0b884ee00e89ae7659efa06b8ca671182f25fd80620a4819a09280361e081620858489083cb1626b83327be8c2274981ae329820e7118a760bc836208697f5084d716062951905dca661a184f21a3413b26b970a2548c7a2708139050cdde2d790860ea413b2c788d1011c13a0148046050817613b87b60849d96820421313b87ba00a82620b882961ed821e084a081087c02a09882e20a58d3668e9a7659f87221ca95720ab881e228838e18992bd05dc052011813a13b87ba1ed8e660dd838e4af817676594e905dd6aa53a912e26b9efa05e967e5a896222579699050c04613b87ba04e83ce014413b011813a050805213b87b609782e276581760a5821e0908d3669d82af0dda451090c8162ab8d6680a8dce138864619d849a1bb421f00a82e20a584ee1ed9d9639982ad05dc4ee1ed9d9605d413b0508052011825e0b884ee04e8e661ed82420a5821e0dd9a3a1c394fd087ce66097821313ba48644b83060848c626129a6a144821e685430713b816e0549849090caa204ec13a090802a0b882960abcd3616ca0a1090c13a05dc00e1b5413b13b813a00a82e20a5825e1ed8d36207912e16c97525b7838e1c392ee68a81b2201966104ec2e213b8b162a6800e0c1a1061ed889e44ba0ae252a27605d813a1d9848904ec33284188962c589fe13b87960ce824281e8139091c376545422b0209d6104cc3fe61b41133f78ff276c8ed68278e0d014c052011814209181322ac822a3998aa20de808a04492be23993e218041132a8802a399837a13b82ae4f88c6204491aa32984fe3169cb90abc4ee05b82733188152316991108acab213b822a09c82ae2398c6283a96a25a4815211589ce0f1969a27998fe7eb9c810abc4ee83a8c620de84ee05b8d367fa839109cc00e1a5422b0c7827200a8b1209a82ae07a88e62e5822a5ca81525b789ce22f9d5e2028d568b342af00a831e0de8b964bb427313b800e841830605b8c620548c5a61987b622798da12286721e398c904cd37e04c8e6613b8272003802a0a58c62316826a69a42733998aa200a829609a82ad04cd37e04c802a0a58d3609c413313b800e05ba1063188c5a04c92510abc4ee48d816e6124247091835a0ab94e90d6c35a00a84ee09a8c620e98e660548c5a6448bd669a43a713b8c6200a826a34d82ae91481523169a662f5990d0e4c152643435b84184ee003816e31882ae0d1d27a0cacc5a04cc14617c81310abc4ee4d3424713b824600a82960ab8e66318a4863169a6a1ed834609a99124c4816e084912d0abc02a0a58d364df827313b8c6209a82723169a6509ce03a4f542472a8800e13b816e48da1063188272091a0ea04c427317c9251091c00e84184ee48d816e4c984ee0c187b62279d9662a98562ee867262941430508045067c32208d414313b87b9014c046014827a4f781420de96aa92189ba2a8802a399826a4bd88e64f897325d181973168195050d6aa050802a0c78b965d4414300380af0de92f5014c04613b87b609e954287893dd011c0460dd805101fc9fe1904053011807e02b814201484b62a8802a2ac8e6602287a20de81124af967e5a093e223141130e9826a23993e204496d224196c9044e0aa5baa4025bc4053011805212d802a2ac81128769fbe09680b20de87a208a819e4af88e6884969108acab27ef80b2876825a4bb88e61f7972a1d695c5067cd460fd9e761ce8fde76ca2464b387de566411300a837a1e881124af967e5a088e620288c611596924f889e6273889612c9c55044c39209a8b0e351824634592c60eb88e6912405301189fe0039d2626e84b6067837a4bb92be35187a20ca92ce4aca24637787fe0149086422928a78e90123b49ce204492e1067c00e0de83ca4af414301f814212d8e662ab8aa200a82964df826a1e882ae78484e234e8cfe19d853e1509d3e61283b2) (ReplayFast.packedGroup 6 0xfe42336f384ad06fc0860138e4601187ae0179cea045c3ca4b6404f0218e462278e623998046013800e00a8d3604581630a5948e51285b24c24117003802a2ac88e67ef83020c4825a092a10e08f89e605881165244163518944a7858439045d47651f82ae83f404f0218e463988e6622788960119496058804605a93ee49a845601387a244b9d964c284b651785f220197be50e81fe0ba81be62a9f4e67e404f0118116058816a4fb82ca115944a51a930a50b87fa2a5945e50ea06201381ce5028252520416b19a9309059c7fe2029451058c0462ac9f8e4fb94960118ab27ef926a115880a5174117011948d028cab27e39fbe4fa880a51640870178086028947102dc8124ec40a302184220a980a2360805e3918e6a08496e626b9efa0cc88521e9970a591836a57a8c5a0e740a31d780a22c582a60589d2627989ba14c9ef22a680861088d8219b805e39191da4788e6a08487b25c18b124ec970a0b984ee05a8dae2c688ee25496c23f38fba23089822808c7631c89f65d5975a2d380b68dd40a31d78422360810e0a980860178e464798e6a08487b22d089ae0b993b25c296c20988d4a0aa83a25c189ea2709a2e1aca11e045854614d852a70d815e08e9b923339b6259186560288cba0ef8551045cd82084811608f823259185ca187817a320816656a43a32c69f6d0a9c08601792da11483f905acbf280495a1021c4223608e46225879e1ea889e3988086003802a27c8a8612d83a251a949605a930a0a993ee124825a2e8a3650a9cd462c782a68aca2462fc8bfa422947a1038ff90e8c7aa12d800e00a8d820f783a24f782620dd849255043a323983020e897310f7c00e00a8b0e1ea84b61e78d820f782620dd8492543842a11b449300387aa1e78c620058012000866511bc322535856a08d95290f7cb0e1ea879e0f793a223983025ba83a309683a10f7c4b60c8842a05a936a15a82364f0416b12d8b42104830231886b285d850d021ce6222787aa12d808652584924bd40871ea8e46108889622784b6021926a17c97be07f846d021c7aa12d879e05a83de2a68b167498c620e390c242e92ce0dd842a49e92b2118a0ca021848d0f7c2e2351879e00a8b0e09883767de8d0a007838e43092ce49e842a4ac846207d928a2ff85ea4b499fa4b186a681886ee166a11107dc3de12ea31a2fc92d24b1416b1ea84b61268a9a2c5853249485f205197be62a81f6832816a65b449b1e7802a2a1849a4b392522d0830249e86b28ac8bf22ff84ba4a2449b1ea84b6124c14617c846f1ea816e62a44630b28a2d115dba608197dd108c05e39184223998e5a51c971a115846211a951a26b970a31e8952270803e5b98dde04e81b32908a467dd403f1e9803e06c413b2c48322377813911ac3764ec44632ab8b42104951a0c08f9e01a96c209f86ba37297128e9880a238970624b89ce22f970a2799c21115c05e1088e664b683c6399805e51c84532d083c9108c05e108971510acdde1b7442339188961e787aa2278e6252396fe12d975210892ee003802a10a93d6098837654e8c62316801668c442b12d8b42318953a316a265108d48e001838e2d087aa1e7837a4c8953e54294ba2ac9fbe17c94fa1fc9ba5107d42617c92650eed5162d093ad0e7c17a174839d0edc5d26f281522709ca2089990906cc7a631889ae7be8ca606b9c45057c86206c81160ee815e83042e726b8022765a49618582d62179f6a1ec83b62f9861a1088d060b28ca218783da05682e50ecc03a0ec9265104cab27ef428f1a99071045c1b2216405f017803a0458411063d45e11b9439045ce46017803a0638e5a525828e2ac81161e981962e88c627ef806a0c0945e09fa3a6236947a8e5880e273887a720411700e818e39694961f9805e21f8e461ee944a0659f0a5178d5611b943a182856a520a4020459b1d0a3c03a44291062ac887e1ec87ae51a8b421f393ee0659fbe51788ca50280c70318881065c03a904418f00e805e391948e00e887e2d08405049d6d65b281965b4405f00e805e4c28e465238e5a0e193ee049818e1cc871a5128842517418f00e8e5a5258e460e6926a7659efa517943a04acd560a3412700e94960e193ee21f87b251a81261c68742517940a3ae943a31f85de0e682f249a89ae1878ca65f4412737787ce00e839a49a89ae5208c7a45789c2254a42a4238f7e3f4888e418898a172811751e817a049405f10783d6360803a21f8e4639a81162149d9625b9e2282d945e29a8d4a0d48b16521a1e651287a62e88c6280c805e1a997e9045c03a4418d8221f8e6a39187b251a839a49a89ae520811604a9479045c03a26b94822c6874a2a58aaa30889ea7bc9d82521945e27c87c204583c2223940a177842a063412b027943a11e860a06c8ba5045cf864048f7e00e81168cc812a51e444b2758c5a255443b5a4a04a5c8442b06c9439107c03a0b7c2de4c2412b23a8a4a04a8945104cb424fb440f23aa08d101d3ee0628155)) (q (ReplayFast.packedGroup 6 0x48a32e636404b1b5835100bce66398889e2258002391802e011806e1e8804a0379ebe76182be8e882ca2bb80620a6a1ea304837d037d4964fb926a523946a89189d635187fe4229c0a40489de01fde1e51e404b008804a01f9d862e68bbd01fc07e525404b0088ab22c59d2641489ee24a891e03d80ce012407f00a94824fb946a0c98141012cab226a8ada34c9fe289aa26e89482fe0be8276012807e1528cf68b184d210d406f318816e017cba26369b9a080926900bce622278896000879e1ea8c6205b802e01b80de01782be8e881ce04d848e12d40df05b80dd01bc90287a89de1098ae61239fc209b9cf5017c16e3189ffa7cf84b6017a3962e89c2900bce622278896008811201b9ebe2efa3a20cb802e16e81d9044c7aa05b8e6222780df12d949604892f501bc7aa05b8c621e7889e225800201b8cce52284b6017850e51a87fe4fb406f1ea816e318879e227889627b8902109805e2e8926a05398d9017c12205482164b387fe6354053523949651e906a520404f5c697125c189065c2400b4df87124e64003017800251c8002014804e225889e3988e66003802a01b930a01c879e1ea8ba2318978e496823e27aa4e2002801612d407334d816101bc00e2ac9f8e2399fbe12c81be1ea879e002d3ee2e88c6251aa3968ae9495000c0720008052013805e391800a396804601b87a657a8c62316881226b9efa32981fe0bc97f501bc0520028e5a01c80020178e4601b89ae5c696e6028d70a04e8dde31e895227081b101bc05e204400b01c82e20008052013805e3918e6a002806e7658332214896e82d80a2031d67259e40a31e995ea318a032316978e1a98a7d01bc06e0dd81f501bc7a657a8c62316978e1a98246062874e1ca911644494aa53c81527318d768d588460b6806e0a9400b014800201c8e6a0b8804e01787ae1ec800a26b82e600880a228c861e0f6815e12a86562e382d20db823a0d88e262ca89ea0d940a30b8863e1c896bd01cc00201780a201c800201780c64ec805e0008e4639680461e995ea0148aae2c49f0a0c08532096827e8e9971a5b097125c180de0548d5604440c70148072000805e1ec93b22ab8e5a0fa8e46011805e7c283023e7831214c907e21b86b21ae827e0b08dca8e980c6187860a85c95aa591971a5b08c7e6d0845e75440c70c0827e04680c6056804a08b812e152a27a773411b2d88b728fa8c1901cc05e00080a2002c002014805e3918211000c05239188962278e62399800e01183ea1ea800a0b8811a049819a31884b6003802a09887aa1e78016004800201c811d049cb622e18d2e007411b0028e4639880461ea879e014800e00a8e662278896013804604681260dd9541049c4b631882e20a48c5a5e386a649686ee08b8562122411b828872a0dd94fd002c0523918e62399800a2d089ae003802a2c380461e780774f593a24f7819e4f0400b3918e6201187aa0148896227879e318800e00a8e66049841205c89022aa89ea109823e08e8c5a046925a7cd807201d893e0798a7229b8f628c686fe1aa83e20029a566a781762849bb63319c9105ccc624c993d612d93a24f793b62fe815231688be1ff821e2739c5e71b84ce719412701488962278e4639880461e787aa003802a399812608f823a05c9f3607c807607188f64c993a24f793c20c78141071c23e01c804607c87aa318879e0a8a0562aea18210b8c1e07185222db8515049ce4626e8b2a27989ea04982a34c993d64ed93c28e68fee0e041270c0831209682a212d81260c697525cc974681b83810c6cb0e0c695265ba972a5c7831e08d431b3558b0e0c6906a54a96f21fb8152044c112757431b0e0973d0a9c2f25dc40a32d093b1014c0a22d0805201783f907dd5161cf94dd028c05e0149472014805e04540530138e463988e6601481f60118b4251280a252341f70148e66398889e225804e3918b421e787aa07d930a523949651a84b6441910a1d3872a351940a5179dc20c684f60ef943907dc052398889e225804e391836a07d82a50efc6be11841f71ea84b61d3879e0e392ce4a292f642e90c210a92b207d84610a9c7aa0148b4222784b6494816e3188c5a0a9436b0148b42399824b00192ed028c73e4c240530da80a22a68e66398804e39182e27ef853201481bf51281be52340a300a8e66398889e225804e39183be34d80460588ab27ef83020c4824a84380a251281bf1c4945d028d26652480a206f43bf398889e22587aa318836a1ea816e1e78ab27ef907e0c0831209f86b20b084b6122a18a04b81fa49a927a05492ca0e7e32e638436b0d486d600c435313193090cdd2ee0bac37a54e42af320833507ec1fa90f977507ec20607e82025d842a717c94c507fc1ae23c41bf06f8202081976d06fd8ae07f97c1037c0de54640870a585b1013c04e017947201380860178e460118e5a1eb81be0a9825f0978b1627f8352084425f5a293b209782310a9c7ae011825373a821106fc04e01781be) (ReplayFast.packedGroup 6 0x90a908e3df8fd2418947a03c940a1d08fa9016c71a04a403f00d801e00e83fd00dc062007c01251c80160048e46007804639680fa4ec968a1eb873e09783f9007c01600b8036007803e360801200080b2391951a39a82e626b96c25c2872a016810e2a68b167bc9d263e6970626e825a2fe8e7e8cc405b35282aa1ca8a9602c82620e882f65c18e8603c906e016401f00480164ec803600b951a03e8e465c680a25b987a657a8c5a00740a326b80a100fc0124ec403700580120fe401f1e9801231895ea26b9efa32981fe007970e0ed9649007c9ae0049efa07f8ca61e98e6a31895ea005803e0bb9a621ac86ba083801e00d402f00b838600b806300e80164c2402f0049472004846a005c02e00e80160048e461eb80623608e6a73a840501fc38a4fb406300580121eb802e00e800202c806203a80ee04b803a391944a525807e502947a1f9872e17d89ce300888e0a28f865208f968c294868e58a82244406300580121eb802e018819601fc03a51294964fb884a765818d018ce5a73a83b100bc02e00580121eb94723918046396825100bc01600487ae00b8d8239a9cea047402f0058012391947203e8045005c0120008e460058d8200b803a01880ea03b80ca0628c1e50080ee7cf9106442947a8e593ee273a3f271f406300b803a0058d8200480023918e6a49a85fe01893ee10c94862a180d22bb9d827af945e1ef871e35283c2223940a3e180f6404807d034c03a73a946a0af926a27585fe44291063608ab22cc84ca125940a8aa87462ff80d2038a1ea16794825ae9439034e39627b9bb20dc862d018c02e00e8012055402f0058d82004800200b80ea03b95a251c800203280ee7cf8012391810e03b80ea30791e647782125c1a3f28b6402f0049472004802e4b6806273a83c9018c01200b92da0058d822ac80021ec80da0af8432043814a27580422788b328408ae22bb9d827af8e2638a886218e99025919882178857262d851e62740430af92da47791e63608ab213284968aa95aa2ff85fa01080e206e859e5b0964618ba15e5e540435c1804222f98ed016d51256a402f0058d8204d401700080b2391811600e812e00583ea03a80d203b80ca04ea45e5259106521940a51e9e4617d8c022739d9e0a2825a5209dca279895a0689f39005c11600e812e004800239181260af8142766a45e5259106442926a2ef80621ac86a61ae85fe1ef802e00587a6212a42e1e084b6016862a0ad847e0b3948100bc2be2ac802d005c03a51a87be442910652582be21a945e7e988ca0d880165024143045803a04ec12e04dc01239a412f396948d049c11600e8579045c01200080b203e811604983ea03a80ee39aa45e5c691de56a97067918c0227388be2a09d9e244825a3e89dca3f18a72418877d049c01251c80fa00080da0af81261e98256212a42e5c6971647991de4b695ea016862a5919d9a17c814631f806263082b63294127004947203681162c380fa2ac80023918126766a45e5c696e647991de4b68bbe096806237783221ef814a0d28ec276c929e383970a3508519049c01203e8e69047c3ce4b6411703e8e6a01a971103ece5a5c540db0048115032c0ee0a1402f35989861bea15a41740170328c3d002e2b600240133998e620008e4600b800e00a8012011948e5258d46512a1e6785a38e4c24013398801652580161ea802e39883ea399889e22580025d48c6212d80da0048791036c0ea03b95ce307801a1ba40171ea879e00b800e00a8e620fa8e6622788960008e46005948e3518a86441946a12d8c62047930a01980f2036940a0668bfe1d3a2b24fb40672b39479005c7aa1e7802e003802a39883ea399889e225800202c8e4631884b603e811e004812e3088ae600587524e840172c3832210a8236005837654a9e8e535401701d9e8e4da401300381261ea84b600a8b0e1e789ae066801601d8066098801104bc172098a212048c376549411f03a80d203b8c1e236801a041cc5a1ba9c8622f95b103ecc6248696fe10a9662041806e06680d603e410703a80ee5718c1e0c5972901be0a24f5402f3988e4601b80465258e62391806e011802e399889e000944a06f926a523910a1ce873e502930a03d810651e93ee2a38bfa785a34e00a946a2c58bde1e8816e046cba225e84b5029c0a6509406f398806e525806e1ea8e6212d92f6318816e0ca41130e393dd01bc7aa227806e037c4b649a8c6205b8ba225e40a705b841e92798bd01bc7aa1e7802e39988963918c6205b806e12d8152092832a4b3925210aa32e1ca874e4ac92c64a2828e0bb984101bc7aa05b8c621e7889e225800212d806e0859ebe761a3a20b2832e01886b2024a18a122406f054837a4b387fe0e7405f12ca39263c402f3998e620008e4600b805e011806e1e880a601cc07200a40a727f80a62a68b16749905287a892a26a8ada89da26a197406f3988e460178046227806d017c7aa05b8c62227805e1ea816e318889e12d8152)))) (q (q (q (ReplayFast.packedGroup 6 0x3738dc61aa86ba04d81260b19ed676686fa127809a020843615d80f224d80e22cb8ae20404137021803a4ec808604d813b00e881104dc0063598aae0008dc61aa82d61be812a26ba07e14b934904ac08603bc03a0fe4087525808651c40a325488ee26f8ff63ec8969021c006000808602893e281f80ee049945e4fb948251e8e5290041277a18ae281f8aae75387f60b187de91b40ef021800210640a30b780062ab800202189ae81f8b362b88aee0288d660b5836229e81a619240a326b948251e945e394880d025d48251ea39631e80a1021c09649a949603b808600094724c2807e03ecd1a0ce9e862778a1e0738b168e580564a8943903bd496021800600080ed014c00201440ef51c930a520812617f8c7a2d2833a1ef817a6c781ee3558bf2753945d018c0624b6409751c8e5252540870ff9471019cdde51a40533469d862d0801f1ae9411001c0860148006003802a000a07e007806603b804602593e25d4972a5a8891a5cf40ef019805202180060038b1200a800281f801e1e787aa27c97524f5972a5bf84b64f888be0c88dde05481225cf40670218052001800e000a07e00780ee0b8975203e806503bc0520218006003802a000a07e007879e1ea80ee12d40fb26ba0a103bd72a03283225bf400700780064bb40db0c8811d021c01e036805101dca0e00e82620eb401f01d805200080ee03ea07e003802a2c4812a0218d1a4f889ba0078a865cc895222f88ee2fea0063e996aa31688a9021c12a01480ee03e800e00a800281f80765cc93de04d8d3602196a904dc79e1ea970204f8322032412b3928075048c9be18c8fb274040fb001a08a01d40ef01d805200e80ed032c8be0474077014804600080fa01d80ca1e787aa003802a81f84b65cc970222f832204793de12c8c628d2411f0988b9210240cb01d827a014407701480fa047800e2c4802a000a07e01187aa1e784b601d93e212c8c6204a88be8d2407712d800e2c4802a81f8c6201d89ae27981224ed8c5a2739ca901dc12a032807504ad6ea067971d048c2620489d5e0dd8ff25438ed60c8a109047c05200e8002047a1065c4411f014803a47791e603e80020478d1a084a3f22d0411f00e8a0e4ec82620fd89ae81f804d03ec002014804603e87aa05b827212d40fb014800600e92d9014c05252340674f580665d240a323b9031019d6a2099973e2419729014d49639280060148066000a10600a926a81f8129019c052001800249aa07e841944a51c947a52580a2521873688a40535238006000806649a949681f80fa4c28ab234693e226e8e4a01440fb003948681f947a39280cb3518acd019c066001926a03480a20624067000a106001800203280661e7949649a946a81f89ae2a79479032c002346833a1a48b41019c0a20018002032930a525926a351a07e0194007000a10600140c32ac80020ce82be840831100bcab20008b4a0ce82be20c824e0c2400700b80fa5238b1200a80062ac97524869222052811e5a8826a0de953a87880c25bf96de0c8829e7ae411f05281ea1e787aa5bf816e12d82ea044c0027a18aee2d2833a2a2889215981b5001c00600bc0fa00b802a044814a047804639296aa0cf831e0c89542878970104bc3220cf411f03e802e000811207a87aa05b84b60478c622b0837a2248b4a550411f03e811239287aa07a800205b814a045411303e802a525811234d944a3458e4a000811e04b9bde667820608097fa840991904bc002074873a714411f07a816e12d814e646411300081ea1ea816e12d814e392811503dcc5a7ca402f044802e0e380f5044c0f604480f62c48d4603e80461ea879e00084b60e393a213e936a0de932628e807503dd49639280fa00a8d4603e80f6512a1e64c240f700087aa03d41173188ba264440fb03a81165c680028418e4a03e81160479472052845a0f280020ce80562d0a10263e411f39280fa000811651c837a0d1951a3518b4a0ce87be05e9b1e5c24117000a106045803a5254117049800203e811600e833a2d0948602c817a00e947a24280d6073811d04ad47a7859449049c38a034411f00e914250e411700e94963518e4e00e800203e81ea0d181162d2833a1ef817a6c79481045c03a90480d103dc1ea03d40fb0f1839a0f540f72e8816e12d8c627e140f31fd8d660b186aa1be887208a40ef392971903ad48e036c03a5c540d7520803a5c240d3546803a4fb40cb0439485028c39651c409700b93d5018ce524bd405b3578aae0008dcd00fc7a204f40370009d6d00bce4a4f7400b34d937e892800a09a9a35007ce4a5d140175bc96f631e8465004c39a4c240030048002391802e007803a016801600f80364fb89ae52080625179d960b987ad018c03a44291062a58d4a018940a0f080961ef888a51e406344180d603c847a51e82ae50e405b007803a04b801700f801e00b8016000803a391930a52593ee26b9482018946a7659efa517805a50e40632708c7a00e87ce377915e) (ReplayFast.packedGroup 6 0x4fba39612ca4763428baa3f78f6a00b87a21ea806651a8e3e059944a0c9877618d945d00bc1ea05b8c6212d8ba200b40330b881ea0078031008c0020d180068418e420208056008804e81f801e2ab92524b9927a31e831e02392be02292c60ac880a1108ede4b392b21e886e2206816e12da32e05498e1020c056000a07e49a4057020837a00780020d18082001804e008814a8418e4281f8aae4c9952a033a47a31e808e22694ea02281d653f844254387a21b8816e12d8056316889263698e2607990a1b488060ea858e622408f91e86ba3708dc624d8f9d020cb1e00780060138002390a1067bf834626e802a2c193ee52089f2254818231e9f2e3f28fd23eda31212d87a2019946a0c98add008c002008a07e00786d5015c16e3188119008c00281f88b2007c0060138002007802201580924f74057013800202e8a3a020808e008801e841802a4f792f65cc966a2d280c2015814a22f85e222498b102ec08201387260014083008801e02093dd023c01e525408301380022d288320018092766833a841a48627780520934023007804e000802100bc14e63c4023841802a525838e0f4401f01380067bf8aee000a10600aa4862ab801e81f89ae829802e0208092008937e4ed93c24da826a92d4023008808d024e486221821a0ce408f4c291068fd408300b80060138002841802a7bf8aee770801e81f89ae8298082023804609882e20a587b61888ca602488be4a69a023309a4d024c0ba593408f019947a51794823b69439020c01e000804e001a48644b835e77e402f00789ae001804e7bf8aee829800281f9dc2841802a2c1a48626e879e1ea8082023930a00b84b5023e07e92181f2221833a52f8391020c08209884b6054808622f9d5e0328fea2b5914d021d6ca59384725ba40838418ba2025401f01380067bf8aee7708002841802a020801e021808e02492c64af92e2494826a757a1e23f787024b34093001804e000a10602382e20a5802a020826201180860079efe2bb9dc22ab92c64afa3923dd92ce1e89dfe05b813e113815260f408f021801e020804e0018002841802a92189ba1e787aa02392e2494a4761ae9d99023e10600aa3924b380da12d4087020804e0018aae000a10600a9efe2bb9dc2007808692189ee28e808e0528ae2024a1e22d2833a0af80560308a8a224899a26781ca29e8d6210f80ba22f98f662c855e61f40bb5a496ca15b96e9024c02a0a5936a4e6937e2018c7e09a84424e887a2207816e60e408f0e38081021c00601387aa05b8002841801e4a6879e0209efe2bb9dc292189ba12d814627b8a3a0e3802e2d28a8a04488928c8809100bd39a4e884724da401f001804e000a106007a486277802e0a5808624080827bf8aee770802a4b192be494826a3dd92ce1e886e205b84268cb8152610401f240804e1ea84260018c6205b80520218082921800249481528cb801d021c0060138002841808692189de00b829602089027bf8aee770802a052838e4e693c24df8c7a09a84424e887a21b8816e0908425021c04e001a48624080827bf8aee77089ba1e787aa014816e3188426051838e4e68c5a4e884721fc808e638408349a80062ab804e7bf8ae202e82be021a48600089ee0ce899a29e8d5a766825a2d287be22180b287880822bb9dc21b28a8a841802a26e947a51780fa512946a91d9d9e178863687c8cca6df40bb4c28006013800284180820219efe2bb9dc200a947a517944a02e870e0aa8bcd021d26a01380820018002841a486277802e7bf8aee77089ba02187a252080e205e818624540e34c2946a51794825128d561fc8c7a3d4913d021c04e001a4862778902020800205b87b61098c622e8912e77f881e0538ab604598e25028e06179990a85398bd020c04e0018002841802a1ea816e021929a3188ba251e88be72598f2020813d024c14e17398b1021c04e1ea816e2408426020800601387aa2e88c62014a486000930a007d8da0bb82f2610801e5dc40830539269013c08600e804e5c6406b27a8d19018cd2603880f1013c08600e8006000806a011804e01880820499e8634693e22c589ea050408304e83a5018c0620de8209013c08601a803a000968a02089ae81fa1065c4826a0134083021803a01a80461ee87ae0018002018814a0208d1a0ce82be7a1884a2c594a65c48092015845a59185e231f9bba14d98f5024c03a277905a88081ae093862e82e9846630826a17e9569020c38e0e9406b021803a0018002020810201a809204d93e281f8143546971200e89f22c797065b0970a2a08d560aca2c104dc0860208102024812b0a08209024c08600e80060008d1a2d2833a2d09d9a014a102024821a1ae86b227ba16637081ce129886a1e9878257a8c621224103021803a04093b103ccd2603c4103021813a021803a000812a26ba07e84193b200e971200e826201340f32ab80022c590821d58dc1038c00240d89aa2498dc1026c14a4b640830018aae0008d66)) (q (ReplayFast.packedGroup 6 0x8d09a00e80227a193e201a8d1a2c589ba04380d203a8046062403f001801200787ae00fa48204a403f004801e1eb800600080220b8828200e803d008de5600e80c606a803a283807608c401f010800600080220079e8601a8aea03a805a7e69fda1719d521ae9f9d007c02201080120018002007804e7f685c634886ba446803a0de9e8634690a642a8aea27b8c8a7e6401f008801200e80060079fda1ae9d9a546401f2ac82e2010801200e800600091d24b5951647583ba052801e7aa8d1a0ce84968578596590862e5afa10204c95a5008c0120178056010801200e80ea0089519010c0020048d8206a8062010801200e800201993e201a818a34689ba011ca8628380d6011970632d802d019c0420a08011018c012010805f0d3803a02d4043360801200081aa01080d2000841a000a07e26b801200e80d64ec95d25c14043034801200e800600080562d08d1a026803a2838041015c0ee004405300e80d683f9705013c03a22d403f0349cea4ec40335a4969a2fe8445004c04e00c800e0048006064800200f8aae3578afa7e68e4220d89e61719fda3738d3a35c83e500fc00e00aa07e00f93e2512947a5238d162fe8446520403f003807100cc04e004800606480021eb80323579f9a31b80522ab80564c29e864f8806a2c59eda00f40570e19471014c0121eb8002001909a4fb403342680324fb404f49a80060138056014805e004819289880025238aae3578afa7e6889220da10639085c67f68dce34ea2ae35c85562dd8ca20d1945e512946a50ea39618d85e26de405f1e89d8e509405749a80120018192014a2628248002015945e017946a4fb8f5605f818250e8a4e520405f0049449015c05201387a212d405300487ae49a8002001909a01f9471013c01213b87b6001804e824805213b816e00088221b89cf27638ba2499a49e4fa844a02998e20778356607405313b80121ed804e13b816e49a800613b8ba21b88012064a2620538d8206f98d9013c4ee00487b9011d71211697065c28b0a8ed402f22f8a8223b80bd004c002841800600ba07e004a2f60168e422ba8bf22799f9a31b803f521947a5208a8223b9faa7a99e95004c002841801200a8b0a1ea8ba2318802e81f8006523947a8e58a862738bfa005a3365204017273a09a2798aea0059c8235c81e1004c02e004803351c8416523402f00b87aa0008032004800605aa41e12d8ba2318816e51a926a037945e05388921fb98e100cc79e00bd4729048011005cbfa273a352551401300580124fb80230008e42279a07e2ab80060168d5e8bd8aea38c89da35c8ae2824909a7aa801e1ec80aa3378ca22d58c1a18783da11d401300593ee00180227518011008c052004c006824926a0049471005c00200180164fba07e824801e51c89ae523943a51e809e52040174fb800682494720018002005401f218835a1008b35005deaa426926a51a948e5178e561f0871e35285fe2238f7e3e18fc64049e1e51e83467c094820d6848650e4007000800601380160088e42841802a00b801e011803227996aa1839745007c02e0138006000a10600a802239089ba005801e1ea803227995420dd88be2a0974612d93de054803d00bc002005802e00cc022005801e02b954100be07e5cc4023525801700b804e0018002841802a01780160dd831e39089ba015804600c8aae00889e6018813e1e880665a693c25bc826a0228dde1ff9d5e5b484823f7406731e81c20d0826a924406322f815231689723ec8fba3f18fe64189d5e09a969900fcdee91d402349492be022826a4b19d5e3f78ff23da8ed67aea10a00f92cd005c0020018e42008802e00c8056013a10600a805e0c792e227989ba2ab971e5a4895231e826a01884261e880160dd84424ed808a5b240632c481528428c5a3b3405f0138006000a10600a8e4200b80560118022007952601789e653a860e54a405f007803249e405700c802e008800601380021e787aa018802a27c8e4226e80560c780660dd805e27988be27c8b1212d8152020a47634280f5020d3c202093a1017c02e0138006018805600880321ea837605b8c6249484b6054a32e01740833778121019c31e39089ba2c4842605492e22798b1e5c796ea31689523778975015c0020018e4226e804e018802a00887aa00c802e0079526015932612da476316815212f405722f840a3f78fc649e89e6418952900cc02e0de8032274802e05281ea008801e001804e2ab8002841802a22f838e01580464c994ea91d808a34294fe7ca8c5a32d84b611087a25434057001804e00087aa4a68c6205b98f263e8c5a04f403300b837a008801e549402f008801e001804e000802e00c947a7bf8b06841802a39089ba49a930a4fb89e60499482025945e2e88d560ac86220e0403300c8002001804e008802e7bf8b06841802a39089ba49a89e6520809631e8ba283f87aa099944900cc02251e402f00c804e0018002841802a39089ba008801e51e930a) (ReplayFast.packedGroup 5 0x34e8b7632889de754899e27988928989d8e1ed89da8248016042853e07e86d9005c02603f83f28ba400f000800a2ab8006276801e76380121ea805a00d9e9a2fc8b1200a8d0a1ad86ba0059e8634692420c08aea0fb89ba05b80b27e6889220d9bea0034017002801e2ab80067a686ba004803600a87aa00089da824801605b84b60548c5a61082621314017002801e2ab80067a686b634285c6004803600a8b120168bf21ea9d8e357800281f9efe39083ee0c38ae22ba89ba224882e7e69d526fa810a02c8222003c48a9018425002c01e0048022003802a000a07e0018016002801a4f88d1a00e89ba5a8972a5cf85be571401b002801e0018012824806d002c002007802281f8006002803a30793e20048016064a2620038d3600aa092006802e18887a200c803e914403300c9cb66f1826a79d8cc21198fde1a78fc65b49faa5b2403f3459f167f1969235282b20e0402f0008d1a26e8006007803a4f8800e00aa07e1ed8c6212d9cf20108c5a1ba8c6e72b95ba00b95b1002c006004801e0088016064a2620038d3600aa0920a5800a16ca08100ec30e21940170078012008800e00a800281f8006824879e1ea801600f8d1a90789ba12c830e219803a5bf966211c96dd00fd35a16993d604783760c1403b307813e1098fae7a84017000801e008a07e00180121e787aa005830e2198c1e00384b234689ba9078c6200a84b600f801a0898105005cc6212d8152003802a81fa092316803a005950e4c980e6036401781f80468e6831e2c88c5a003802a2a189f22c4a07e22f80ca00593c24e68d4a02840470dd93b500ee07e20ba2622288aea1898b3a0068c1e0899905008c006007801200892ee82482e9008c01e0008022841803a001a41e004802a01187a201292be4b3869e4b1404b00787a2001a092004814a0de94ea04b950d011c03a007800200880061ed882222880430018002007a24235a9cf2208a41e7a18aee2baa1067bd889a72f858a1e6403b00780220008ab22cf89ba001a41e7a18aea004a10600a879e1ea8c6205b803a2778a4e12c84b600fc15231698f222f808500ec0120078006824833600780221ea80022ac8b3e27b8902109801205b8c620548c5a64498da3658d8e641990e24d9e61008c01e00480068248049007c012001801e06480021eb9e5600f909a0089f9a1dc8c6e0109e864f8806a2c5803a5a2971209a8051010cafa1ef803a082831e0dd93864d882b23b78e4227993a5))) (q (ReplayFast.packedGroup 2 0x8419efe3909fda37385c62c4802a2b889ba342a2ae2fc8d7234e8b7632889e627789967548a7a005801a0c080b20fca406008837a4b8402353894ca49d85e219f401b0aea2620be807a04240170028aae007800200180120038afa7bf8ae23578e420649f9a3738d7220da1067f685c6) (ReplayFast.packedGroup 1 0x780060029d8e3578aae8248012000800e0648afa8989f9a2248836))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  intro h16 h38 h56 h62 h78 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26144 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 42 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z954,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z954,Z954⟩,⟨Z1589,(zp false [5,6,17] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u56 Z2647 56),(zp false [24,53,54] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z190,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z190,Z190⟩,⟨Z1102,(zp true [14,26,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1837,(zp false [5,39,54] [] 0 0 (by decide)),Z1837,Z1837⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1222,(zp true [21,38,62] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,23,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1412,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1412,Z1412⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [17,54,63] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 55 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z989,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1610,(zp false [5,9,53] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z247,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z247,Z247⟩,⟨(R u94 Z1139 94),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1886,(zp false [6,17,24] [] 0 0 (by decide)),Z1886,Z1886⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,11,21] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1279,(zp true [22,31,59] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,30,54] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z676,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z676,Z676⟩,⟨Z1430,(zp true [38,59,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,30,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 6 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1005,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1005,Z1005⟩,⟨(R u16 Z1631 16),(zp false [5,18,39] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u56 Z2797 56),(zp false [33,39,53] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z309,(R (R (zp true [22,61] [32] 0 0 (by decide)) u62 62) u126 126),Z309,Z309⟩,⟨Z1173,(zp true [19,26,41] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2017,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),Z2017,Z2017⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z500,(zp true [7,19,25] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1316,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1316,Z1316⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u16 Z782 16),(zp true [11,25,62] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u94 Z1494 94),(zp false [3,9,20] [] 0 0 (by decide)),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨bk113.1.2.1.1.2.2,(zp false [23,24,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z172,Z172⟩,⟨Z1044,(zp true [14,22,26] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u38 Z1743 38),(zp false [5,23,54] [] 0 0 (by decide)),(R u38 Z1743 38),(R u38 Z1743 38)⟩,(R u56 (zu 55 0 [54,63,23] (by decide)) 56)⟩,⟨⟨Z341,(zp true [28,41] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1198,(zp true [19,41,62] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨(R u56 (R u38 Z2052 38) 56),(zp false [9,17,57] [] 0 0 (by decide)),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,26,28] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1357 u92 92),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk45.1.2.2.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨Z894,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z894,Z894⟩,⟨Z1573,(zp false [3,23,30] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.1.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 37 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 44 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z960,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1593,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z1593,Z1593⟩,⟨(R Z2675 u120 120),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [14,31] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1111,(zp true [14,28,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1863,(zp false [5,53,63] [] 0 0 (by decide)),Z1863,Z1863⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z383,(zp true [41,62] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1233,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1233,Z1233⟩,⟨Z2175,(zp false [9,23,57] [] 0 0 (by decide)),Z2175,Z2175⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [11,14,25] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1417,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1417,Z1417⟩,⟨(R u45 (R u38 Z2338 38) 45),(zp false [18,23,51] [] 0 0 (by decide)),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z993,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1614,(zp false [5,17,20] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u56 (R u38 Z2737 38) 56),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R u56 (R u38 Z2737 38) 56),(R u56 (R u38 Z2737 38) 56)⟩⟩,⟨⟨(R u38 Z267 38),(zp true [22,28] [16] 1 0 (by decide)),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1149,(zp true [19,22,28] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u45 (R u38 Z1892 38) 45),(zp false [6,17,53] [] 0 0 (by decide)),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,bk43.2.2.2.2.2.2⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1292,(zp true [22,38,41] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,33,63] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩,⟨⟨(R u16 Z729 16),(zp true [11,21,59] [] 0 0 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1434,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1434,Z1434⟩,⟨bk113.1.1.1.2.1,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1009,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨(R u94 Z1653 94),(zp false [5,18,63] [] 0 0 (by decide)),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨Z2831,(zp false [33,53,54] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z320,(zp true [25,26] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1182,(zp true [19,28,41] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z2022,(zp false [6,30,54] [] 0 0 (by decide)),Z2022,Z2022⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [7,21,22] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1323,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1323,Z1323⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R u16 Z789 16),(zp true [11,26,41] [] 0 0 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u94 Z1500 94),(zp false [3,17,18] [] 0 0 (by decide)),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨bk49.1.2.2.2.1,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [11,26] [32] 0 1 (by decide)),Z178,Z178⟩,⟨Z1071,(zp true [14,22,59] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1777,(zp false [5,24,63] [] 0 0 (by decide)),Z1777,Z1777⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩,⟨⟨Z347,(zp true [31,59] [16] 1 0 (by decide)),Z347,Z347⟩,⟨(R u56 Z1205 56),(zp true [21,22,38] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u38 Z2062 38),(zp false [9,18,30] [] 0 0 (by decide)),(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,28,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1365,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1365,Z1365⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨Z907,(zp true [11,41,62] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1577,(zp false [3,23,54] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.2.1.2.1.2.2,(zp false [23,53,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 48 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z970,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1602,(zp false [5,6,54] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R Z2680 u120 120),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u94 Z1126 94),(zp true [14,35,59] [] 0 0 (by decide)),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1873,(zp false [6,9,18] [] 0 0 (by decide)),Z1873,Z1873⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z392,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z392,Z392⟩,⟨Z1241,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1241,Z1241⟩,⟨Z2202,(zp false [9,24,57] [] 0 0 (by decide)),Z2202,Z2202⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [11,14,59] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1421,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1421,Z1421⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 8 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z997,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨Z1618,(zp false [5,17,30] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(zp false [30,33,54] [] 0 0 (by decide)),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [22,38] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1156,(zp true [19,22,62] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R u38 Z1950 38),(zp false [6,18,54] [] 0 0 (by decide)),(R u38 Z1950 38),(R u38 Z1950 38)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z472,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨Z1304,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1304,Z1304⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,53,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [11,22,31] [] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1477,(zp false [3,5,6] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,28] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1031,(zp true [14,19,26] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R (R Z1676 u80 80) u92 92),(zp false [5,20,53] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R Z2836 u120 120),(zp false [39,53,54] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z330,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z330,Z330⟩,⟨Z1188,(zp true [19,31,35] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2038,(zp false [9,17,18] [] 0 0 (by decide)),Z2038,Z2038⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z512,(zp true [7,21,59] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u94 Z1338 94),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨bk107.2.1.2.2.1.1,(zp false [17,23,24] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 6 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u94 Z1547 94),(zp false [3,18,24] [] 0 0 (by decide)),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨bk113.1.2.2.1.1,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨Z182,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z182,Z182⟩,⟨Z1091,(zp true [14,25,35] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1781,(zp false [5,30,53] [] 0 0 (by decide)),Z1781,Z1781⟩,(R u56 (zl 55 0 [54,53,51,63,39] (by decide)) 56)⟩,⟨⟨Z351,(R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u126 126),Z351,Z351⟩,⟨(R u56 Z1211 56),(zp true [21,28,59] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2082,(zp false [9,18,63] [] 0 0 (by decide)),Z2082,Z2082⟩,bk45.2.2.1.2.2.2⟩,⟨⟨Z565,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z565,Z565⟩,⟨Z1383,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1383,Z1383⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨Z929,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1581,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),Z1581,Z1581⟩,⟨bk113.2.1.1.2.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 52 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z984,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨Z1606,(zp false [5,9,23] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [19,41] [16] 1 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u94 Z1132 94),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1880,(zp false [6,9,51] [] 0 0 (by decide)),Z1880,Z1880⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨(R Z401 u80 80),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1254,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨Z2206,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2206,Z2206⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,19,26] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1425,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1425,Z1425⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1001,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1001,Z1001⟩,⟨Z1622,(zp false [5,18,24] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨(R u56 Z2790 56),(zp false [30,53,54] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [22,59] [16] 1 0 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1161,(zp true [19,25,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u38 Z1966 38),(zp false [6,23,30] [] 0 0 (by decide)),(R u38 Z1966 38),(R u38 Z1966 38)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z488,(zp true [7,14,26] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1309,(zp true [25,26,31] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,54,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [11,25,26] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1488 u30 30),(zp false [3,5,53] [] 0 0 (by decide)),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk113.1.1.2.1.1,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,59] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R Z1039 u92 92),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,23,33] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u56 Z2841 56),(zp false [51,54,63] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z334,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z334,Z334⟩,⟨Z1193,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1193,Z1193⟩,⟨(R Z2047 u111 111),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u94 Z1350 94),(zp true [26,28,59] [] 0 0 (by decide)),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [17,23,53] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zb 9 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u126 126),(zp false [3,18,57] [] 0 0 (by decide)),(R (R u94 (R Z1569 u78 78) 94) u126 126),(R (R u94 (R Z1569 u78 78) 94) u126 126)⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,33,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z186,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z186,Z186⟩,⟨Z1096,(zp true [14,26,31] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1807,(zp false [5,33,53] [] 0 0 (by decide)),Z1807,Z1807⟩,bk49.2.2.2.1.1⟩,⟨⟨Z356,(zp true [35,59] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R u56 Z1217 56),(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,20,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u16 Z582 16),(zp true [7,59,62] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1408 u92 92),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 17 2 (by decide))⟩,⟨⟨Z933,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z933,Z933⟩,⟨Z1585,(zp false [3,30,54] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨Z2628,(zp false [24,30,53] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 42 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z957,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z1590,(zp false [5,6,18] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨Z2648,(zp false [24,54,63] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z191,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z191,Z191⟩,⟨Z1105,(zp true [14,28,41] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1858,(zp false [5,51,53] [] 0 0 (by decide)),Z1858,Z1858⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1229,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1229,Z1229⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,23,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1414,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1414,Z1414⟩,⟨Z2329,(zp false [18,23,24] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 9 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z990,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1611,(zp false [5,9,54] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z261,(zp true [22,25] [16] 1 0 (by decide)),Z261,Z261⟩,⟨(R u94 Z1141 94),(zp true [19,21,59] [] 0 0 (by decide)),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1888,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),Z1888,Z1888⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk1.2.2.2.1.2.1,(zp true [7,11,22] [] 0 0 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1281,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1281,Z1281⟩,⟨bk43.1.2.2.1.2.2,(zp false [9,30,57] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u16 Z682 16),(zp true [11,19,62] [] 0 0 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1431,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1431,Z1431⟩,⟨bk49.1.1.2.1.2.2,(zp false [18,53,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 62 1 (by decide)),Z87,Z87⟩,⟨Z1006,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1006,Z1006⟩,⟨(R u16 Z1633 16),(zp false [5,18,51] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2807,(zp false [33,51,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z310,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),Z310,Z310⟩,⟨Z1177,(zp true [19,26,59] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z2018,(zp false [6,24,53] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 59 0 [58,57,27] (by decide))⟩,⟨⟨Z501,(zp true [7,19,35] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1317,(zp true [25,31,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u16 Z783 16),(zp true [11,26,31] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u94 Z1495 94),(zp false [3,9,23] [] 0 0 (by decide)),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨bk113.1.2.1.1.2.1,(zp false [23,24,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨Z173,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z173,Z173⟩,⟨Z1056,(zp true [14,22,28] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨(R u38 Z1744 38),(zp false [5,23,63] [] 0 0 (by decide)),(R u38 Z1744 38),(R u38 Z1744 38)⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨Z343,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z343,Z343⟩,⟨Z1199,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1199,Z1199⟩,⟨(R u56 Z2055 56),(zp false [9,17,63] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1360,(zp true [26,31,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk45.2.1.1.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 13 1 (by decide))⟩,⟨⟨Z904,(zp true [11,38,62] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1574,(zp false [3,23,33] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2574,(zp false [23,51,57] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 44 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z962,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z1599,(zp false [5,6,30] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R Z2676 u120 120),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1114,(zp true [14,31,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1867,(zp false [5,54,63] [] 0 0 (by decide)),Z1867,Z1867⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z385,(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),Z385,Z385⟩,⟨Z1235,(zp true [22,25,26] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨Z2176,(zp false [9,23,63] [] 0 0 (by decide)),Z2176,Z2176⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11,14,26] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1418,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1418,Z1418⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [18,23,53] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,(zb 21 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 59 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z994,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨Z1615,(zp false [5,17,23] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R u56 (R u38 Z2746 38) 56),(zp false [30,33,39] [] 0 0 (by decide)),(R u56 (R u38 Z2746 38) 56),(R u56 (R u38 Z2746 38) 56)⟩⟩,⟨⟨Z268,(zp true [22,28] [32] 0 1 (by decide)),Z268,Z268⟩,⟨Z1153,(zp true [19,22,38] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk45.1.2.1.1.2.1,(zp false [6,17,63] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z455,(zp true [7,11,62] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1293,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1293,Z1293⟩,⟨(R u43 Z2225 43),(zp false [9,39,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u56 (zu 63 0 [59,55,31] (by decide)) 56)⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1435,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),Z1435,Z1435⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 62 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1018,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1018,Z1018⟩,⟨(R u94 Z1655 94),(zp false [5,20,23] [] 0 0 (by decide)),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨Z2833,(zp false [33,53,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z321,(zp true [25,59] [16] 1 0 (by decide)),Z321,Z321⟩,⟨Z1184,(zp true [19,28,59] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2028,(zp false [6,53,54] [] 0 0 (by decide)),Z2028,Z2028⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨(R Z508 u78 78),(zp true [7,21,25] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1327,(zp true [25,38,59] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk43.2.2.1.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 5 3 (by decide))⟩,⟨⟨(R u16 Z791 16),(zp true [11,26,59] [] 0 0 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u94 Z1501 94),(zp false [3,17,23] [] 0 0 (by decide)),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z179,(zp true [11,28] [32] 0 1 (by decide)),Z179,Z179⟩,⟨Z1083,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1083,Z1083⟩,⟨(R Z1778 u102 102),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u56 (zu 55 0 [53,63,23] (by decide)) 56)⟩,⟨⟨Z348,(zp true [31,59] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1206,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1206,Z1206⟩,⟨(R u56 (R u38 Z2065 38) 56),(zp false [9,18,51] [] 0 0 (by decide)),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,31,59] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1371,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1371,Z1371⟩,⟨bk45.1.2.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨Z908,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z908,Z908⟩,⟨Z1578,(zp false [3,23,57] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.2.1.2.2.1,(zp false [23,54,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 48 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z971,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1603,(zp false [5,6,63] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨Z2705,(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),Z2705,Z2705⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [14,61] [32] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1127,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1127,Z1127⟩,⟨Z1875,(zp false [6,9,23] [] 0 0 (by decide)),Z1875,Z1875⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z395,(zp true [59,62] [16] 1 0 (by decide)),Z395,Z395⟩,⟨Z1244,(zp true [22,26,28] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2203,(zp false [9,24,63] [] 0 0 (by decide)),Z2203,Z2203⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1422,(zp true [35,41,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨(R u112 Z2475 112),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R u112 Z2475 112),(R u112 Z2475 112)⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 59 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z998,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z1619,(zp false [5,17,53] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨(R (R Z2785 u102 102) u126 126),(zp false [30,39,53] [] 0 0 (by decide)),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [22,38] [32] 0 1 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1157,(zp true [19,25,26] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R u38 Z1962 38),(zp false [6,18,63] [] 0 0 (by decide)),(R u38 Z1962 38),(R u38 Z1962 38)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z475,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨Z1305,(zp true [22,59,62] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u112 (zu 63 1 [59,47,31] (by decide)) 112)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [11,22,41] [] 0 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1483,(zp false [3,5,23] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,31] [16] 1 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1034,(zp true [14,19,28] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,23,24] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2837 u120 120),(zp false [39,53,57] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z331,(zp true [26,41] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1189,(zp true [19,31,59] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2041,(zp false [9,17,20] [] 0 0 (by decide)),Z2041,Z2041⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u94 Z1339 94),(zp true [25,59,62] [] 0 0 (by decide)),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨bk107.2.1.2.1.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 6 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,31,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u94 Z1550 94),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨Z183,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z183,Z183⟩,⟨Z1093,(zp true [14,25,59] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R Z1782 u102 102),(zp false [5,30,54] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u56 (zl 55 0 [54,53,63,39,23] (by decide)) 56)⟩,⟨⟨Z352,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z352,Z352⟩,⟨Z1213,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1213,Z1213⟩,⟨(R u112 Z2084 112),(zp false [9,20,23] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,bk45.2.2.1.2.2.1⟩,⟨⟨Z573,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z573,Z573⟩,⟨Z1385,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1385,Z1385⟩,⟨bk109.1.2.2.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 15 3 (by decide))⟩,⟨⟨Z930,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z930,Z930⟩,⟨Z1582,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z1582,Z1582⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z985,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨Z1607,(zp false [5,9,24] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.2.2.1.1.1,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [19,41] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u94 Z1135 94),(zp true [14,41,62] [] 0 0 (by decide)),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1882,(zp false [6,9,63] [] 0 0 (by decide)),Z1882,Z1882⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z403 u80 80),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1255,(zp true [22,28,59] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,19,28] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1426,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1426,Z1426⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1002,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z1623,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z1623,Z1623⟩,⟨(R u56 Z2793 56),(zp false [30,53,57] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [22,59] [32] 0 1 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1166,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1166,Z1166⟩,⟨(R u38 Z1967 38),(zp false [6,23,53] [] 0 0 (by decide)),(R u38 Z1967 38),(R u38 Z1967 38)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z489,(zp true [7,14,35] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1310,(zp true [25,26,41] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,57,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u16 Z778 16),(zp true [11,25,31] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1489 u30 30),(zp false [3,6,23] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.2.1.1.1,(zp false [23,24,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z156,(R (R (zp true [7,61] [16] 0 0 (by decide)) u62 62) u126 126),Z156,Z156⟩,⟨(R Z1040 u92 92),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,23,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u56 Z2842 56),(zp false [51,57,63] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z335,(zp true [26,62] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1195,(zp true [19,38,41] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R Z2048 u111 111),(zp false [9,17,30] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,25,26] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u94 Z1351 94),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,23,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨bk113.1.2.2.2.1,(zp false [23,33,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z187,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z187,Z187⟩,⟨Z1098,(zp true [14,26,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk107.1.1.2.1.2.2,(zp false [5,33,54] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 Z1219 56),(zp true [21,35,62] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [9,23,24] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z589,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z589,Z589⟩,⟨(R Z1409 u92 92),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨Z934,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z934,Z934⟩,⟨Z1586,(zp false [3,53,54] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u56 Z2633 56),(zp false [24,30,54] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩,(zb 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 44 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z958,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z958,Z958⟩,⟨Z1591,(zp false [5,6,23] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2669,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z192,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z192,Z192⟩,⟨Z1107,(zp true [14,28,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1859,(zp false [5,53,54] [] 0 0 (by decide)),Z1859,Z1859⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z376,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z376,Z376⟩,⟨Z1230,(zp true [21,41,62] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,23,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1415,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1415,Z1415⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 55 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z991,Z991⟩,⟨Z1612,(zp false [5,9,63] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u38 Z262 38),(zp true [22,25] [32] 0 1 (by decide)),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1144,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1144,Z1144⟩,⟨Z1889,(zp false [6,17,30] [] 0 0 (by decide)),Z1889,Z1889⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,11,25] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1283,(zp true [22,31,62] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨bk43.1.2.1.2.2.2,(zp false [9,30,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u56 (zu 63 0 [62,59,55] (by decide)) 56)⟩,⟨⟨(R Z696 u30 30),(zp true [11,21,26] [] 0 0 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1432,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1432,Z1432⟩,⟨bk49.1.1.2.1.1,(zp false [18,53,63] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 62 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1007,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨(R u16 Z1642 16),(zp false [5,18,53] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2827,(zp false [33,51,54] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z315,(zp true [22,62] [16] 1 0 (by decide)),Z315,Z315⟩,⟨Z1178,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1178,Z1178⟩,⟨Z2020,(zp false [6,24,54] [] 0 0 (by decide)),Z2020,Z2020⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨Z505,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z505,Z505⟩,⟨Z1321,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1321,Z1321⟩,⟨bk43.2.1.2.1.1,(zp false [17,18,54] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 5 0 (by decide))⟩,⟨⟨(R u16 Z785 16),(zp true [11,26,35] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u94 Z1496 94),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u113 Z2521 113),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [11,25] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1065,(zp true [14,22,35] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1755,(zp false [5,24,53] [] 0 0 (by decide)),Z1755,Z1755⟩,(R u56 (zu 55 0 [53,51,63] (by decide)) 56)⟩,⟨⟨Z344,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z344,Z344⟩,⟨Z1201,(zp true [19,59,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u56 Z2059 56),(zp false [9,18,23] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,26,62] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1361,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1361,Z1361⟩,⟨bk45.1.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 13 2 (by decide))⟩,⟨⟨Z905,(zp true [11,41,59] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1575,(zp false [3,23,51] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,53,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z967,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z967,Z967⟩,⟨Z1600,(zp false [5,6,51] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R Z2677 u120 120),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1119 u30 30),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1869,(zp false [5,57,63] [] 0 0 (by decide)),Z1869,Z1869⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z386,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),Z386,Z386⟩,⟨Z1238,(zp true [22,25,28] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2177,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2177,Z2177⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z618,(zp true [11,14,35] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1419,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [18,23,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 21 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 59 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z995,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1616,(zp false [5,17,24] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R u56 (R u38 Z2750 38) 56),(zp false [30,33,51] [] 0 0 (by decide)),(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z276,(zp true [22,35] [16] 1 0 (by decide)),Z276,Z276⟩,⟨Z1154,(zp true [19,22,59] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z459,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1301,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1301,Z1301⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,39,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u112 (zu 63 1 [62,59,47] (by decide)) 112)⟩,⟨⟨Z750,(zp true [11,21,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1437,(R (zp false [17,27] [40] 0 0 (by decide)) u92 92),Z1437,Z1437⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1019,(zp true [14,19,22] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1660,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z1660,Z1660⟩,⟨(R Z2834 u120 120),(zp false [33,54,63] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z328,(zp true [25,59] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1186,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1186,Z1186⟩,⟨Z2029,(zp false [6,54,63] [] 0 0 (by decide)),Z2029,Z2029⟩,(zu 59 0 [63,43,27] (by decide))⟩,⟨⟨(R Z510 u78 78),(zp true [7,21,26] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1328 u30 30),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [17,20,53] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(zb 5 4 (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1518,(zp false [3,17,51] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨Z180,(zp true [11,31] [32] 0 1 (by decide)),Z180,Z180⟩,⟨Z1089,(zp true [14,25,26] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨(R Z1779 u102 102),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u56 (zu 55 0 [53,39,23] (by decide)) 56)⟩,⟨⟨Z349,(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u126 126),Z349,Z349⟩,⟨(R u56 Z1208 56),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2068 56),(zp false [9,18,53] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,bk45.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1381,(zp true [26,41,62] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨Z920,(zp true [11,59,62] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1579,(zp false [3,23,63] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.2.1.2.1.2.1,(zp false [23,54,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 48 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z979,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z979,Z979⟩,⟨Z1604,(zp false [5,9,17] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.2.2.1.2.1,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u94 Z1129 94),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1876,(zp false [6,9,24] [] 0 0 (by decide)),Z1876,Z1876⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z398,(zp true [59,62] [32] 0 1 (by decide)),Z398,Z398⟩,⟨(R Z1251 u120 120),(zp true [22,26,41] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2204,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2204,Z2204⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,19,22] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1423,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1423,Z1423⟩,⟨(R u112 Z2478 112),(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 59 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z999,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z999,Z999⟩,⟨Z1620,(zp false [5,17,54] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(zp false [30,39,54] [] 0 0 (by decide)),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z296 u102 102),(zp true [22,41] [16] 1 0 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1158,(zp true [19,25,31] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R u38 Z1964 38),(zp false [6,23,24] [] 0 0 (by decide)),(R u38 Z1964 38),(R u38 Z1964 38)⟩,bk107.2.2.2.1.1⟩,⟨⟨Z478,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z478,Z478⟩,⟨Z1306,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1306,Z1306⟩,⟨bk107.1.2.2.1.1,(zp false [9,53,63] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u126 126)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1484,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z1484,Z1484⟩,⟨bk113.1.1.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [7,31] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1036 u92 92),(zp true [14,19,31] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R Z2838 u120 120),(zp false [39,53,63] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z332,(zp true [26,41] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1190,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1190,Z1190⟩,⟨(R Z2043 u111 111),(zp false [9,17,23] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,21,62] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u94 Z1340 94),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [17,23,30] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(zb 7 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,31,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u94 Z1556 94),(zp false [3,18,33] [] 0 0 (by decide)),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨bk113.1.2.1.2.2.2,(zp false [23,30,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z184,(zp true [11,62] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1094,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1094,Z1094⟩,⟨Z1784,(zp false [5,33,39] [] 0 0 (by decide)),Z1784,Z1784⟩,(R u56 (zl 55 0 [54,51,63,39,23] (by decide)) 56)⟩,⟨⟨Z353,(zp true [31,62] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u56 Z1214 56),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u112 Z2093 112),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u112 Z2093 112),(R u112 Z2093 112)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1403,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1403,Z1403⟩,⟨bk109.2.1.1.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 17 0 (by decide))⟩,⟨⟨Z931,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z931,Z931⟩,⟨Z1583,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z1583,Z1583⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 55 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z986,(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z986,Z986⟩,⟨Z1608,(zp false [5,9,30] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.2.2.2.1.1,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u94 Z1136 94),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1884,(zp false [6,17,18] [] 0 0 (by decide)),Z1884,Z1884⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z404 u80 80),(zp true [7,11,14] [] 0 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1260,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1260,Z1260⟩,⟨bk43.2.1.1.1.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,19,31] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1428,(zp true [38,41,62] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 7 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1003,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1003,Z1003⟩,⟨Z1624,(zp false [5,18,30] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨(R u56 Z2795 56),(zp false [30,57,63] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z300,(R (R (zp true [22,61] [16] 0 0 (by decide)) u62 62) u126 126),Z300,Z300⟩,⟨Z1167,(zp true [19,26,28] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u38 Z1969 38),(zp false [6,23,57] [] 0 0 (by decide)),(R u38 Z1969 38),(R u38 Z1969 38)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z495,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z495,Z495⟩,⟨Z1311,(zp true [25,26,59] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [17,18,23] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u16 Z779 16),(zp true [11,25,59] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1490 u30 30),(zp false [3,6,63] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.1.2.2.2.2,(zp false [23,24,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 30 3 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z159,Z159⟩,⟨(R Z1041 u92 92),(zp true [14,21,59] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1731,(zp false [5,23,51] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u56 Z2844 56),(zp false [53,54,63] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z336,(zp true [28,31] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1196,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1196,Z1196⟩,⟨Z2049,(zp false [9,17,53] [] 0 0 (by decide)),Z2049,Z2049⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,25,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u94 Z1352 94),(zp true [26,28,62] [] 0 0 (by decide)),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,35,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u126 126),(zp false [3,23,24] [] 0 0 (by decide)),(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (R u94 (R Z1571 u78 78) 94) u126 126)⟩,⟨bk113.2.1.1.1.1,(zp false [23,33,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨Z188,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z188,Z188⟩,⟨Z1099,(zp true [14,26,59] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,33,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1220 56),(zp true [21,38,59] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk109.2.2.1.2.1⟩,⟨⟨Z593,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z593,Z593⟩,⟨(R Z1410 u92 92),(zp true [28,41,62] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.1.1.2,(zp false [17,53,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 17 4 (by decide))⟩,⟨⟨Z936,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1587,(zp false [3,57,63] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u56 Z2645 56),(zp false [24,30,63] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 44 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1592,(zp false [5,6,24] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2674,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z193,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z193,Z193⟩,⟨Z1108,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1862,(zp false [5,53,57] [] 0 0 (by decide)),Z1862,Z1862⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨Z380,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z380,Z380⟩,⟨Z1232,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1232,Z1232⟩,⟨Z2155,(zp false [9,23,54] [] 0 0 (by decide)),Z2155,Z2155⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z615 u92 92),(zp true [11,14,21] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,(zp true [31,38,62] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk45.2.1.2.1.2.2,(zp false [18,23,33] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 57 3 (by decide)),Z35,Z35⟩,⟨Z992,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1613,(zp false [5,17,18] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨Z2734,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u38 Z263 38),(zp true [22,26] [16] 1 0 (by decide)),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1148,(zp true [19,22,26] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1890,(zp false [6,17,51] [] 0 0 (by decide)),Z1890,Z1890⟩,bk43.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,11,26] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1286,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1286,Z1286⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,33,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z724,(zp true [11,21,38] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1433,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1433,Z1433⟩,⟨(R u49 Z2505 49),(zp false [18,54,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 62 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1008,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1008,Z1008⟩,⟨(R Z1647 u30 30),(zp false [5,18,54] [] 0 0 (by decide)),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨Z2830,(zp false [33,51,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z318,(zp true [22,62] [32] 0 1 (by decide)),Z318,Z318⟩,⟨Z1181,(zp true [19,26,62] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z2021,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2021,Z2021⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨(R Z506 u78 78),(zp true [7,19,62] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1322,(zp true [25,35,59] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨(R u16 Z788 16),(zp true [11,26,38] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u94 Z1497 94),(zp false [3,9,53] [] 0 0 (by decide)),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨bk49.1.2.1.2.1,(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [11,26] [16] 1 0 (by decide)),Z176,Z176⟩,⟨Z1070,(zp true [14,22,41] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1772,(zp false [5,24,54] [] 0 0 (by decide)),Z1772,Z1772⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨Z346,(zp true [28,62] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1204,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1204,Z1204⟩,⟨(R u56 (R u38 Z2061 38) 56),(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1362,(zp true [26,35,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk45.1.2.2.1.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 13 3 (by decide))⟩,⟨⟨Z906,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z906,Z906⟩,⟨Z1576,(zp false [3,23,53] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.2.1.1.1.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 10 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z968,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨Z1601,(zp false [5,6,53] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R Z2679 u120 120),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [14,61] [16] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u94 Z1123 94),(zp true [14,35,41] [] 0 0 (by decide)),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1870,(zp false [6,9,17] [] 0 0 (by decide)),Z1870,Z1870⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z389,(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),Z389,Z389⟩,⟨Z1239,(zp true [22,25,59] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2178,(zp false [9,24,53] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,14,38] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1420,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1420,Z1420⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [18,23,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 59 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z996,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z996,Z996⟩,⟨Z1617,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z1617,Z1617⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(zp false [30,33,53] [] 0 0 (by decide)),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z285,(zp true [22,35] [32] 0 1 (by decide)),Z285,Z285⟩,⟨Z1155,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1155,Z1155⟩,⟨(R Z1939 u102 102),(zp false [6,18,53] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z471,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z471,Z471⟩,⟨Z1302,(zp true [22,41,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨bk107.2.1.1.1.1,(zp false [9,51,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨Z767,(zp true [11,22,26] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1466,(zp false [30,51] [40] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1025,(zp true [14,19,25] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u94 Z1666 94),(zp false [5,20,39] [] 0 0 (by decide)),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R Z2835 u120 120),(zp false [39,51,53] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z329,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z329,Z329⟩,⟨Z1187,(zp true [19,28,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2032,(zp false [6,57,63] [] 0 0 (by decide)),Z2032,Z2032⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R Z511 u78 78),(zp true [7,21,38] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1330 u30 30),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 6 0 (by decide))⟩,⟨⟨(R u16 Z798 16),(zp true [11,26,62] [] 0 0 (by decide)),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u94 Z1546 94),(zp false [3,18,23] [] 0 0 (by decide)),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 34 4 (by decide))⟩⟩,⟨⟨⟨Z181,(zp true [11,41] [32] 0 1 (by decide)),Z181,Z181⟩,⟨Z1090,(zp true [14,25,31] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨(R Z1780 u102 102),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩,⟨⟨Z350,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z350,Z350⟩,⟨(R u56 Z1210 56),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u112 Z2080 112),(zp false [9,18,54] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z559,(zp true [7,35,38] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1382,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1382,Z1382⟩,⟨(R u45 Z2312 45),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 14 3 (by decide))⟩,⟨⟨Z923,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z923,Z923⟩,⟨Z1580,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z1580,Z1580⟩,⟨bk113.2.1.2.1.1,(zp false [23,57,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 48 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z983,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z1605,(zp false [5,9,18] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [19,22] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u94 Z1130 94),(zp true [14,41,59] [] 0 0 (by decide)),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1879,(R (zp false [6,9,27] [] 0 0 (by decide)) u92 92),Z1879,Z1879⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨(R Z400 u80 80),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1252 u120 120),(zp true [22,26,59] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2205,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2205,Z2205⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,19,25] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1424,(zp true [35,59,62] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 59 5 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1000,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨Z1621,(zp false [5,18,23] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨Z2787,(zp false [30,51,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [22,41] [32] 0 1 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1160,(zp true [19,25,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R u38 Z1965 38),(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),(R u38 Z1965 38),(R u38 Z1965 38)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z480,(zp true [7,14,19] [] 0 0 (by decide)),Z480,Z480⟩,⟨Z1307,(zp true [25,26,28] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,54,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,22,62] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1487 u30 30),(zp false [3,5,30] [] 0 0 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [7,59] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1037 u92 92),(zp true [14,19,41] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,23,30] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2839,(zp false [51,53,63] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z333,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z333,Z333⟩,⟨Z1192,(zp true [19,35,41] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R Z2044 u111 111),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,22,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1343,(zp true [26,28,41] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [17,23,51] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,(zb 7 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,31,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),(zp false [3,18,51] [] 0 0 (by decide)),(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,⟨bk113.1.2.1.2.2.1,(zp false [23,30,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z185,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z185,Z185⟩,⟨Z1095,(zp true [14,26,28] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,33,51] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R u56 (zl 55 0 [53,51,63,39,23] (by decide)) 56)⟩,⟨⟨(R u16 Z355 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u56 Z1216 56),(zp true [21,35,59] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [9,20,53] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1407 u92 92),(zp true [28,38,41] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.2.1.2,(zp false [17,30,54] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 17 1 (by decide))⟩,⟨⟨Z932,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z932,Z932⟩,⟨Z1584,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z1584,Z1584⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 41 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 55 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z988,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1609,(zp false [5,9,33] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z244,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z244,Z244⟩,⟨(R u94 Z1138 94),(zp true [14,59,62] [] 0 0 (by decide)),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1885,(zp false [6,17,23] [] 0 0 (by decide)),Z1885,Z1885⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z405 u80 80),(zp true [7,11,19] [] 0 0 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1278,(zp true [22,31,38] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,30,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R Z665 u78 78),(zp true [11,19,59] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1429,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1429,Z1429⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [18,30,53] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(zb 24 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 62 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1004,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨Z1625,(zp false [5,18,33] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u56 Z2796 56),(zp false [33,39,51] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z308,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z308,Z308⟩,⟨Z1170,(zp true [19,26,31] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨Z1996,(zp false [6,23,63] [] 0 0 (by decide)),Z1996,Z1996⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z499,(zp true [7,19,22] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1315,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1315,Z1315⟩,⟨Z2242,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2242,Z2242⟩,(m.conC 9 (by decide))⟩,⟨⟨(R u16 Z780 16),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u94 Z1493 94),(zp false [3,9,18] [] 0 0 (by decide)),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨bk113.1.1.2.2.2.1,(zp false [23,24,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [7,61] [32] 0 0 (by decide)) u62 62) u126 126),Z161,Z161⟩,⟨Z1042,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1042,Z1042⟩,⟨(R u38 Z1742 38),(zp false [5,23,53] [] 0 0 (by decide)),(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩,⟨⟨Z340,(zp true [28,35] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1197,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1197,Z1197⟩,⟨(R u38 Z2050 38),(zp false [9,17,54] [] 0 0 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1353,(zp true [26,31,59] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.2.2.1.1.1,(zp false [17,23,63] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,38,41] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1572,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z1572,Z1572⟩,⟨bk113.1.2.2.2.2.2,(zp false [23,39,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z189,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z189,Z189⟩,⟨Z1101,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1101,Z1101⟩,⟨Z1833,(zp false [5,39,53] [] 0 0 (by decide)),Z1833,Z1833⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u16 Z364 16),(zp true [35,62] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u56 Z1221 56),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,23,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z606,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z606,Z606⟩,⟨(R Z1411 u92 92),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.2.1.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 18 0 (by decide))⟩,⟨⟨Z941,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨Z1588,(zp false [5,6,9] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u56 Z2646 56),(zp false [24,33,63] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩,(zb 42 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
