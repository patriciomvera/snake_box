import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s40945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034753) (lf 9445561702846107680776) (lf 57349)) (node (lf 128655344099490) (lf 10939367468) (lf 9002866888664269963312) (lf 128655344099490)) (node (lf 1153027620231151792) (lf 7822257243650597011486) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 139651802185806) (lf 7852564517) (lf 7852564517))) (node (node (lf 113811198828687) (lf 3309867) (lf 6272631656766815633428) (lf 113811198828687)) (node (lf 62126769446959) (lf 900827140340645946) (lf 8707908141265799938108) (lf 62126769446959)) (node (lf 15772278987) (lf 7379535391378320605224) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1144019866924712000) (lf 15772246187) (lf 15772246187))) (node (node (lf 972878684850651272) (lf 3424597) (lf 9445561718239270469668) (lf 972878684850651272)) (node (lf 66524279136281) (lf 6715371531134182948888) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762089264516544363790356) (lf 1080966172666970156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084153425) (lf 950352989795991572) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 100617059377319) (lf 3539327) (lf 9445795906519405789222) (lf 100617059377319)) (node (lf 69823216705583) (lf 1008889885857775640) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056413) (lf 900815591039369262) (lf 2056413) (lf 2056413)) (node (lf 70926621122617) (lf 1153024867290472508) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1006706695) (lf 141303352131776) (lf 9003074032256896827400) (lf 1006706695)) (node (lf 26941189349391) (lf 864786790463569966) (lf 9003083061446384140336) (lf 26941189349391)) (node (lf 1026937276696404162) (lf 900806794946347038) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927751) (lf 8265006136212335362102) (lf 7449927751) (lf 7449927751))) (node (node (lf 10403094675) (lf 3359035) (lf 7010609506107596963860) (lf 10403094675)) (node (lf 12953460905) (lf 109964249628744) (lf 9003074061943710777406) (lf 12953460905)) (node (lf 43435743043599) (lf 900812292504485928) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856929871) (lf 1080973869248512072) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 120958896783508) (lf 3440993) (lf 8560172045895129923620) (lf 120958896783508)) (node (lf 105565532782744) (lf 954846689523761176) (lf 105565532782744) (lf 105565532782744)) (node (lf 103367511432038938879508502) (lf 1080977167783411756) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363505) (lf 1062965521542905892) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31339370061863) (lf 954870333587488792) (lf 8560118005998136262698) (lf 31339370061863)) (node (lf 140200686117039) (lf 6862945487022662680606) (lf 140200686117039) (lf 140200686117039)) (node (lf 761933) (lf 9371954891426951331886) (lf 761933) (lf 761933)) (node (lf 17114816747) (lf 1153051261139943532) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740061028098481635332) (lf 3244303) (lf 6936723447322287325198) (lf 9740061028098481635332)) (node (lf 61027123585039) (lf 13087752250) (lf 9002866893062316474424) (lf 61027123585039)) (node (lf 57729796874311) (lf 1080950780041494558) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 1144014369366933558) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080579607) (lf 3547567) (lf 8781397866791225835556) (lf 2080579607)) (node (lf 1089973376418857106) (lf 1080977171206242382) (lf 9445795929609149972560) (lf 1089973376418857106)) (node (lf 44535523156041) (lf 1144006672785539112) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090799) (lf 123153356161100) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6510092313) (lf 3244399) (lf 8560054953404329705510) (lf 6510092313)) (node (lf 105015911276715) (lf 105563317338136) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 109962840309806) (lf 1777753) (lf 1777753)) (node (lf 9445818464106941382832) (lf 950367284923760682) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97318121824421) (lf 900827138461597726) (lf 8707746001783609655338) (lf 97318121824421)) (node (lf 9371806279240076607646) (lf 927828389891768350) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9445746397716005191888) (lf 12482871354) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70927023726655) (lf 7010501413119470108680) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 900812294652502150) (lf 3277089) (lf 8707691943194918322190) (lf 900812294652502150)) (node (lf 131403384971407) (lf 16107724912) (lf 9445831945212029468728) (lf 131403384971407)) (node (lf 114912455598217) (lf 105564391079976) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 9371900854828492554298) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1677893641) (lf 3457357) (lf 7010555471708161441828) (lf 1677893641)) (node (lf 101717107859607) (lf 1144046259834699888) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206735) (lf 15033172012) (lf 15101206735) (lf 15101206735)) (node (lf 62129856946281) (lf 1080987063925211232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88255274378863047984037892) (lf 3539321) (lf 8707691956389057855526) (lf 88255274378863047984037892)) (node (lf 12886450362) (lf 837753098675372056) (lf 12886450362) (lf 12886450362)) (node (lf 14564270233) (lf 9371765740242601426990) (lf 14564270233) (lf 14564270233)) (node (lf 134706416615636) (lf 1062946276331118640) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101716705222793) (lf 878307491728326696) (lf 8560118009296671146032) (lf 101716705222793)) (node (lf 70922862534705) (lf 102265185058846) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892547) (lf 113263120072776) (lf 1892547) (lf 1892547)) (node (lf 9445881521099197104318) (lf 8707628889501600137224) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204359) (lf 70926621089889) (lf 8560136001704948105224) (lf 1204359)) (node (lf 59926672416811) (lf 131952334995500) (lf 8707746005082144538672) (lf 59926672416811)) (node (lf 581699) (lf 9371783745845017919518) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 139652204838996) (lf 15638241477) (lf 15638241477))) (node (node (lf 1712271) (lf 3211569) (lf 8707601874500905631764) (lf 1712271)) (node (lf 62126769446953) (lf 1080971125435793466) (lf 8781713131959281877052) (lf 62126769446953)) (node (lf 59928551710789) (lf 9371783751342576058408) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194605) (lf 9371873836529263165504) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302683) (lf 3359063) (lf 8560136017098110894116) (lf 1302683)) (node (lf 66524279021593) (lf 756688305382555672) (lf 66524279021593) (lf 66524279021593)) (node (lf 134704470204565) (lf 927851479636181036) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991999184976) (lf 1004393987374891044) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 100617059360903) (lf 89620398571544) (lf 6789194546121779052586) (lf 100617059360903)) (node (lf 69823216672799) (lf 8855364980474223640600) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 95665565302830) (lf 2056403) (lf 2056403)) (node (lf 113643749955258445950943320) (lf 1062953972912513086) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 6125057700878335901710) (lf 9597689991)) (node (lf 34637904994319) (lf 927848737299611694) (lf 9445579740334361378866) (lf 34637904994319)) (node (lf 6912811079) (lf 86869472280606) (lf 6912811079) (lf 6912811079)) (node (lf 16577798375) (lf 8855337975369133785142) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3522875) (lf 8560226080294565445652) (lf 7748434236364146507923)) (node (lf 1080969475564880040) (lf 1080973872671359048) (lf 8707800059272789360708) (lf 1080969475564880040)) (node (lf 100949364644900102929432590) (lf 1144006672785178664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 8265096218100487585864) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 4228112399) (lf 3539297) (lf 8781587017975575740452) (lf 4228112399)) (node (lf 34638710399003) (lf 95667712540696) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023641) (lf 1080980466318344236) (lf 2023641) (lf 2023641)) (node (lf 132507057856689) (lf 950352991003951142) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 57728185999399) (lf 107212585238552) (lf 7231970447087142141994) (lf 57728185999399)) (node (lf 140200551866551) (lf 7600815249972386922526) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 102266795671606) (lf 794719) (lf 794719)) (node (lf 1144052310303654074) (lf 6272532570977943535624) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 9740205152083657170950) (lf 3277077) (lf 6936741461720796839950) (lf 9740205152083657170950)) (node (lf 97318524510351) (lf 13423370312) (lf 9002893914660080746552) (lf 97318524510351)) (node (lf 48933166948361) (lf 92367030157352) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 8855301948771138011194) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671562903) (lf 3293509) (lf 6789167521225479897124) (lf 10671562903)) (node (lf 31339772796967) (lf 1008922877850550356) (lf 9003074085033454960744) (lf 31339772796967)) (node (lf 62127843434569) (lf 900815587817930796) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735727) (lf 139646433427532) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 158336117375000) (lf 3408241) (lf 6936768496512700645414) (lf 158336117375000)) (node (lf 7010609527555859234970) (lf 116558433779736) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 123156980039726) (lf 5973385241) (lf 5973385241)) (node (lf 16846332147) (lf 1062965521945559082) (lf 16846332147) (lf 16846332147))) (node (node (lf 101716705222823) (lf 1008893184392585246) (lf 8707908131370195288106) (lf 101716705222823)) (node (lf 4362592317) (lf 1144001175226777630) (lf 4362592317) (lf 4362592317)) (node (lf 1153045214564909264) (lf 131953878499386) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 115457138711701987074490430) (lf 9445471630853560107016) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 43433863667727) (lf 3227941) (lf 8560136005003482988558) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 17047249022) (lf 9002866895261339729980) (lf 7010555477762724118670)) (node (lf 128107132035209) (lf 116559507521576) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 9372026955618059157562) (lf 7449976939) (lf 7449976939))) (node (node (lf 5972893705) (lf 3440975) (lf 8707655926492527198244) (lf 5972893705)) (node (lf 7010591510958326464662) (lf 86871619387416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16174948553) (lf 837769590141796396) (lf 16174948553) (lf 16174948553)) (node (lf 70926084202601) (lf 1004392885984198664) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 125355601207458) (lf 3391869) (lf 8560136018197622521894) (lf 125355601207458)) (node (lf 35738356244511) (lf 9371783742546483036184) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 837765196256067630) (lf 1007709) (lf 1007709)) (node (lf 8523817079) (lf 1062965522482430002) (lf 8523817079) (lf 8523817079))) (node (node (lf 8560118009301034123428) (lf 1080971124227833896) (lf 9445561724836340236336) (lf 8560118009301034123428)) (node (lf 106115691421873) (lf 113260301500446) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925283) (lf 13422755912) (lf 1925283) (lf 1925283)) (node (lf 8658083961) (lf 8560081958509419560968) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 106663500726406) (lf 141304358904033) (lf 9445579717244617195528) (lf 106663500726406)) (node (lf 33538393350181) (lf 139648916504620) (lf 8707800048277673082928) (lf 33538393350181)) (node (lf 1613893) (lf 7822284265248361283614) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 16107110512) (lf 15906676901) (lf 15906676901))) (node (node (lf 1450121) (lf 3326257) (lf 9445498659048394145812) (lf 1450121)) (node (lf 11216124835161333678124) (lf 927847081589628992) (lf 9445831947411052724284) (lf 11216124835161333678124)) (node (lf 12249124497688531386436) (lf 8855301938875533361192) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 8855446067257749012544) (lf 7315497005) (lf 7315497005))) (node (node (lf 12550660251) (lf 3490135) (lf 9445579732637779984420) (lf 12550660251)) (node (lf 106115288719513) (lf 756688308335345688) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002017000365523092) (lf 109959216431148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 1004399484933111844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8486285992611741450374) (lf 10939990040) (lf 7674638261661448142890) (lf 8486285992611741450374)) (node (lf 106115691405495) (lf 954846691940007960) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 8855364992568851546158) (lf 2056347) (lf 2056347)) (node (lf 113643749955258445145505848) (lf 1153029265336983620) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 6936714440123032567822) (lf 10134610055)) (node (lf 25841409253391) (lf 1080971124630487086) (lf 9445831941913494585394) (lf 25841409253391)) (node (lf 15503794375) (lf 8855364983772758523934) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 8855364996966898057270) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981044251920580612) (lf 3211583) (lf 9445831925420820168724) (lf 10182981044251920580612)) (node (lf 11289920813158002606098) (lf 113262784528460) (lf 8781713136357328388164) (lf 11289920813158002606098)) (node (lf 131405666967695) (lf 8855392010868080934952) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 8855446071655795523656) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 999886538786652302) (lf 3342691) (lf 9445777891021384646692) (lf 999886538786652302)) (node (lf 34638576115755) (lf 7379481339386699038744) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728663) (lf 123153356161068) (lf 1728663) (lf 1728663)) (node (lf 141303419314385) (lf 1044957720237375526) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 57727649128485) (lf 107212987269150) (lf 8781496949281563050026) (lf 57727649128485)) (node (lf 105015642808479) (lf 756691606870229022) (lf 105015642808479) (lf 105015642808479)) (node (lf 1843423) (lf 113261912113206) (lf 1843423) (lf 1843423)) (node (lf 7852630077) (lf 8559928836122088685576) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 13490004103) (lf 3522841) (lf 6789194530728616263694) (lf 13490004103)) (node (lf 131403519221927) (lf 13826023502) (lf 9445669815625443835960) (lf 131403519221927)) (node (lf 99135164195684672269221896) (lf 783718699239850024) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 8265042167208377647162) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12282159251) (lf 3408201) (lf 8560054952304818077732) (lf 12282159251)) (node (lf 93696104703966975552176150) (lf 1144030866671910996) (lf 9003083094431732973676) (lf 93696104703966975552176150)) (node (lf 62128917192781) (lf 95665565057068) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773255855) (lf 8855446074954330406990) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 417827) (lf 3506545) (lf 8707655927592038826022) (lf 417827)) (node (lf 9224218816401005428890) (lf 139648178307096) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901705) (lf 6863008546213539004462) (lf 8120901705) (lf 8120901705)) (node (lf 2007157) (lf 1153037514493132842) (lf 2007157) (lf 2007157))) (node (node (lf 128105521160359) (lf 89620801847326) (lf 9445795908718429044778) (lf 128105521160359)) (node (lf 70922862583857) (lf 7084333437505344225310) (lf 70922862583857) (lf 70922862583857)) (node (lf 106994141370981130044981282) (lf 12885524544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358985919) (lf 8560036922513145774088) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9961593105864873598982) (lf 3162407) (lf 8560172033800502018062) (lf 9961593105864873598982)) (node (lf 8781505959783715618958) (lf 900827140072210486) (lf 8707746011679214305340) (lf 8781505959783715618958)) (node (lf 8560226109437932765320) (lf 139649252048936) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 8265042170506912530496) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094462601) (lf 3178833) (lf 8707664933691781955620) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 711652309108768792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679955) (lf 954863182198259756) (lf 679955) (lf 679955)) (node (lf 70926084202545) (lf 1004403881100640264) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1368103) (lf 3506557) (lf 8560145025396877279270) (lf 1368103)) (node (lf 69823350956087) (lf 9371810764144247308312) (lf 69823350956087) (lf 69823350956087)) (node (lf 679963) (lf 8265006131814288850990) (lf 679963) (lf 679963)) (node (lf 17114783987) (lf 1062972119954849848) (lf 17114783987) (lf 17114783987))) (node (node (lf 1400875) (lf 107214061027372) (lf 8560136023695180660784) (lf 1400875)) (node (lf 141300197744817) (lf 10604183582) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 15033172044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70927023808625) (lf 6936804508817045258248) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 2483200005) (lf 141304291786976) (lf 9445669789237164769288) (lf 2483200005)) (node (lf 11068316686594672508964) (lf 819750800632234030) (lf 9003056039848619868208) (lf 11068316686594672508964)) (node (lf 97926681115941660810297348) (lf 9371810767442782191646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 8264979114614571089974) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114361021612168) (lf 3424567) (lf 9445525680646158417940) (lf 114361021612168)) (node (lf 11879702697) (lf 1080971125838446656) (lf 8707800055974254477374) (lf 11879702697)) (node (lf 1695823) (lf 7600959370658021179432) (lf 1695823) (lf 1695823)) (node (lf 16108069098) (lf 9372026958916594040896) (lf 16108069098) (lf 16108069098))) (node (node (lf 1548443) (lf 3490139) (lf 8781505953182282924068) (lf 1548443)) (node (lf 105565532897448) (lf 837753097467297816) (lf 105565532897448) (lf 105565532897448)) (node (lf 974937) (lf 8053686316) (lf 974937) (lf 974937)) (node (lf 141303419363561) (lf 1004407181514620964) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 26940786663461) (lf 878304192119652376) (lf 9445525692740786323498) (lf 26940786663461)) (node (lf 106115691372719) (lf 9372026936926361485336) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321741) (lf 954858786567913518) (lf 6510321741) (lf 6510321741)) (node (lf 1007723) (lf 1099008059235991635) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13356032135) (lf 3260681) (lf 8707601871202370748430) (lf 13356032135)) (node (lf 61026049810447) (lf 12215148598) (lf 9002857885863061717048) (lf 61026049810447)) (node (lf 1646665) (lf 954849990474891294) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 8855446061760190873654) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14295408787) (lf 3375425) (lf 6936723459416915230756) (lf 14295408787)) (node (lf 133603213598867) (lf 131954482479180) (lf 8707908152260916215888) (lf 133603213598867)) (node (lf 8781650092566125297806) (lf 1008898683561574440) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110621361578709332567638062) (lf 1080977167783411788) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8191210140077751713934) (lf 3309929) (lf 9445831934216913190948) (lf 8191210140077751713934)) (node (lf 105016045559979) (lf 783709906099617816) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023623) (lf 139646433427500) (lf 2023623) (lf 2023623)) (node (lf 9445818464107210014928) (lf 950360687853895722) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31339370061833) (lf 10603749406) (lf 9002866885365735079978) (lf 31339370061833)) (node (lf 7084410014100092207262) (lf 819741997224263710) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843297) (lf 12214796342) (lf 1843297) (lf 1843297)) (node (lf 14020102023849020457020) (lf 6272631650169745866760) (lf 14020102023849020457020) (lf 14020102023849020457020)))) (node (node (node (lf 11342651529) (lf 3473695) (lf 8707655914397899292686) (lf 11342651529)) (node (lf 96218744414351) (lf 14228676692) (lf 9445777902016500924472) (lf 96218744414351)) (node (lf 128107132035271) (lf 783718702192640040) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 1080966172667117626) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6715326495144419672198) (lf 3342667) (lf 9445498667844487168036) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 123158389522528) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573321) (lf 13422362668) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762365821102) (lf 1008922872817385556) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1466531) (lf 3424633) (lf 6936804525309719674918) (lf 1466531)) (node (lf 4094124077) (lf 8855256894083166552088) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 7600878309163263246382) (lf 14564368585) (lf 14564368585)) (node (lf 134706416615636) (lf 1004406082808283184) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 128104984289445) (lf 878297596123529256) (lf 9002812845468741419056) (lf 128104984289445)) (node (lf 70922862567481) (lf 8264925058224903012382) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876163) (lf 131954281152576) (lf 1876163) (lf 1876163)) (node (lf 140204578824383) (lf 6494019600652427411464) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11745353871) (lf 3309863) (lf 8781713106670514438158) (lf 11745353871)) (node (lf 35737416622125) (lf 1080963977066709046) (lf 8560226102284798001212) (lf 35737416622125)) (node (lf 1663051) (lf 819747496258879528) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 954868679756578880) (lf 16846282987) (lf 16846282987))) (node (node (lf 972861642219094152) (lf 3293521) (lf 8560118002699601379364) (lf 972861642219094152)) (node (lf 35737953558553) (lf 711652312061558808) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728659) (lf 900822184887795756) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 950352989393338382) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88859811120685952419553314) (lf 3408255) (lf 8781695105466144456742) (lf 88859811120685952419553314)) (node (lf 34638576148527) (lf 8265042148516679974936) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608356753915930) (lf 7600959373956556062766) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781943) (lf 1062952873400885308) (lf 16577781943) (lf 16577781943))) (node (node (lf 129205167055019) (lf 102265520603180) (lf 9445579739234849751088) (lf 129205167055019)) (node (lf 141300197695665) (lf 9371765731446508404766) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 116562057658446) (lf 7047258181) (lf 7047258181)) (node (lf 70927023743041) (lf 8560117987306438590472) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 90119) (lf 8657969249) (lf 7010609499510527197192) (lf 90119)) (node (lf 1053944579064422562) (lf 13086851116) (lf 9445588746434104508464) (lf 1053944579064422562)) (node (lf 1153027620231119024) (lf 8264979101420431556638) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 123159530176596) (lf 6778560549) (lf 6778560549))) (node (node (lf 927837191354310790) (lf 3391789) (lf 6493992585651732906004) (lf 927837191354310790)) (node (lf 35737416605737) (lf 107214866579514) (lf 8781695117560772362300) (lf 35737416605737)) (node (lf 128656686538946) (lf 7822257249148155150376) (lf 128656686538946) (lf 128656686538946)) (node (lf 1941613) (lf 8265069192104676802624) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3473749) (lf 7010609514903689986084) (lf 1269787)) (node (lf 35737953443865) (lf 6862945483724127797272) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632852) (lf 102262634922028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084153393) (lf 882786896395665428) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 96218610196615) (lf 878288798956634136) (lf 9445804913718660546598) (lf 96218610196615)) (node (lf 69823216705567) (lf 1080947480969445400) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 9371846805035894243374) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 1153037515701092412) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 9445795890026731372552) (lf 2617319431)) (node (lf 61026184060971) (lf 878307492130979886) (lf 9445831940813982957616) (lf 61026184060971)) (node (lf 125358554259650) (lf 9371846796239801221150) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449927719) (lf 9371810780636921724982) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3391803) (lf 8707709960891962720276) (lf 12013707411)) (node (lf 132504104607913) (lf 927851487487967304) (lf 9445795919713545322558) (lf 132504104607913)) (node (lf 100949364644900102929465414) (lf 9371846801737359360040) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856929839) (lf 109959216463944) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302559) (lf 3473761) (lf 8707745998485074772004) (lf 1302559)) (node (lf 1531963) (lf 1080947480969183256) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 113257751363628) (lf 1777875) (lf 1777875)) (node (lf 132507191877809) (lf 1062939679261450276) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 26940786663433) (lf 1008913529116033048) (lf 8707691958588081111082) (lf 26940786663433)) (node (lf 140200686117023) (lf 7084306415907579953182) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 1080959576134516782) (lf 15101305045) (lf 15101305045)) (node (lf 17114816699) (lf 1153051261945249900) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740205143286557491204) (lf 3260687) (lf 8707610878401625505806) (lf 9740205143286557491204)) (node (lf 91277957943850287122169870) (lf 12886237248) (lf 9445588750832151019576) (lf 91277957943850287122169870)) (node (lf 57729259986953) (lf 9372026940224896368670) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 7379562422871689527354) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3691192343) (lf 3178821) (lf 9445480653445977653284) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 1080977173353726030) (lf 9445804936808404729936) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 11677319212) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 1144037459110920268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 158333969612824) (lf 3285391) (lf 8707628905994274553894) (lf 158333969612824)) (node (lf 105015911211163) (lf 109961363914776) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 11677564974) (lf 6510288981) (lf 6510288981)) (node (lf 9445818463007429755056) (lf 950373881993625642) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 101716168335525) (lf 107212987531294) (lf 9445615764733333897258) (lf 101716168335525)) (node (lf 1581121) (lf 954849988058644510) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 113262180548666) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 115457138711704186634747998) (lf 8560027915313891016712) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2885804043) (lf 3293473) (lf 9002839848374808018958) (lf 2885804043)) (node (lf 105015105872015) (lf 1335416) (lf 7231979464182001549372) (lf 105015105872015)) (node (lf 128107668906181) (lf 109962437656616) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110232232) (lf 1008908579166224442) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3825410069) (lf 3490125) (lf 7231916400593078714404) (lf 3825410069)) (node (lf 135802102669479) (lf 139648916504696) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948559) (lf 16107044908) (lf 16174948559) (lf 16174948559)) (node (lf 70926084202605) (lf 9372026976508780085344) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10773348921001831055364) (lf 3187075) (lf 9445561719338782097446) (lf 10773348921001831055364)) (node (lf 1564735) (lf 7822257240352062128152) (lf 1564735) (lf 1564735)) (node (lf 1008925627771322520) (lf 7084387489496965791790) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16443539668) (lf 1062965522348212272) (lf 16443539668) (lf 16443539668))) (node (node (lf 128105521225897) (lf 900827139132686376) (lf 8707691961886615994416) (lf 128105521225897)) (node (lf 8657575985) (lf 105563719991326) (lf 8657575985) (lf 8657575985)) (node (lf 1892515) (lf 116561655005256) (lf 1892515) (lf 1892515)) (node (lf 9445881518900173848766) (lf 6789194527430081380360) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1597575) (lf 70926621089857) (lf 8707709954294892953608) (lf 1597575)) (node (lf 33538124898341) (lf 131954482479148) (lf 9002893910262034235440) (lf 33538124898341)) (node (lf 1614019) (lf 7379562407478526738462) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 131956428636256) (lf 15638241445) (lf 15638241445))) (node (node (lf 11879440521) (lf 3244337) (lf 6494019607249497178132) (lf 11879440521)) (node (lf 11215908654132681343016) (lf 1144021520219095098) (lf 9003074060844199149628) (lf 11215908654132681343016)) (node (lf 59928820162629) (lf 7600923341861002149928) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 8265096213702441074752) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269907) (lf 3408215) (lf 8707709969688055742500) (lf 1269907)) (node (lf 11511056563710617518104) (lf 7600815246673852039192) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9003002018649834406084) (lf 954873077803057196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111225898279995991998988336) (lf 950352990869733412) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 127005875298439) (lf 107212584615960) (lf 6936768498711723900970) (lf 127005875298439)) (node (lf 69823216607263) (lf 927825094175735832) (lf 69823216607263) (lf 69823216607263)) (node (lf 1728667) (lf 1144009971320061998) (lf 1728667) (lf 1728667)) (node (lf 113643749955258445950943288) (lf 1062965523287736382) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 10134560903) (lf 3326211) (lf 6272631653468280750094) (lf 10134560903)) (node (lf 61027123601455) (lf 954870335063883822) (lf 8707718984583891894322) (lf 61027123601455)) (node (lf 4899528711) (lf 1144001175227039774) (lf 4899528711) (lf 4899528711)) (node (lf 15638257863) (lf 9371846809433940754486) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3178813) (lf 8707800032884510294036) (lf 1220629)) (node (lf 1466419) (lf 1080973874818842696) (lf 9002947964452679057476) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 8855364989270316662824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 8855392028460266979400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 86441664369572064459407374) (lf 3162467) (lf 8707908128071660404772) (lf 86441664369572064459407374)) (node (lf 33539064487979) (lf 6715398552731947221016) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 116556286296108) (lf 1777815) (lf 1777815)) (node (lf 141303419347153) (lf 1004399485067329574) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 57727112241161) (lf 1144003925751349272) (lf 7674692304856976687146) (lf 57727112241161)) (node (lf 105015911243935) (lf 7822176178857304195102) (lf 105015911243935) (lf 105015911243935)) (node (lf 778319) (lf 105565330604086) (lf 778319) (lf 778319)) (node (lf 8658002029) (lf 6493893499862860808200) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 9740205152083657170948) (lf 3375385) (lf 8560054940210190172174) (lf 9740205152083657170948)) (node (lf 131403519221931) (lf 1335372) (lf 9445615772429915291704) (lf 131403519221931)) (node (lf 57729259970569) (lf 95668786282536) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 864793391090106426) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10268893319) (lf 3342661) (lf 6936741473815424745508) (lf 10268893319)) (node (lf 65424767508519) (lf 1080980469741125716) (lf 9445795942803289505896) (lf 65424767508519)) (node (lf 62128917192783) (lf 927837185984806956) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191861423) (lf 8855392031758801862734) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 303139) (lf 3441009) (lf 7010555472807673069606) (lf 303139)) (node (lf 9224227824150620029098) (lf 123155503644696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288969) (lf 131953073193006) (lf 6510288969) (lf 6510288969)) (node (lf 16443662515) (lf 1062942977796333610) (lf 16443662515) (lf 16443662515))) (node (node (lf 97318121824393) (lf 1008913529518686238) (lf 8781695107665167712298) (lf 97318121824393)) (node (lf 4362592313) (lf 95668115193886) (lf 4362592313) (lf 4362592313)) (node (lf 843877) (lf 12483231802) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 6494001586253917896712) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9961448981879698046982) (lf 3260709) (lf 8707709957593427836942) (lf 9961448981879698046982)) (node (lf 8781505959783715651750) (lf 837769597188259894) (lf 9445588753031174275132) (lf 8781505959783715651750)) (node (lf 128107668906121) (lf 123156577386536) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 1144016568390189114) (lf 7315742763) (lf 7315742763))) (node (node (lf 84628054252196339615170568) (lf 3457359) (lf 8781442902787499622436) (lf 84628054252196339615170568)) (node (lf 9076653869361651925158) (lf 6862900447727854010392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16175079633) (lf 900819985864507436) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 950352988990685192) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 125355601207458) (lf 3416479) (lf 8707709970787567370278) (lf 125355601207458)) (node (lf 69823350956091) (lf 864774696439644184) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 7379562416274619760686) (lf 761883) (lf 761883)) (node (lf 8121147495) (lf 936849883133509688) (lf 8121147495) (lf 8121147495))) (node (node (lf 8560081976655523119240) (lf 107213658980392) (lf 7010609521500759752752) (lf 8560081976655523119240)) (node (lf 141300197744829) (lf 116558836432926) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990851) (lf 139651399532616) (lf 1990851) (lf 1990851)) (node (lf 8658083953) (lf 8707655911099364409352) (lf 8658083953) (lf 8658083953))))) (node (node (node (node (lf 1409359877) (lf 141304358904001) (lf 8707718961494147710984) (lf 1409359877)) (node (lf 59926672416805) (lf 139651063988268) (lf 8781587024572645507120) (lf 59926672416805)) (node (lf 46734412161093) (lf 8265006123018195828766) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 139654083887216) (lf 16443547845) (lf 16443547845))) (node (node (lf 1712265) (lf 3162419) (lf 6936768486617095995412) (lf 1712265)) (node (lf 11216124835161333678120) (lf 954870336271843392) (lf 8707746012778725933118) (lf 11216124835161333678120)) (node (lf 12249124504285802504266) (lf 864783495485456424) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131957302051044) (lf 1008911877701107776) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12550627475) (lf 3359067) (lf 7674701308757696561188) (lf 12550627475)) (node (lf 101717107875993) (lf 783709901133545496) (lf 101717107875993) (lf 101717107875993)) (node (lf 729171) (lf 113254932774956) (lf 729171) (lf 729171)) (node (lf 141303419363565) (lf 1004403882979688484) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8486322021408760414342) (lf 10201096216) (lf 8560081977201117233194) (lf 8486322021408760414342)) (node (lf 106115691405487) (lf 9371900836136794882072) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224371956932425629850) (lf 927837188803641390) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113643749955257345633878072) (lf 1062977062656868435) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 7010501416418004992014) (lf 11208351879)) (node (lf 61026049810471) (lf 107214061633582) (lf 7010609525898806263864) (lf 61026049810471)) (node (lf 13490512007) (lf 927828392710619166) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 8265096208204882935862) (lf 16577781927) (lf 16577781927))) (node (node (lf 1243039678052057092) (lf 3277119) (lf 6272640672762163413028) (lf 1243039678052057092)) (node (lf 11289920815357025861650) (lf 116559171977292) (lf 9003074065242245660740) (lf 11289920815357025861650)) (node (lf 131405532717199) (lf 954855488033030184) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332567834702) (lf 1008916275747618888) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 999903581552459926) (lf 3178857) (lf 8781713118765142343716) (lf 999903581552459926)) (node (lf 32439015923739) (lf 783709903146827800) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827015) (lf 1144037459110920236) (lf 1827015) (lf 1827015)) (node (lf 141303419314353) (lf 950356289807319082) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 31338833158153) (lf 878297595452440606) (lf 9002857878166480322602) (lf 31338833158153)) (node (lf 140200551833775) (lf 9371702681051725103134) (lf 140200551833775) (lf 140200551833775)) (node (lf 1827023) (lf 116560447045686) (lf 1827023) (lf 1827023)) (node (lf 14020102023849557459036) (lf 6936642379230459625480) (lf 14020102023849557459036) (lf 14020102023849557459036)))) (node (node (node (lf 92919001325703) (lf 3359007) (lf 6936768483318561112078) (lf 92919001325703)) (node (lf 131404458762415) (lf 14227767331) (lf 8707908139066776682552) (lf 131404458762415)) (node (lf 99135754527527676485877768) (lf 7600842277067709333544) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 8855337977568157040698) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671546503) (lf 3424585) (lf 8707628904894762926116) (lf 10671546503)) (node (lf 93696104730989123407757334) (lf 1080987068958376032) (lf 9445804952201567518828) (lf 93696104730989123407757334)) (node (lf 62128917192777) (lf 12214255660) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 1008919574282502222) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1351843) (lf 3252619) (lf 9445525690541763067942) (lf 1351843)) (node (lf 9224227823600260169882) (lf 7379517368183718068248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973286937) (lf 7084369475098456277038) (lf 5973286937) (lf 5973286937)) (node (lf 8121131123) (lf 950360688256548912) (lf 8121131123) (lf 8121131123))) (node (node (lf 128104447402121) (lf 107212987891742) (lf 9003083058147849257002) (lf 128104447402121)) (node (lf 8657575999) (lf 7379481342685233922078) (lf 8657575999) (lf 8657575999)) (node (lf 1892581) (lf 113262583201856) (lf 1892581) (lf 1892581)) (node (lf 141304358953199) (lf 8707610875103090622472) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10671480967) (lf 3211559) (lf 8560226076996030562318) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 107214598144054) (lf 8781532987974186729532) (lf 8781505959233624260750)) (node (lf 8560262138234951729288) (lf 6863008542915004121128) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 900825486644019264) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715094446217) (lf 3211601) (lf 6936804524210208047140) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 7822131139562495524888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 1080963973643681836) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 1044957718224109576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30239724216359) (lf 3539325) (lf 9445588740936546369574) (lf 30239724216359)) (node (lf 35738356146207) (lf 900803493458673688) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007691) (lf 8855301942174068244526) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 1098994319904112696) (lf 16577880247) (lf 16577880247))) (node (node (lf 32438747504683) (lf 1335340) (lf 8707709976285125509168) (lf 32438747504683)) (node (lf 106115557171377) (lf 139648580960286) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 16107044940) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 7010591485112017682440) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 4630683653) (lf 141304291786944) (lf 8707908112678497615880) (lf 4630683653)) (node (lf 1433647) (lf 878301994572759086) (lf 8781713125362212110384) (lf 1433647)) (node (lf 125908377215173) (lf 900806791993557022) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 8855274924974350483510) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3506487) (lf 7010591491709087449108) (lf 1204243)) (node (lf 12953460911) (lf 107215269593152) (lf 8707908142365311565886) (lf 12953460911)) (node (lf 61028331806791) (lf 7822320299542938452008) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906717924) (lf 1144019866925072448) (lf 15906717924) (lf 15906717924))) (node (node (lf 1548437) (lf 3318163) (lf 9002866882067200196644) (lf 1548437)) (node (lf 105565532897432) (lf 900803493190008856) (lf 105565532897432) (lf 105565532897432)) (node (lf 680007) (lf 139646433067052) (lf 680007) (lf 680007)) (node (lf 132507192074449) (lf 950373881590972452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31338833174565) (lf 878307490654584856) (lf 8707664936990316838954) (lf 31338833174565)) (node (lf 106115691372703) (lf 1143997876692516888) (lf 106115691372703) (lf 106115691372703)) (node (lf 794717) (lf 9371900848231422787630) (lf 794717) (lf 794717)) (node (lf 1007675) (lf 1099008065611399276) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 8781388847497343172622) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 12214362166) (lf 9445579743632896262200) (lf 34637770711055)) (node (lf 44535120453701) (lf 9371900839435329765406) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 1008906380142968886) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295441557) (lf 3408193) (lf 7674593222366639472676) (lf 14295441557)) (node (lf 837769598262853778) (lf 13087211596) (lf 8781695128555888640080) (lf 837769598262853778)) (node (lf 8781650092566125265038) (lf 9371954888128416448552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332299202606) (lf 1144027563506122828) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 4362330137) (lf 3342697) (lf 6494019617145101828134) (lf 4362330137)) (node (lf 138001528627387) (lf 9371729699350954491928) (lf 138001528627387) (lf 138001528627387)) (node (lf 1630359) (lf 100067235512366) (lf 1630359) (lf 1630359)) (node (lf 9445818464107210014896) (lf 950362886877184042) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 57728186064937) (lf 13087522846) (lf 9445588743135569625130) (lf 57728186064937)) (node (lf 9371810785588751548590) (lf 837756396002181150) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 8657838161) (lf 139650191573046) (lf 8657838161) (lf 8657838161)) (node (lf 14020074998952721350716) (lf 6493992579054663139336) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 13490135177) (lf 3490079) (lf 8781442890692871716878) (lf 13490135177)) (node (lf 131403384971431) (lf 15033720928) (lf 8781713129760258621496) (lf 131403384971431)) (node (lf 114912455614601) (lf 9371729708147047514152) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 8265096210403906191418) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1253401) (lf 3375437) (lf 6567833613938326896676) (lf 1253401)) (node (lf 135802102669491) (lf 1144037463741677664) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178595529) (lf 622636) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762097385646) (lf 9371954912317672259668) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1351717) (lf 3449251) (lf 7010591501604692099110) (lf 1351717)) (node (lf 4362575917) (lf 819738703118647320) (lf 4362575917) (lf 4362575917)) (node (lf 14564368537) (lf 7822239238048180518958) (lf 14564368537) (lf 14564368537)) (node (lf 16443654372) (lf 1004407182319927344) (lf 16443654372) (lf 16443654372))) (node (node (lf 101716168319113) (lf 11275624488) (lf 6936804530807277813808) (lf 101716168319113)) (node (lf 4362575921) (lf 8855220868584682405918) (lf 4362575921) (lf 4362575921)) (node (lf 1876131) (lf 12885884992) (lf 1876131) (lf 1876131)) (node (lf 140204310388927) (lf 6936741458422261956616) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13892837519) (lf 3326247) (lf 9003074035555431710734) (lf 13892837519)) (node (lf 62125695688749) (lf 1080971125167358006) (lf 8707800054874742849596) (lf 62125695688749)) (node (lf 5302231115) (lf 8264961092519480180776) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1008911876090331200) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850667668) (lf 3342673) (lf 8707691955289546227748) (lf 972878684850667668)) (node (lf 66524816023607) (lf 9371657641756916432920) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 102259682132012) (lf 1744981) (lf 1744981)) (node (lf 70926084186193) (lf 950356287928270862) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88859811084653856798556166) (lf 3441023) (lf 9003056034351061729318) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 900803496411463704) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827037) (lf 7822320302841473335342) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 1062965523153518652) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 102266259726498) (lf 107214866432044) (lf 8560145030894435418160) (lf 102266259726498)) (node (lf 869299194305118384) (lf 7379535385880762466334) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 123159127523406) (lf 7047258149) (lf 7047258149)) (node (lf 70927023611969) (lf 8707691939896383438856) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155655) (lf 8657969217) (lf 7231970428395444469768) (lf 155655)) (node (lf 26941055131685) (lf 113260637044780) (lf 7674728336952530599984) (lf 26941055131685)) (node (lf 1153027620096901296) (lf 8855274911780210950174) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 131955623329876) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171593) (lf 3457327) (lf 6936714443421567451156) (lf 1171593)) (node (lf 62125695672361) (lf 954870335869190202) (lf 9003056046445689634876) (lf 62125695672361)) (node (lf 44535388921925) (lf 8264979106917989695528) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 8855365002464456196160) (lf 7315742797) (lf 7315742797))) (node (node (lf 3959676955) (lf 3490133) (lf 7231970443788607258660) (lf 3959676955)) (node (lf 66524816023593) (lf 7084306412609045069848) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762974708232082422267924) (lf 1144016568389681196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129454063665) (lf 1062965520469164052) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100616656707719) (lf 756694357796782104) (lf 9445831935316424818726) (lf 100616656707719)) (node (lf 34638307647519) (lf 83570937397272) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827019) (lf 1008901980485681198) (lf 1827019) (lf 1827019)) (node (lf 70926621024313) (lf 1153024867290570812) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 9445831918823750402056) (lf 2617368583)) (node (lf 26941189316623) (lf 900827139535339566) (lf 7674674294856513683506) (lf 26941189316623)) (node (lf 1630279) (lf 1008893184392658974) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 7600959378354602573878) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 3440955) (lf 8707718968091217477652) (lf 12013723795)) (node (lf 16174686377) (lf 954873085252239432) (lf 9003083069142965534782) (lf 16174686377)) (node (lf 100948774286038799349235726) (lf 1008898681950797864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 8265069196502723313736) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080595983) (lf 3490145) (lf 8560226089090658467876) (lf 2080595983)) (node (lf 34638710399027) (lf 83570937135128) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 1144027563506122796) (lf 1827033) (lf 1827033)) (node (lf 141303419347177) (lf 1062972118612672548) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 57727649128487) (lf 1080971123154092056) (lf 9445561721537805353002) (lf 57727649128487)) (node (lf 105015911309487) (lf 7379454321087469649950) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843421) (lf 9372026949020989390894) (lf 1843421) (lf 1843421)) (node (lf 16846315707) (lf 1153055659991761012) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9740205152082650513412) (lf 3293455) (lf 6494019603950962294798) (lf 9740205152082650513412)) (node (lf 97318524510375) (lf 13087801408) (lf 8560172056890246201400) (lf 97318524510375)) (node (lf 57729796874309) (lf 1144001175227400222) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 7600923351756606799930) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3691241495) (lf 3195205) (lf 6494019616045590200356) (lf 3691241495)) (node (lf 1499191) (lf 113262784872526) (lf 9445831958406169002064) (lf 1499191)) (node (lf 62127843434573) (lf 819750793317302316) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058031) (lf 131949449314380) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 158336117096472) (lf 3342703) (lf 9445498668943998795814) (lf 158336117096472)) (node (lf 138001528610987) (lf 10201169944) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385289) (lf 113261375242286) (lf 5973385289) (lf 5973385289)) (node (lf 7852679219) (lf 1044951123436044330) (lf 7852679219) (lf 7852679219))) (node (node (lf 92919941079177) (lf 954870333990141982) (lf 8560226092389193351210) (lf 92919941079177)) (node (lf 35738356260921) (lf 1080950779504066590) (lf 35738356260921) (lf 35738356260921)) (node (lf 1153045214564942040) (lf 116560715481146) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 115457138711704186634616894) (lf 8707601867903835865096) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 5033287691) (lf 3178789) (lf 7010609502809062080526) (lf 5033287691)) (node (lf 131404458746023) (lf 1597560) (lf 8707718990081450033212) (lf 131404458746023)) (node (lf 128106595131529) (lf 11274911784) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992018976014504) (lf 9371954898024021098554) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 31337759285257) (lf 3359055) (lf 7674638258362913259556) (lf 31337759285257)) (node (lf 105015642841255) (lf 139651063988344) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353737) (lf 983084) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 1144037459111116896) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10773348923200854310916) (lf 3219847) (lf 7010609516003201613862) (lf 10773348923200854310916)) (node (lf 35738356244535) (lf 8264979098121896673304) (lf 35738356244535) (lf 35738356244535)) (node (lf 778333) (lf 7822257252446690033710) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 1062972119417978928) (lf 2023543) (lf 2023543))) (node (node (lf 128105521160329) (lf 1008913530189774888) (lf 8781478938181588418608) (lf 128105521160329)) (node (lf 96718788228421268288241712) (lf 109961766567966) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990891) (lf 123158724870216) (lf 1990891) (lf 1990891)) (node (lf 9408965512754617893054) (lf 6936768480020026228744) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335443) (lf 70926620958785) (lf 8781496930589865377800) (lf 1335443)) (node (lf 59926403964965) (lf 10939727916) (lf 9445615768031868780592) (lf 59926403964965)) (node (lf 1630403) (lf 864777994974527518) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 15033368672) (lf 16443613413) (lf 16443613413))) (node (node (lf 14026924169) (lf 3260721) (lf 7010528441314304147476) (lf 14026924169)) (node (lf 91882494649641645491191848) (lf 900827140743299136) (lf 9445795918614033694780) (lf 91882494649641645491191848)) (node (lf 100344827939109294114947140) (lf 7822284270745919422504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 954868682172563520) (lf 7315693645) (lf 7315693645))) (node (node (lf 1532059) (lf 3424599) (lf 8781496945983028166692) (lf 1532059)) (node (lf 11511308769138242289688) (lf 7822176175558769311768) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 8117540287063797563540) (lf 1008916274136809516) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279995991730552880) (lf 1004396186398179364) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6715398561535624495238) (lf 878297595049787416) (lf 7010555475006696325162) (lf 6715398561535624495238)) (node (lf 96111964126363120197550110) (lf 8265096191712208519192) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2056395) (lf 7822347324439237607470) (lf 2056395) (lf 2056395)) (node (lf 113643749955258445950812216) (lf 1062972120357503038) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 6493992582353198022670) (lf 11208302727)) (node (lf 61026184060943) (lf 1008913530592428078) (lf 9445777898717966041138) (lf 61026184060943)) (node (lf 98531217785703672605851654) (lf 7822347315643144585246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 1008906378532192310) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074131) (lf 3244349) (lf 9003074038853966594068) (lf 46730922074131)) (node (lf 63225878470707) (lf 109964249989192) (lf 8707908145663846449220) (lf 63225878470707)) (node (lf 114912858300615) (lf 9371873823335123632168) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438291535) (lf 954873080219074632) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 105014032031887) (lf 3195235) (lf 8781695104366632828964) (lf 105014032031887)) (node (lf 33539064487963) (lf 6862972505321892069400) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728711) (lf 1144030862041055276) (lf 1728711) (lf 1728711)) (node (lf 141303419347121) (lf 1004403883113906214) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 31339370061861) (lf 1144021517937393688) (lf 8560136020396645777450) (lf 31339370061861)) (node (lf 140200551866543) (lf 8264898036627138740254) (lf 140200551866543) (lf 140200551866543)) (node (lf 1040479) (lf 109963377180726) (lf 1040479) (lf 1040479)) (node (lf 8658001981) (lf 6789041405042750504968) (lf 8658001981) (lf 8658001981)))) (node (node (node (lf 10268778631) (lf 3424537) (lf 8707628892800135020558) (lf 10268778631)) (node (lf 105015240155303) (lf 1597516) (lf 8707800052675719594040) (lf 105015240155303)) (node (lf 57729796874249) (lf 7084333443002902364200) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487591464) (lf 9371810782835944980538) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12282175639) (lf 3342663) (lf 7010528450110397169700) (lf 12282175639)) (node (lf 34638307680295) (lf 1080980471888609364) (lf 9003083092232709718120) (lf 34638307680295)) (node (lf 53331750395977) (lf 1008901980485435436) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 954876378753957966) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 319523) (lf 3457393) (lf 7674638259462424887334) (lf 319523)) (node (lf 9224227824150620029082) (lf 131951596797976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120967257) (lf 11677925422) (lf 8120967257) (lf 8120967257)) (node (lf 16577880243) (lf 1071972721200316458) (lf 16577880243) (lf 16577880243))) (node (node (lf 128104984289447) (lf 1080953531370700830) (lf 9445777894319919530026) (lf 128104984289447)) (node (lf 70922862583865) (lf 6715398556030482104350) (lf 70922862583865) (lf 70922862583865)) (node (lf 876647) (lf 139650460008506) (lf 876647) (lf 876647)) (node (lf 141304358985975) (lf 6789149491433807593480) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 9961593105863866925062) (lf 3309861) (lf 8781496933888400261134) (lf 9961593105863866925062)) (node (lf 8781442908838841073806) (lf 878304194132918326) (lf 7674728343549600366652) (lf 8781442908838841073806)) (node (lf 8560262142083443769540) (lf 131952670539816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 900825483691229248) (lf 7449960491) (lf 7449960491))) (node (node (lf 84122774184073) (lf 3490127) (lf 9002803831672416895012) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 7084261376612771282968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080987069898670280) (lf 100060658843692) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913457) (lf 950356287525617672) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 125355601207458) (lf 3441021) (lf 8781496947082539794470) (lf 125355601207458)) (node (lf 35738356211759) (lf 8265006119719660945432) (lf 35738356211759) (lf 35738356211759)) (node (lf 680011) (lf 7600923345159537033262) (lf 680011) (lf 680011)) (node (lf 8121147447) (lf 1044957721445335096) (lf 8121147447) (lf 8121147447))) (node (node (lf 8560118009301034123400) (lf 1144021519011135528) (lf 7231970450385677025328) (lf 8560118009301034123400)) (node (lf 106115691389105) (lf 123155906297886) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990819) (lf 13825065036) (lf 1990819) (lf 1990819)) (node (lf 8658083937) (lf 9002803816279254106120) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 2483101701) (lf 141304358772929) (lf 9002866866674037407752) (lf 2483101701)) (node (lf 59927477755949) (lf 11678277678) (lf 8707908134668730171440) (lf 59927477755949)) (node (lf 42336097181701) (lf 8855301933377975222302) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547813) (lf 17046683768) (lf 16443547813) (lf 16443547813))) (node (node (lf 1712305) (lf 3195187) (lf 7010555462912068419604) (lf 1712305)) (node (lf 11216124835161333661736) (lf 1008911880586788928) (lf 9002893917958615629886) (lf 11216124835161333661736)) (node (lf 12249124504285601153092) (lf 9371810772940340330536) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131957302051044) (lf 9371954901322555981888) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1269909) (lf 3391835) (lf 8560145024297365651492) (lf 1269909)) (node (lf 106115288604825) (lf 10200907800) (lf 106115288604825) (lf 106115288604825)) (node (lf 778329) (lf 123151745384492) (lf 778329) (lf 778329)) (node (lf 132507192107217) (lf 950362886474530852) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8486322024707295297670) (lf 13087473688) (lf 8707655929791062081578) (lf 8486322024707295297670)) (node (lf 106115691405471) (lf 1008889887468552216) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 8265096203806836424750) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 1071984262045827155) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 7674584203072756809742) (lf 13355835527)) (node (lf 34637770743823) (lf 1144021519413788718) (lf 8560136028093227171896) (lf 34637770743823)) (node (lf 13893165191) (lf 9371873817837565493278) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 8855392018564662329398) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876947) (lf 3309887) (lf 6494001601647080685604) (lf 10268876947)) (node (lf 102816619585683) (lf 116561319460940) (lf 9445795923012080205892) (lf 102816619585683)) (node (lf 8781650092566125297862) (lf 9371900844932887904296) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361578709332567834670) (lf 9371954905720602493000) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 999903581552459918) (lf 3211625) (lf 9003074047650059616292) (lf 999903581552459918)) (node (lf 94905178124558541550600218) (lf 7600842268271616311320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023647) (lf 131949449314348) (lf 2023647) (lf 2023647)) (node (lf 132506789224625) (lf 1004399485335765034) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 57728185999397) (lf 10603487262) (lf 9445579735936314867754) (lf 57728185999397)) (node (lf 140200551833759) (lf 783713199668428830) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 123157516910646) (lf 2089183) (lf 2089183)) (node (lf 14020102023849557459004) (lf 8707529810309797806088) (lf 14020102023849557459004) (lf 14020102023849557459004)))) (node (node (node (lf 110511187370119) (lf 3408159) (lf 7010555459613533536270) (lf 110511187370119)) (node (lf 131403519221903) (lf 14228414548) (lf 8781695115361749106744) (lf 131403519221903)) (node (lf 99135754527527676485861384) (lf 8264925063722461151272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 9371846811632964010042) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282224791) (lf 3457353) (lf 8781415881189735350308) (lf 12282224791)) (node (lf 105015777091763) (lf 123156242038880) (lf 9445831973799331790956) (lf 105015777091763)) (node (lf 12396716465226540220488) (lf 12482723884) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9372026984762366017710) (lf 1080977168320561230) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1368227) (lf 3375481) (lf 7010564480006927826982) (lf 1368227)) (node (lf 1548349) (lf 819738700165857304) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 7379517380278345973806) (lf 8120901657) (lf 8120901657)) (node (lf 8121131109) (lf 1004403883784994864) (lf 8121131109) (lf 8121131109))) (node (node (lf 101716705222821) (lf 1144003926154002462) (lf 9445831937515448074282) (lf 101716705222821)) (node (lf 35738222010417) (lf 7600842271570151194654) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 116561118134336) (lf 1925349) (lf 1925349)) (node (lf 141304358953151) (lf 8781397851398063046664) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11745222791) (lf 3227943) (lf 8707908115977032499214) (lf 11745222791)) (node (lf 1450033) (lf 954870335600754742) (lf 9002893916859104002108) (lf 1450033)) (node (lf 8560262142083443769480) (lf 7084369471799921393704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 9371846814931498893376) (lf 15906726091) (lf 15906726091))) (node (node (lf 119309428007049) (lf 3244369) (lf 7010591500505180471332) (lf 119309428007049)) (node (lf 1515577) (lf 8264852997332330070040) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 100063611633708) (lf 1728707) (lf 1728707)) (node (lf 70926084186217) (lf 1152996279988150280) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 56628540153895) (lf 3359103) (lf 8560226090190170095654) (lf 56628540153895)) (node (lf 69823350956079) (lf 7600959361861928157208) (lf 69823350956079) (lf 69823350956079)) (node (lf 614427) (lf 864786794020339758) (lf 614427) (lf 614427)) (node (lf 17114783975) (lf 1004407183125233724) (lf 17114783975) (lf 17114783975))) (node (node (lf 90068884478223274941366282) (lf 1597484) (lf 8781496952580097933360) (lf 90068884478223274941366282)) (node (lf 141300197728441) (lf 6863008537417445982238) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 983116) (lf 7315726437) (lf 7315726437)) (node (lf 70927023808577) (lf 7231952413996934955016) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 4630814725) (lf 141304291655872) (lf 8781695088973470040072) (lf 4630814725)) (node (lf 26941189349415) (lf 837765199141748782) (lf 9003074054247129382960) (lf 26941189349415)) (node (lf 116561655931074) (lf 7822320294045380313118) (lf 116561655931074) (lf 116561655931074)) (node (lf 7449944167) (lf 864791189114060854) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422724115) (lf 3522871) (lf 8707691946493453205524) (lf 3422724115)) (node (lf 132504104607919) (lf 1144019869408149568) (lf 9003056047545201262654) (lf 132504104607919)) (node (lf 44535523106831) (lf 8265042157312772997160) (lf 44535523106831) (lf 44535523106831)) (node (lf 16108069092) (lf 927851479636213832) (lf 16108069092) (lf 16108069092))) (node (node (lf 1810581) (lf 3375457) (lf 9445588739837034741796) (lf 1810581)) (node (lf 101717040758936) (lf 83567984345112) (lf 101717040758936) (lf 101717040758936)) (node (lf 974919) (lf 954876376337989676) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 1044957720103157796) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 22542605918217) (lf 900827138058944536) (lf 6936804527508742930474) (lf 22542605918217)) (node (lf 140200686117047) (lf 6420223629252828135454) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 8855446057362144362542) (lf 6241820749) (lf 6241820749)) (node (lf 8523833403) (lf 1099008059235991647) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1122313) (lf 3326217) (lf 9002749776382260445198) (lf 1122313)) (node (lf 61027123585063) (lf 13087719478) (lf 7231979461982978293816) (lf 61027123585063)) (node (lf 57729259987013) (lf 1008893186003435550) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 9371954895824997842998) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 116558434312338) (lf 3473729) (lf 8560036937906308562980) (lf 116558434312338)) (node (lf 1089973376620322978) (lf 139651063988300) (lf 8781713142954398154832) (lf 1089973376620322978)) (node (lf 8781650092016033906830) (lf 1080956277599633448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 116556286296140) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6509813785) (lf 3162479) (lf 6936741474914936373286) (lf 6509813785)) (node (lf 103916399583387) (lf 100065759117336) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023575) (lf 102266258800686) (lf 2023575) (lf 2023575)) (node (lf 8892402629997261095088) (lf 1004406082405629994) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 57727649128457) (lf 837759151492251678) (lf 7674728333653995716650) (lf 57727649128457)) (node (lf 9371810785588751483038) (lf 900806791724892190) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 106390194929471084095537232) (lf 105565599039546) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 14020102020550485573692) (lf 6789140484234552836104) (lf 14020102020550485573692) (lf 14020102020550485573692)))) (node (node (node (lf 13490266249) (lf 3522847) (lf 9002803819577788989454) (lf 13490266249)) (node (lf 105015105904783) (lf 15033983072) (lf 9003074058645175894072) (lf 105015105904783)) (node (lf 128106595147913) (lf 100066832859176) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461608) (lf 8855392020763685584954) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1677910037) (lf 3391821) (lf 6789194542823244169252) (lf 1677910037)) (node (lf 105015777091751) (lf 131952335061104) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027448521) (lf 13825065004) (lf 14027448521) (lf 14027448521)) (node (lf 9372022478413690945710) (lf 1080980466855444564) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10773096719422698307588) (lf 3473785) (lf 7674674288259443916838) (lf 10773096719422698307588)) (node (lf 1423172670715281452) (lf 9371765728147973521432) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272265) (lf 8264961095818015064110) (lf 15101272265) (lf 15101272265)) (node (lf 16443654356) (lf 1044951123838697520) (lf 16443654356) (lf 16443654356))) (node (node (lf 128105521160357) (lf 13087604776) (lf 7010591507102250238000) (lf 128105521160357)) (node (lf 8657575997) (lf 783713204634501150) (lf 8657575997) (lf 8657575997)) (node (lf 1925351) (lf 139650862661696) (lf 1925351) (lf 1925351)) (node (lf 9445881521099734106334) (lf 7010528434717234380808) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13892968591) (lf 3162411) (lf 9445795893325266255886) (lf 13892968591)) (node (lf 35737416622121) (lf 1144021519950659638) (lf 8781587031169715273788) (lf 35737416622121)) (node (lf 7181279307) (lf 819747499211669544) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1080969471202000960) (lf 16040943787) (lf 16040943787))) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 8781478931584518651940) (lf 7969822186296669536392)) (node (lf 31339772715033) (lf 6420223625954293252120) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327135043605) (lf 927843783054671916) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186161) (lf 846754800841752590) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 88859811120682653817520134) (lf 3473791) (lf 9445777892120896274470) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 9371846792941266337816) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810643) (lf 8265042160611307880494) (lf 1810643) (lf 1810643)) (node (lf 70926621139001) (lf 1062972120223285308) (lf 70926621139001) (lf 70926621139001))) (node (node (lf 1053944579064422562) (lf 109962102112300) (lf 8707718983484380266544) (lf 1053944579064422562)) (node (lf 9445602264933595545776) (lf 837756397210255390) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693637) (lf 131955220676686) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 8781478916191355863048) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8657838145) (lf 7674692286165279014920) (lf 77978150488493595035746308)) (node (lf 33538393350187) (lf 123156241842220) (lf 8560172052492199690288) (lf 33538393350187)) (node (lf 565315) (lf 837756400163045406) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 14228062292) (lf 16443580645) (lf 16443580645))) (node (node (lf 1450127) (lf 3178801) (lf 7010501419716539875348) (lf 1450127)) (node (lf 62126769446957) (lf 1008913531397734458) (lf 9445777904215524180028) (lf 62126769446957)) (node (lf 59928820162635) (lf 8855274917277769089064) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194637) (lf 927847084408291392) (lf 7584194637) (lf 7584194637))) (node (node (lf 3959644179) (lf 3539285) (lf 7674692301558441803812) (lf 3959644179)) (node (lf 66524816023577) (lf 7379454317788934766616) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704738771093) (lf 109956263641132) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926083956785) (lf 1062972117538930708) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 127005875314855) (lf 878294296514854936) (lf 6567833617236861780010) (lf 127005875314855)) (node (lf 69823216672815) (lf 1143997876692156440) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728715) (lf 1080959575597350958) (lf 1728715) (lf 1728715)) (node (lf 70926620893241) (lf 1153044112770859068) (lf 70926620893241) (lf 70926620893241)))) (node (node (node (lf 4765048839) (lf 3195139) (lf 6493920524759159963662) (lf 4765048839)) (node (lf 61026184060967) (lf 107214061273134) (lf 8707709977384637136946) (lf 61026184060967)) (node (lf 5302198343) (lf 1080950779504328734) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 7822320307239519846454) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013756563) (lf 3506491) (lf 9002866873271107174420) (lf 12013756563)) (node (lf 16174817457) (lf 1008916280780783688) (lf 9445831948510564352062) (lf 16174817457)) (node (lf 100949364644900102929465358) (lf 1080956277062467624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574767) (lf 8855365006862502707272) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 4228112407) (lf 3514795) (lf 8707800041680603316260) (lf 4228112407)) (node (lf 34638710399019) (lf 1143997876691894296) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 1008922871206674476) (lf 1777863) (lf 1777863)) (node (lf 132507057856721) (lf 1071972720797663268) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31338833174537) (lf 89620399194136) (lf 7010609518202224869418) (lf 31338833174537)) (node (lf 105015911309471) (lf 756691603917439006) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 1144009971320422446) (lf 1810645) (lf 1810645)) (node (lf 16846250171) (lf 6051171642093026263048) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 79791760605869319544422404) (lf 3178773) (lf 6789167509130851991566) (lf 79791760605869319544422404)) (node (lf 105015240155307) (lf 13423108168) (lf 8707746009480191049784) (lf 105015240155307)) (node (lf 44535120437257) (lf 11274649640) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 8265006138411358617658) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10268893331) (lf 3227973) (lf 6567806592340562624548) (lf 10268893331)) (node (lf 34638441930803) (lf 1008922871206674499) (lf 8781713156148537688168) (lf 34638441930803)) (node (lf 53331750412361) (lf 837765192095219756) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 1144046255204073548) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 158336117375006) (lf 3375473) (lf 6789194543922755797030) (lf 158336117375006)) (node (lf 138001260109995) (lf 113259898847256) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901717) (lf 116559910174766) (lf 8120901717) (lf 8120901717)) (node (lf 16577896691) (lf 1062942977796235306) (lf 16577896691) (lf 16577896691))) (node (node (lf 128104447402149) (lf 1008893184392323102) (lf 8707800044979138199594) (lf 128104447402149)) (node (lf 35738356260913) (lf 86869472018462) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564942032) (lf 123157785346106) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711704186097745982) (lf 8781388844198808289288) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1171471) (lf 3195173) (lf 7231970431693979353102) (lf 1171471)) (node (lf 131403384938639) (lf 17046986878) (lf 8781505966376422457404) (lf 131403384938639)) (node (lf 128107668971721) (lf 113260972589096) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 1080966173204283450) (lf 1925227) (lf 1925227))) (node (node (lf 3825410057) (lf 3408207) (lf 8560081973902582349860) (lf 3825410057)) (node (lf 135801968418983) (lf 711652306961285144) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101206729) (lf 17046683692) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946225) (lf 1144046255204139120) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11275640994) (lf 3375485) (lf 7674692302657953431590) (lf 11275640994)) (node (lf 35738356244527) (lf 837753101628162072) (lf 35738356244527) (lf 35738356244527)) (node (lf 761931) (lf 8264979110216524578862) (lf 761931) (lf 761931)) (node (lf 8121147507) (lf 1098994319367241776) (lf 8121147507) (lf 8121147507))) (node (node (lf 6789194545579406164104) (lf 1080956280485314600) (lf 9002839867066505691184) (lf 6789194545579406164104)) (node (lf 106115691421881) (lf 10603823134) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925315) (lf 131954818023496) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 7010555456314998652936) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597587) (lf 70926084087873) (lf 9002857859474782650376) (lf 1597587)) (node (lf 59927477723179) (lf 13087211564) (lf 8560226095687728234544) (lf 59927477723179)) (node (lf 1663171) (lf 7600923336363444011038) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 139653010145376) (lf 15906676933) (lf 15906676933))) (node (node (lf 14027202703) (lf 3309873) (lf 8707628896098669903892) (lf 14027202703)) (node (lf 11216124826914795126824) (lf 107215269232704) (lf 9445804925813288452156) (lf 11216124826914795126824)) (node (lf 12249052440094493458500) (lf 8265006128515753967656) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7315693613) (lf 9371900858127027437632) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671579283) (lf 3473751) (lf 9002857874867945439268) (lf 10671579283)) (node (lf 106115288719529) (lf 8855193843688383250456) (lf 106115288719529) (lf 106115288719529)) (node (lf 9003002018649834406036) (lf 1080973869248479276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225898279994892218925104) (lf 950356289404665892) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 8486322024707362447522) (lf 10200834072) (lf 7231916403891613597738) (lf 8486322024707362447522)) (node (lf 96114251527134608856825886) (lf 8855392002071987912728) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1663131) (lf 8265069182209072152622) (lf 1663131) (lf 1663131)) (node (lf 113643491687329514818043960) (lf 1153025966802100286) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 6789140487533087719438) (lf 13355786375)) (node (lf 34637770743847) (lf 1080959579020197934) (lf 9445795913116475555890) (lf 34637770743847)) (node (lf 13893181639) (lf 8265069173412979130398) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 1144014369366573110) (lf 16577847527) (lf 16577847527))) (node (node (lf 46730922074117) (lf 3162431) (lf 9445795896623801139220) (lf 46730922074117)) (node (lf 11289668611578869858322) (lf 1144024269602144328) (lf 9003056050843736145988) (lf 11289668611578869858322)) (node (lf 131405666967755) (lf 8265096200508301541416) (lf 131405666967755) (lf 131405666967755)) (node (lf 61029808201775) (lf 9371900862525073948744) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 105014031999119) (lf 3309923) (lf 9003056033251550101540) (lf 105014031999119)) (node (lf 67624059232307) (lf 7084333434206809341976) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023635) (lf 1080987063388209196) (lf 2023635) (lf 2023635)) (node (lf 132507057660081) (lf 950362886608748582) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 26940786647049) (lf 89620801224734) (lf 8707709972986590625834) (lf 26940786647049)) (node (lf 140200551866527) (lf 8855193846986918133790) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 12214435894) (lf 778271) (lf 778271)) (node (lf 8657936445) (lf 6936615357632695353352) (lf 8657936445) (lf 8657936445)))) (node (node (node (lf 11342520455) (lf 3490073) (lf 6567833601843698991118) (lf 11342520455)) (node (lf 97318524477583) (lf 13825761358) (lf 9002947957855609290808) (lf 97318524477583)) (node (lf 99135754527527676485877828) (lf 7379481348182792060968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205353373736) (lf 7600959380553625829434) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10671546515) (lf 3375433) (lf 7674611236765148987428) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 116561319755860) (lf 9445831971600308535400) (lf 93696104730989123407855638)) (node (lf 62127843418185) (lf 1080959575597105196) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452463) (lf 9371900865823608832078) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 352291) (lf 3482023) (lf 8560081975002093977638) (lf 352291)) (node (lf 9224227824150619963546) (lf 10201530392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288921) (lf 139649654702126) (lf 6510288921) (lf 6510288921)) (node (lf 16846315699) (lf 1098994318964588586) (lf 16846315699) (lf 16846315699))) (node (node (lf 101716168335497) (lf 1080971123556745246) (lf 9003074050948594499626) (lf 101716168335497)) (node (lf 4362592305) (lf 6862972508620426952734) (lf 4362592305) (lf 4362592305)) (node (lf 942183) (lf 109964048269376) (lf 942183) (lf 942183)) (node (lf 141304358985967) (lf 6936723444023752441864) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9961593105864873598986) (lf 3326245) (lf 9445579720543152078862) (lf 9961593105864873598986)) (node (lf 8781505959783715651726) (lf 878307492667850806) (lf 8560172059089269456956) (lf 8781505959783715651726)) (node (lf 7969930299079227113608) (lf 11275272232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7181262891) (lf 7822320312737077985344) (lf 7181262891) (lf 7181262891))) (node (node (lf 101715094462613) (lf 3539279) (lf 9445525689442251440164) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 7379409281792660979736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 927841584031383596) (lf 696403) (lf 696403)) (node (lf 70926084202577) (lf 1004399483054063624) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 15302172834) (lf 3473789) (lf 9445579733737291612198) (lf 15302172834)) (node (lf 35738356211743) (lf 864774699392434200) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007699) (lf 7822284274044454305838) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 1062965522885083192) (lf 8523800631) (lf 8523800631))) (node (node (lf 8560118009301034107016) (lf 95668450738220) (lf 7674692308155511570480) (lf 8560118009301034107016)) (node (lf 141300197744825) (lf 131951999451166) (lf 141300197744825) (lf 141300197744825)) (node (lf 1597603) (lf 14227767372) (lf 1597603) (lf 1597603)) (node (lf 8658083905) (lf 9445525674049088651272) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 4630585349) (lf 141303419248833) (lf 8560226073697495678984) (lf 4630585349)) (node (lf 59927477723173) (lf 13087653934) (lf 8781695110963702595632) (lf 59927477723173)) (node (lf 97926681079912863791333380) (lf 864777997927317534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 7084387493895012302902) (lf 15369543845) (lf 15369543845))) (node (node (lf 14027202697) (lf 3359031) (lf 8707655917696434176020) (lf 14027202697)) (node (lf 106114751783081) (lf 1008913531800387648) (lf 8560226103384309628990) (lf 106114751783081)) (node (lf 12249124504285802504260) (lf 900812289551695912) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 131957302051044) (lf 1080969471739166784) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12684845205) (lf 3440987) (lf 8707718976887310499876) (lf 12684845205)) (node (lf 864792845495894168) (lf 819738698689380376) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 729159) (lf 131948912148524) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 1004406082002976804) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1384489) (lf 878301993096364056) (lf 9002803834970951778346) (lf 1384489)) (node (lf 140200686117051) (lf 1080947481506611224) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321749) (lf 8855392014166615818286) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 1099005860212703315) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3227913) (lf 8560027918612425900046) (lf 11208417415)) (node (lf 61027123585067) (lf 12214255651) (lf 8707709980683172020280) (lf 61027123585067)) (node (lf 8486430125394151096454) (lf 8855392005370522796062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 9371900852629469298742) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 3350935) (lf 6789149506826970382372) (lf 117108257235091)) (node (lf 133602945163411) (lf 123158389325900) (lf 9445831951809099235396) (lf 133602945163411)) (node (lf 8191291231262545068174) (lf 8855446054063609479208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110620845065368920025317422) (lf 1008919572671742028) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 999903581552427150) (lf 3228009) (lf 9445795905419894161444) (lf 999903581552427150)) (node (lf 105016045559987) (lf 7822203197156533583896) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826967) (lf 1144046255204073516) (lf 1826967) (lf 1826967)) (node (lf 141303419117745) (lf 950357389318963242) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 57727112224777) (lf 10940039198) (lf 8707718980185845383210) (lf 57727112224777)) (node (lf 140200551768223) (lf 10603560990) (lf 140200551768223) (lf 140200551768223)) (node (lf 1826975) (lf 131953610063926) (lf 1826975) (lf 1826975)) (node (lf 14020102023849557327932) (lf 6125057697579801018376) (lf 14020102023849557327932) (lf 14020102023849557327932)))) (node (node (node (lf 110512261111943) (lf 3440927) (lf 8560081961807954444302) (lf 110512261111943)) (node (lf 105015105904807) (lf 14227767363) (lf 9003056044246666379320) (lf 105015105904807)) (node (lf 128106595147973) (lf 8855220874082240544808) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 1008908577555447866) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159239) (lf 3490121) (lf 9002776810074652622884) (lf 12282159239)) (node (lf 101717107957927) (lf 123153356161091) (lf 9445831974898843418734) (lf 101717107957927)) (node (lf 12396716473473078771784) (lf 12885426220) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8855513644349823500462) (lf 1144027563506466894) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1400995) (lf 3408249) (lf 9445534697741017825318) (lf 1400995)) (node (lf 4362575931) (lf 8264961083723387158552) (lf 4362575931) (lf 4362575931)) (node (lf 15101272277) (lf 819750794793762862) (lf 15101272277) (lf 15101272277)) (node (lf 8121131093) (lf 950362887279837232) (lf 8121131093) (lf 8121131093))) (node (node (lf 97318121808009) (lf 1144021518340046878) (lf 8707664940288851722288) (lf 97318121808009)) (node (lf 4362575929) (lf 7822203200455068467230) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 123158187999296) (lf 1990885) (lf 1990885)) (node (lf 141304358887615) (lf 9445480638052814864392) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13892706439) (lf 3260711) (lf 9003056021156922195982) (lf 13892706439)) (node (lf 26941189365801) (lf 1008913531129298998) (lf 9445615774628938547260) (lf 26941189365801)) (node (lf 8560262142083443753096) (lf 7379517376979811090472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 927847081589702720) (lf 15906726059) (lf 15906726059))) (node (node (lf 828746454143238280) (lf 3260753) (lf 7674674287159932289060) (lf 828746454143238280)) (node (lf 35737953558569) (lf 8855148807692109463576) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990867) (lf 1144014369366392876) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 950349690858405902) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88858040197222780681601030) (lf 3383707) (lf 8707908129171172032550) (lf 88858040197222780681601030)) (node (lf 69823350956063) (lf 7822320290746845429784) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 9371810776238875213870) (lf 1007643) (lf 1007643)) (node (lf 17114783927) (lf 936852082156765244) (lf 17114783927) (lf 17114783927))) (node (node (lf 90068884532267569981440010) (lf 100066497314860) (lf 9002857881465015205936) (lf 90068884532267569981440010)) (node (lf 141300197728433) (lf 8264961087021922041886) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852597349) (lf 17046683724) (lf 7852597349) (lf 7852597349)) (node (lf 70927023743073) (lf 7674674271766769500168) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1105927) (lf 1157564758318907584) (lf 9445777875628221857800) (lf 1105927)) (node (lf 34637904994347) (lf 878304193596047406) (lf 9445795912016963928112) (lf 34637904994347)) (node (lf 125357748953282) (lf 8855337962174994251806) (lf 125357748953282) (lf 125357748953282)) (node (lf 7047274535) (lf 7600923349557583544374) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3277113) (lf 9445561709443177447444) (lf 10134659219)) (node (lf 16174686383) (lf 1144021520621748288) (lf 9445777905315035807806) (lf 16174686383)) (node (lf 61028331806735) (lf 8855337967672552390696) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 1008916274136842312) (lf 1957999) (lf 1957999))) (node (node (lf 1810621) (lf 3408225) (lf 7674728330355460833316) (lf 1810621)) (node (lf 864792845495894168) (lf 927825091356885016) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974871) (lf 1008919572671741996) (lf 974871) (lf 974871)) (node (lf 141303419363537) (lf 1062939679261351972) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 57727112241189) (lf 107212584878104) (lf 7010591503803715354666) (lf 57727112241189)) (node (lf 106115691307167) (lf 92369580261406) (lf 106115691307167) (lf 106115691307167)) (node (lf 761941) (lf 1008901982096457774) (lf 761941) (lf 761941)) (node (lf 17114816755) (lf 1153051255569743955) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40134926082057) (lf 3162383) (lf 6494001589552452780046) (lf 40134926082057)) (node (lf 61026049777679) (lf 12483584058) (lf 8707718987882426777656) (lf 61026049777679)) (node (lf 40136939708425) (lf 9371954882630858309662) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 9372026953419035902006) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1237015) (lf 3522881) (lf 8707610890496253411364) (lf 1237015)) (node (lf 1089971177395601554) (lf 954876383787122766) (lf 9003074071839315427408) (lf 1089971177395601554)) (node (lf 1712209) (lf 9372026945722454507560) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 1080987063388209228) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6510092319) (lf 3211631) (lf 7010528451209908797478) (lf 6510092319)) (node (lf 138001394393259) (lf 102264782405656) (lf 138001394393259) (lf 138001394393259)) (node (lf 9076798002143725928598) (lf 105564793733166) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107209818288) (lf 950363986388828202) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 57728185999369) (lf 878307491057238046) (lf 8560172049193664806954) (lf 57728185999369)) (node (lf 9371810785588483047582) (lf 86866519228446) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345441489) (lf 109963645616186) (lf 141302345441489) (lf 141302345441489)) (node (lf 2089087) (lf 6936714436824497684488) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261243017) (lf 3244321) (lf 6936804512115580141582) (lf 110512261243017)) (node (lf 131404458746027) (lf 16107462768) (lf 9445795916415010439224) (lf 131404458746027)) (node (lf 128107132035269) (lf 102265856147496) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 954865383637680186) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1677910025) (lf 3440973) (lf 6936768495413189017636) (lf 1677910025)) (node (lf 135802505339063) (lf 131954482544752) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353743) (lf 14227767340) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 9372026969911710318676) (lf 1974385) (lf 1974385))) (node (node (lf 10773348923201055662114) (lf 3506553) (lf 8560118003799113007142) (lf 10773348923201055662114)) (node (lf 12953559227) (lf 7379535382582227583000) (lf 12953559227) (lf 12953559227)) (node (lf 15101272217) (lf 819750797746552878) (lf 15101272217) (lf 15101272217)) (node (lf 134706416615636) (lf 1044957720908464176) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 128104447385737) (lf 864783498371137576) (lf 7231952435987167510576) (lf 128104447385737)) (node (lf 4362543153) (lf 100066161770526) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 13422395464) (lf 1990887) (lf 1990887)) (node (lf 9445881521099733975230) (lf 8560054936911655288840) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 96217938911367) (lf 3195179) (lf 9445831922122285285390) (lf 96217938911367)) (node (lf 62125695688745) (lf 878307492936286266) (lf 9445669817824467091516) (lf 62125695688745)) (node (lf 99740291179273090748661770) (lf 9371765736944066543656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 105561169952832) (lf 16846250155) (lf 16846250155))) (node (node (lf 972878684850667656) (lf 3391829) (lf 9002839860469435924516) (lf 972878684850667656)) (node (lf 66524279136297) (lf 92369177608216) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632900) (lf 1008908577555300396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 950362884998135822) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88859811120685952352403462) (lf 3506559) (lf 8781713119864653971494) (lf 88859811120685952352403462)) (node (lf 34638576082975) (lf 927825091357147160) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810635) (lf 8855337970971087274030) (lf 1810635) (lf 1810635)) (node (lf 70926621122665) (lf 1098994320172548156) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 128654538793122) (lf 109964249595948) (lf 8781505959779352690736) (lf 128654538793122)) (node (lf 1153027620231151800) (lf 7600896314765679738910) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 13825409102) (lf 7315693605) (lf 7315693605)) (node (lf 8658034785) (lf 9002839845076273135624) (lf 8658034785) (lf 8658034785)))))))
set_option maxRecDepth 524288 in
private def p40945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c9ef489792ee225a9f9c5a5021216dc064855f25c64c542e283eb07de4fcc09053e18b4e4f82a1bc6cd286550d69f38954921325dc4848520a8671dc43ba85f0a86316d4a0583a30a7a1f7a99ac4f3266950be2d884e50aba170245fc8c1117d50b61aa80ab024150ae4be88eb929e23aaa14c7570f19509e31e92caa84b13ac2e354238b6e0ebc97654218aa2507e31e8790a7eb16b41c593f4a83b0e441af83faa83704249f854198a96134c2de541789c612eaa0ac51d08a5504e2db94128a6b14d429e9413872a4bb29c2c4f327092176460885c9133256c44c484d92b62132a08c68725a922e645c8974a81f1b1c25a540d8b6a0e8c3ef85910265502e2da83a325c550263d0879f0be1501e11c91f4a80b16d43d183af0fc9500e03d84b68a1f13cc287450b89e6142a492c92712495006338871126fd4ffe2da83b70d921f8a9fec4330a7d4fee36686cf0be14fe63cd83570f6d4fde35e86c30be14fd635387c6a7e703fc01493dca7e316dc1cd80d502654c6e069931aa7df1694090489d918222729e7d3cf11fd4fb606393eb819600429f4c91d27cf25dc4ba53e58b5a1dbc1b887c4a7c704442db92ed069a033c06a82bea7c302ec09053df8b5a1dbc1c487c4a7bb02d400853db885e11d29ecc96b12d1240648087b712b625b29ebc8ff27ab25ac46853d392b624021d3c3a701aa4bb29e1c5ad0f2e1fbc9e187c527a325a49e7c96b12f14f3606480faa797189c3ee5303a60625a29e4c0cd01f5216e493885aa78f2494493895e917325dc45c53c5819a1ddc17653c38fde4f063cb87b6a77f0324976469d8b621a720b0c01d02c14ef62ac85a70a194eee12d9328a7730114438c87112c620ca9dbc6350c6614fa9dac67d0da94ece3d193b18eee1f7a9d7c5f70efe191a9b4c1550c6a4da2053c5e50bd2029c16053ad8bd217740168190a75719dc9d4c6050d35213e493884ea74f181432e53a584e24e8e33e820182ae08029d0c65d1283177c3ad487590ea1f044a989410d694e7e3068695273b17943ad534da69a219a9c9c62d27254e6e36f8698a7331e143748646a72f19dc0ff53718e521a62173c1590e9a0b9c9b88192a72b179434a5393806606529c8c7290c0a18b40e6865ca69705649a5538f8fae206a9c6c66d0472018c0fa538b82b200429c4c24f0c5a07349a7538781460aee0ac82baa70b168c287538382b21d2c15f538182b21d3c15f48c9923623229bfc6050d254df61f681c9049a0aa20b2c14b02c94dee2eb85e50d354de614f8698a6ef18343ad5375886600429b9c40709fa10620afc14b02bd4dc600482c2a6df056415e85e504014db60a5860102bd4dae2ac853ea6d300e40c95367911624de4a98936a6cb19c434a4113822600429b1c61126814d86305934082df059c0a9816f03d9208e4118006a6bf096401981ff0bba06520b7c60b02dd209e4138006a6bb19fc2c9535b8ef20a4a449d3470d3521464b18892906320c442853598f0631ba9abc61102d14d56316865c8847102c2115353807214fa9a8c7d70da9197e313865ea69f00cc0c8534d92ca2222101c18f0bba080a0b4c15302d14c9e0a99326a697028c999534992c621c20b6c1530c2a05b2498c6270cb920a64148874905b1744416893090c3250c43053478ce619d42c9477990e2258c443418b8be200440c585f100221de443ec0d705e1209643e8825110e0a3a43fc96510fd4d16086834ca68718549a0c15302dd4cfe2058617083d4cf633b8200a677054c3058168a673258c43e489590e6259444a53378ab24cd62d3850e918f254c46353338e960b02998c24703f5059e0a9816682d7054c30b816a90d3254c434532f8bfe00640b2532d8d020802995c6770d354ca633e81fea64f0af42eb816e8d3b168c2ab85c28d331a642ea869ca64b053c012823102f5214e4bb8852a647189c32d4b01860a0bec1838b00983f4c8c60f92c90dc64b3a991cc1f25994c86011861f02f5312662486411a21307e60f86f50dc24b5a60fd2d10dd24b525d8c1ed03ce182c32d4ba597622e94610863f183d23564a788d4a63f16c42ae84e70b852bde5778af70c7a2be298ecbe517e218f45f7531b80e64c525d8d31b176218f45d7531b8c82190c62046658e62198e33285d30cc54c662d884f30aae14fa98bc1a503323f0a98ac10902614bfe2d992fea62743a424590e4a623118c22b853ea61f19f436b47a58cfe07fa23bc3510f4e1e942f8447188ee149c2384509881614243098422a61b054c30b816ea61719ec33c8592a613042c00853078ac203fa982c91f0c9f25ac47f464d8c9e172c326530392d6247a980c47b091d23b62da853f0f9a164a417c82f11d94bfe21784baa5fb1e8c3f052fb8f461d3c16052f99f963f8c0d48fe88db719f410146d98db6177436c52f790b6249c4bf48f383f607fc086867f02031a042c940f7820214ac07b434b918a25944794349869616441a452f58c3a19b435b52f384ce0652978c6070cb54bbe2ee85d30d2d4bb60888132a5d7299453185f0a5d31554180878ca5cf1bac3729280a5cb02ec96fc0f901f6016418c45658aca305c749813d16dd159696f8c3d02762e5228ac4ef0a2a159428152e3821204ca970cb4f1bb60be46dc52df828204fc57c52dd8bd217540b752db81460afa96cc14b02c1) (ReplayFast.packedGroup 6 0x25429eac44f27aa1232050c0a10261537604494b12629536e3b494d98f2e1f12a6bc13102220eeaa6ac52b2629534e4b687b6a9a3169ca67c50d0a1e5336309841e8ec7512427f475d8ec6175c3ae54938b4a170aa45c76d0a9213bc3ab859f25d225544ab89090c9e10fc27f534da5b24d3414a546d8b2e1ffc3ab85bd260a140aa35c0cf01510cbe19788b6a83f2024a0f543f8f3a1f12a0bc7770fbd4fd6304841e90fb061443e5329a6521e229afc7ff265f1d5c97453298a3a113a990c63d10121e4a98bc47b09454bce35383870f914b9635284a29fab1e5c9fa497781ae25ae017853e92cb03440084963898a1a1c24684a311ca236a05bc55b016d256e2d8943e92b3156c97249538b36522a4a7c7f128d523ce0ab88f2928b1584a4949438ede51b247fc7f111fd24f626d8fd4927716cca0b41618c060582101c157040524be0ab935e925b055c994492b83464c5a493c1ab2641246e0a5932e82ef05340bb48c182aa4bca158c15105610ace0a882b2855f0544157417b829a05ea0bfc14d02fd05e60a6817883eb053c0fa41f7829e07da20bc407082d106620384188a0b13bc28244a58b561292281c4ef0a0513fe27784fe8b7b16a42de47c58b5a1f12095c5af02551f1e2d687c68f8716b43e147cb8b5a1f2a255c5ab095512a62d584a8894716ac25144a78b56129a0b1c14b02c505760a5815c91532304454490f924e243a466c9271199235e49388d6906f254c41b491192ca2442413c965104d23164b288c490cf259443348e1929e238246cc95b11b124364ad8958921725ac48548dd92d62372441c96b110522de4bb890c914325dc450447f916e11fa216c8b70859246645b8944922f22dc49d48fb916e23ea465c8b7119523e648d88f890c7246c43148459236211241dc91b107522ce4a188b2913f250c44f4849928621222e8c9630ba1208e4b18822922b258c49e48af92c622ba41fc963107d174649585d0922724bc2e84911925a17422bcc9170af1243e48c8578921b244c2bc490b922a15e2290c90f0a4123664868520919b2444290482b9216148223fc8d908fd10b6466842c800f20ac003417d8c3e05340be54198b525062a65c34103f553260849485819204ca3e4c5ad0f914ba63b692e8a79716d49e553bd8ac25212319c4f327790b9e31982e6a72705549c9538d829e4e329a7c155269d4eee0ab93baa63716dc98d53158b6e4c52999c15926651e960ab87a4a5fb16d497e52fb82b24bea36dc1570db510862058420815313e4054419382aa064a0cac155032907ee0ab81fa8b8f16c42e345c38b62170a2e0c5b10b8106460aa8190831f05540c7418d82aa0632288c4f30a211436279850c8907103c241441d8816107220fc40b083d12de2d984b68b9316c42e44437881a10da0fec15703f907fe0ab81fe897316cc25c44b58b6612d225dc5b3097512f62d984bc8fcb16d43f247dd8b6a1f723f0c5b50fc10b060ac82c08587056416142bf82b20afa15ec15905794b6e0ac92da826f16dc09b41318b6e04c2099c5b702651f7e2da87de8fc716d43f1533d82ae4cf29c4c15527114cb60ab932ca98f00449ee80c701f150962d29424a98b16942e2c5b10aba1712a61c5a50b62157427285c2827316dc09c54c186c64b8e2db92e2a97f183ca0454bd8b6e4c6c0428011019e4c52a5dc4d10d0e4b02a5cc42f09ba11d2a5bc009017952d603c8111075604d62db8134a96750d43c654ab8b6a52aaa58c0cf002152be2ef865ca95b166c3cb8769291552ae06a83b525c552a606182d2a7971dd49e554a78b4e0484a52c0b90021528e29e80faa94316cc217853e816f03ec07f80b7288d252e208846e91a7252c469549f92e2238e49388e2a93b24144b8549b884e4c0422893d5a7aa2372a4cc17322dd525e9eb844ea92b11c423786070c561972a49c4e900b603e4a48c53b08e9522e2a687ff2915523e17f876d0f19523617587b6a77f16c49df548b92d21edaa44c9570f1122fe45f83e4917322e41f2548792b6234aa42c0c900b603e2a41c4c11a2952063c8895512eb25dc2d689750f8951fe3ce85ad06fa1dbc3e254258b625092a01c5b7085e1374a01547d8eda1e429d8c5b7076a4ec2280c4ef0a0151ee2d885c4a8f318fc3218d0ea8ef109c22954758e1e25644a5c95b129551ce02d84e901314ece2da93b2a8e306fc7e4546f81ee503e07c80cd06313f56217940e920b249c4824fc7a03a3f1c0cf8fd491cb25dc472546b8b5a1da4a35539782ae4e5aa36c38728c551ae353870d0f9251a69f38946929b253c4a65467875e16d49df54658b6e4efa976c5b725d94be68a781bf25f1518e0b982d2a8c3136c97f488592fa253c44249698f1a0bae1758968a8bf4f6445d545da8921e32a2dc6c91041516623c859291ff167c47f42eb92d6255a174c2e90a7a0baa47fc7970ed213bc2a3875711fd515e40983fea82b50543c45455817603342ad80faa8a716042c1834ca8a313bc3ab8502874f16dc1d3544f80ea02629d9c3a92765513602d9306a89716c440b942491ff140c47f890512d6249c4ab897912e21e243e186e10f6551263278956a88f01340085445854e1012a21c5b7021204c498d808d28834f7407c543f8b8e023c200543d8ed24f0a99bc4f3266d228e4b588a2a87713bc20984fea873)) (q (ReplayFast.packedGroup 6 0x18f46d65627921225543c75625913225eca3f53e9a7d216f2b11c0c501862be2b10c5470aaa2e3222cc46708b214fab0fc62b0c5214fab0ec6d304d9586e2cb8502a9cf167424994e70a05586609e8c40ac2f2f1cb0ac13d164957fe0a7820502c157d61058211233125d64ba85bcabd757ac40487f31c2557ae70587f11c1d578e5f58fa59c120e246d94bf9abd6578c18a80ab061e0bd408e80bd013e504c5fc83ef1f4a3af4aff947b0b8e4c7c2a084e11c2a16b46dc8e0717e237a46ff84ef084e4bc27d2c31517f20fbc1f695eb2bc60c3c17a810d06be02f4051811d07261d7427c80ab2bea0d449cb88f31f0e3e8c3d88fa4abeb1d741b18795068a57d4afb8def0b4257fca3d944b263e150470487c512f624343c896119c0a583631e8de2abeb167c2a387572bda4a4491191d50ed21db41038cf697f30c5405e809f28260474af595e301560c3c17a960d17f258442cf85472bea57b4a25931f0a3a1da43b68e2b1c5e38fc267863d292d58467048b491b66155409e94391c0625eca25931f121a3814b088de297f32fac2cf8bf8ac27104c28056118c7a51f2b06ce152c1a2fc2b07d49d278158365a7960b827a381c6dc8e0d2bb633941c4944b1bd2107434c8df52c131a44949c4132525581e08e88f29d7b167c2d08ebc97f3581c3b4876d17f1581e2a395ecabff0e54aff96059c1a580e5a79601827a2fc2affd5f52bfb380c5f5813d169157ee3cb95f9a9661f12afbc7690eda38daafac5472bea57b43b4876d16ba04f45fc55f58a8e57bcaf655f3924a16f2af8c78d278f4f1c2de4b5d8ed21db45ae55ef8ed21db471e55ed8eae54aaaf5c31506be0e5cade80a3017957a63d195bd0fbe579e3a692daabc7578c3f3831506be04342008297017a028caf2c34d0f4a0d22af1c11d072e573470a87eb0fda3844a258e0cabc3104cab955df89be171a199c2f5169e372c6dc8e151c0e1e6c1be80c30b5a1dbca3f84ef0a92167c4bc897b12fe193c426889911b2249428080eb059e10fc6f495df2bb60ccc0848bf0abbf15fc2d28e0d1bea16f409e84c317e2500c6ff43339c0e13bc6e58b4f2bb62fc42db95d507ce0fbc1cf80bd09f2164c23c890f06660cb48da95dd8d0207f2aedc13d263e38324c0c3f528f5227644e8980abb3151caebc7570b3e54aaaeac1332ba7033c05e55d19c12151c3ab859f2a56573e3b68dbaab9b1ff43f487ff1c26512c7075505a8f60f9c2958132a85f1f9c5a78db91c2a1524061859f0b5a1dbc3f587ed1c223834a178de90b8e13bc26f8df51bfe104c2139504ab974ba4ae4d43528fd571e3ab8db8ab8b21fc44455c392ae4f643db83550241570621784db08e956fe02f8313019a4c1aadec10d2b1d56ee211846cab731b243f155b78d921f824bac97512392ee61808bb8ab6b18b40ca55b18c7a56c2ad9c54529d1564614b9590ab6309d438755af8d0e124a461c5d1118522c648888b1071956b6a8984a8ab571e741c087c4ab5300f40b881ecab4f103c2c955a58f2e1d5c9ef55a38fda34e2ad0c3972b3f1b2497e559d887a1e3aacdc6c70969566629384b4ab2f104c93655958ed21e32ac9c6710be156460c081ecab1f1e8c1a6558d8f2e1da43d987890dc21f0aac5c3090c7e1e4aac4c6d10fc9561e1ce94090fbd56160d791e8ab07232c4375099a41a13f484c55818fce55e2abfc55f2af155f6307841eaaf710dc29f55798b4a51eaabbc9670f6555d627f94e7092d55ce2ce930129ce13faab8c8e312fd55bea248788aadb1e6c45b5563921a521c46c879108a602fc17a9562aad723344af52f1818a50e43b788d912f525ce303894125e122a64548972a8231a64a0855698e921d6aa68c0bb0ab65342ab3d53701f155963d187e4aac700f407f5561885e12d2aafc0cd01fd557602980cb01f1556e48694872651556602d80f6aaaf11ec45b55558a5214f407c55538c261082aa8c427262d537e2cb8543099a104ca6f407f80fe0042460c0331181553e03d8098aa9b016407b554ba6364f72aa4c05901fd551e3b794d8aa8b104c95454f7a90e2434a7b46178c2e108aaa1c0c92629550629e80feaa7f23ac491553d819203faa9dc31901fd54e62b98492aa6f032ca6355358a5e164aa21c0c9288554ce20887510a1554c629c84bcaa5f0ed4099552d91d625f43e4552ba8ba140aa94c74f25b5549ea4e87b2aa4b16b4061876f119a25fc3e15523894650ac3e155218a7a04caa8fc55d0b855476343951b892615cc3d955198eee0ed43f2550d8ffa1e5c3b4950caa2f0ebca8ac7a30fbd539608687a329c9544e4758858a7fb00c49fe55118d4e1f1aa87c7970f85543635287c2aa1715cc3e15509a602238429054f38ed21e5c46c88cd12f625b44af94f2aa0f1e5c3b487c2a7bf4f7ca1a92e8aa0b20ac32784feaa07044409c55018c0e4bc42ef875888ab1154a7fd3d709fd53f6a1987dc89674c2c2598482a8fb0c04a3e54fb885e12daa7cc427094953de3ab863d282953d62d2931e92cb035c4b254f38f861e243d9869f0c6e1a0c39e54f18f2e1eca982d30509fd53be4ab94ed91ba124aa75d42b094553a62098501091a539e4708902a9cb1f742578592a9c705c40f554e1895250ac3e354df8a02193c48f85bca9bb4c6ca6e54978b3a104ca4b850092a3128c384882f905e) (q (ReplayFast.packedGroup 6 0x58a608780cf0265588e2f58010a96352c4a055611ab06105ab05d4132bb657f60698010a8d7043ca3555db819e504aad2c78d05d61ef2ab5c109024154163248045291720ec49c542f8f4614d43ef540d88f6129a972c2bf06994a4e2c687e0a4eb034ca58520b899e11ec21392e49d9f01e409a4d9ba896138470886a51bfd254634c92d4905b13842e348278a8e15445bb44e5902a13923d7c39304e11e3e96780e10cdf0794812463b9d9e1aa46cd4505873e01e409b44e5885651ec23fc5290a56503222ad56b0f2110f62ae84e708e910ae2c1858107465484214c3a30fbd0546709863d1bd502b63cd86870f7101962ae84e50b91001e1998315032e1694a82942f2526254422a800700ca1f9c1f78815015a4c7c5f28b431bd61d5c3cd93de815b1d742ce82f50872104c3ab85470eda13fc32789570f1a02b43f48bf2815b0dec20e929480cb0c541999505285e4a4c4a88455032e001c3ae806507ce0fcc2d285c5083a02b45f28cd906f61d5c34892a128961a62056c5470eae104c2e384bf09424adc9059573252a1bf41bd8bef2bbe2fa2032c5a50b8a10742d285c7097e1714a2580651bce33643ab87fd06b24a42032c54708261d5c93a92b70f5e1282003c4550a8e1db417a875d000e1f9c40a87570f1a25549f3947f1bed001ea828be70eae16940328007168901962e28dde800f0dec08280c50b5e16942a384ef0eda2fe417a8505015e02b4214895511fa1e3c31c863b0b3e1e6c27f8407087a20ac46c88cd1216215c44d812b059e0b4c012806502a20ab400388270cde20b2214c37b020a03142d784ef0b4a0bd44298897121204ac16782d30812109c214842b02a213bc5fc859f0f3622dc0328007104e11fc337c8730cce19bc0bd821b044a07f48dc83ed232d1156a8285a517f24c7ca2584550b8e1f9c40a8be1167e56946e64f8f8f2e4f7a22ac547097e2f846df8dc9167e37042d780c50b3e1d5c31e87fd0826522c22a4951a85e4a4c19985a517f20c546e285a528964c7ca828beb1692584470285af020a0dec2aa87fd0f3651f44aa895727ce51fc70488150b8e12fc2708def12a237e42d083a108f63e3c48555c7821654962418592a527381c18a83332a0a16941878b4f17e24a4ca9285c6a5270ccc2d2830f062a54145f88b4f252654961f788152c163852949c5a5289613846ff8315066650bc70885a528f614a42e28de917f2372c3cd84bf2a0a2fc41bd8105169e15242779623084e549470a95c72b5a01a46a683a11bea1a6420e8687252556b6ad6812aab8f1a7c35487e307423532a92c7eb0d4a5492a17c30f1b720ccca82830f285e36caabac2a1080154162d2810902420fd4a82542f86660c3c17a8bdf0b4a2fe46d4931f0a8e36b4a1787e7102a205c6dd8db70f2e1da41c187c5286a58a2a17d5c70a8e16946d7859f0b8e12fc20984ff2ae6240c6d888e12bbe125c3438db697f304341af812089431674209957486670ccca17830f09422f7c1878315094236d4280c13d1679128618a8501106250bc5fc80ab05ea576cafe80c50b5e1db418a82f509de167c3ab95d90a061ff43ff88fd27a6214c48484251b8e2d2c705879b020a0dec28285790256379423c84a100ce13a425b8dfaabb72fac3b695d90ffe2fb2487c90f12e10cce1998815062a1694a3d85410b8e12fc2e2942f0a0202ac18782f52bb60e84a2584e112a2167c3ab85030c9e255cb13931d2c5e379c6d68b430ffa4ba2b17c5af0c7a36dc5a6876d018a14124a8d44b1bc637e470296111bde351c21386a90ffa1a1c23d8950ac4f1e4c3c787fd0eda36daaedc333102a0a8408d8400abab138404155d38eda5762ae8c37903e646ea280cbf90a02372aae6c6910f7114061998315015650bc3cd8b4f1c0e2fc4277859f0b5e041409e8e0d0b4a20542e385c50a0215e42708df508f637fa280cde9169e15249e98501082637d2a17c333062a574ca05433397f20c5418795cd0665212e32c84e908e10cce5a78e071b72167c70a80ab0a9250bc19987e70fd61fb43d58e111c1a16942e394c32bbe12fc6f48df5109637fa199cdcb01861524277876f0b5a02ac17a947f12f225ec4bf864f109a2364492850101d610fc1998de90b0216342c895db17e257541f785c51c1a16f4a018df5098637faa17c5490b3e3854055850311fa4f9ca17947f1b9550be3f68e0d0b4a50baae6d6272ba21694ae655d1ac4e02ac18a830f05ea57443b495d92c5e58cc2aa8b48ac670bd405595d10ed257642d28db328fe25ec48687912c23512c98f9610ac5f0bd405587692bb258cab13c30f17f20c5405582f51062589cb178da90eda575cb19cbf91b8958be18783150156589c41882f52ba21da4b17859b2bda36cc17a80ab061e0c54b1388312ba21da4b17859b2bda1e6c1be947f12ea25ec25f890d109a22645a48791018603ac31b82d3007a11340b88de3054211c4b18d30d03d558be3b48db528fe25ec486878d2c5b1d5c701562b8fd21ffc73256278fd21ffc7075621840a084c10891aeab3b082c10691f281b3027c06c49619a9637240f98ce2920f017423848318a9a5882282c4ef0a0a23f4483864f121220c44ab80eb08861e3a425c47b29d1145603e80988a0b13bc28a85052c4e03ac425883112122584ace5627887e112cb1356298f22) (ReplayFast.packedGroup 6 0x23ac290489ba6362fb4027801f1be20fb41f7836306660c545a5830f1b6a030c706876d0aaa0bd404c86c31dfa3f7427184e91bf63794213889a9dfb0fb41f78e0d07863f740cb84e91dfa37940f59363267e402c940844b24e13bf636f871b0e4e4a2483591f322d6188c116935b02f5226e2d7817103060b4c6a4889b00d23bf44664fdd99c21a64705928d23e657ac13d83a11a9107e6199830f1b6a0c545a58a5d14b602cc279879917da169c150957519c237c47f3804f1fba0264801812103f20e240948e0f10261a64348906a83f340540fc9087869e54a41a441f99eea37c467088f3030607e4138871f1c161a2c9328697207b4d8c30281eaa02b3dd46708dc7202a0804996935ca02b469c0f98d49030609a2801c10d022a371c1bd900301c242827f3d309294d3f7603a80331a920e148f58f7522ca087447991a69f8358a4afe81369e0750cc3f1433387ce0fcc18a8b4b1c1a0c3c6da80b306be046c19948c380ea0042199cdc70f3633842d383550eda297452d84f32c662fb419988c3265a1d4428785250232295e9ae82009187371c3cd8ce106aa1db42aa82f506f6041419981f1265a0cd4452890d0f1a1fa44618e0e94a7013c00848c38b6a04643b5c2010f42164a199c37b066607cc6a4876b1186038484a8209040a42949b1908691873f9c104820520264d8c7e0476b839e19be0428268866704141bd80c305ea423419a918d01c222944538fdd1132216c0e782d30256019c11282691a9102ce1878333000e1d7433780b31c1a380c6da875711862fb4150876b07ce0d7c6708dc706f6429c90080e1202a076c88d8213040a4a8499e91b88ed702cc00388c317da19bc15082f51c060c3c6da8e0d0eae167c3b58e0f0eda0c54418875d1be233843488a53072e10043f388132bda569434c80e1243a4a8481082110252076c042903c94a733846e3837b14a60e846a481fb06b207cc8d94a53a4d228ee1ac8ce09187001c059866f1c1a380c1878db50ed6230c7074a378f361eda461c3a30f33297452d96328ed7167c3ab87e90f2e4ba44ab93d90f6637c4361c69119c102ce337830f0a9e02cc6dc8e070b2e1dac70a876f0fda1e5c09e8bf10f32230c4ba84bf054237d426184cd1bfe1b0c6f448c3861e36e41b1838706fa35346e5829709e11e66059866f07de298c53296332c011dae0598a6314ca19bc20a96008ecf1f7ca1b87e08c7315d425340b38ffe02ca28fc4db0d8e1d0220ad31b296102ce20a87570b2e02cc36f866f0a9e0c3c17a813d0a3e247448f892127ce193c9ec890d09fe4c849af958d2c4e10445ef8dad1b7618dc02e96392815147e337813d0a9e16f4a0c84bf09a2132c5f38ded1bbe0a843614415816619bc2a7859b082a16f42688dee882b19bc1878db30eda02cc2a7833305ea247c49088dd27b22434a0f84151bc511f6249849708fa230c20c44158b3604f45f58def02121a1c2688415024215fca01849308f637e220ac35506be02b46e240b38cde153c187851f1b66381420a8921121a4ba4059947c882b166c337854f0b7a37bc20a84cd1bc502ce28f80b31bc6105470244f186be100220aca5514b219bc199830f027a2fac084931b1096004421195db019e02a42eb82bc8167147c3aa87531c0a0a8c2cd866f061e36cc061876d14aa296452b8a530a9e16a419982f50c7237bc26685bd123a247c49088dd290e213409e8beb0ece03ac05984271bf2138ca1840b3921211442b684f1082a02cc42385d10d0a124a3b3c4391b66030c2a785a901c2110c2258909083a3c0a28fc66f0a9e0c3c17a81970b2e147c48f89210c9e4f64486875726be1e3427f85030f2628dc51d87670ed602bc3cc84131b5d1e662fc8649126624d42e888c50f32105c34287b2a86301ec8c2d4bd01311e3e02e80988a3f19bc09e854f0b2e16f425f830f0eae147c6db8bef26be0a844ab864f1be613fc20984c31bce37f4361c05d2a9d147e3ab866f027a153c2cb85bd097e1d7418782f50546147c27f864f12ae4ba43c68793147a28e45ef87650ed218dc6dd881307461f8c95b94310e861b0ca5f451f8eae1d7419982f50f1e5764858851f2c911e3e3ab866f0a9e165c2de875d032e02bc06e80e12c921e3c81285f9088a073c0ed91852272187c0b1964d8c92592e48b886eac93104415187570cde04f42a785970b7a12fc27785a906660bd41f783f5102659245f994f3109610ec5f256498eae165c2de84ef0b5258a497181090a76034c090857f2c9229a45338010ac9312fc3b4879729e61e344aa895727ce4f643e187b30d3e126c24584b51bd919be3ae8007062a0c3c17a8b4f16962d2459e88310b2e1db43ff87570f1a255c4af864f27b2249427f85bd2c922d34337881316a21e5c3d9848b168919be208884b16861114223866f259d59262688b44ac8f0e5420055738826109c2cb95732602237c46e9487123e113c3bf85bcac8b12fc26184cd168e2d0c36386590e81590e3ce897496bb2d74a3e5641809e4c22b1fc39502220d32b1ec09909d21072b1dc111026958e6295853b08e558de21a8077096d547610990cca9c72f9c2618be896bb0b4c31b94e296b30d7caba4b558fce16f448f892111ba4f64486878d0eda2d745aa88132a3a2d62b1ac5e50ebd212e02e884aac6758a4b17d31b0021)))) (q (q (ReplayFast.packedGroup 6 0x4f9c492884f01d600f4ac68363074604bc04c84bf0b7a15a42cc87c51bed5636aba96332b13176c2f6875aaaeb17642f5875aaae31da43b68dbb147a28e420a4ef58166169c5ac850b0ea211f46cd81f9061e0bd477a835507ce0d7c9718be117e2263c809c79b12a53bd618780b308fa3bd406185a716b2142c3a8850d0156366c0fc854f05ea53ac3b692e912aa257c9f38925109e03ac01e90132ae22f944258be717de53be2cc84d10b79404e98d940b28264c54809808929de3f9c533947f147d53be206846f149153ae5328a6317e23e4698d8fe696b311f4059852b1f2229945318b5917e13e4618780b308fa14ac77a876d0166156429585a71b3607e42a7847d0b520bd45ae901329de53ac0868be12ae2247449093e7121a51fc974947d17e61d4498e8511102602ac7c8557197ce553e2cc9529899a16f2a77c76d0b4e0bd41aa835f17c21e6c4a98751023614427c8c76d01862434426947d01d6112c2218f9111b153ae3b680c30a9e16a409080ab17ce166426685bd123e248446e890d109a51f4075844b0886123ca5ec56d11b1404e971931b2816504c98a850506c60f9c03d94bd1fce299c50a8a3f1496404c52754bd94d2285c5208a4d14a2404e3ce84cd06653bd651e8a3916b22f7a5aec5590a562f945238a4916b34b8c084931b07ce529a5aac15502a607aa4c7cbf10eda2f7a429c5e10bce1b5a31cc5d50dad15be0ca87750c621f9223ecd9b03f204f42b78d9b03f2166ca5e87ff10a603143b6847d0a9a02cc18a82f5132226545a8838928721e5c4bd8975121a226425f82a10f220b4c31b8171131e0f9c7f3804f013207ac31c93630e862d324c7c3151b3607e4a5e88530ade2d4415087ff287225e49ec88a30f2e0e242cd847d08022d649018355167e1ee458a810504120cd22b7cd9b03f252f43ff885308fa0c542b7898f169a2d545ac8b3f162a0dec344869925452d5618a898f0ade2d341f383a1072e2ca459f8b1503f61a643aa835903e646ba341c5a70a1515be6cd81f9027a0bd4a5e8d9b03f21ffc2a688530eda166c18a80b308fa0a8c5aa85bd124224343c88637123e4f6446e891d11ca03142d48b450ade2d1c36384e30e8115be4ca89910c6e11ec5ae87410e7613a43418b43091a109c22588d91dea15bc02787b906aa3f9a5aec69f0d92129c0348b2896ab04f4b228b449327196402e95c0931f366c09e81f890a7366c0fc8315061e14023aac6890d0e336a23ed4eb07f20fd41f78d9b03f252f40598315061e0bd409e8991132a3f9c0278991132a3f9c2d38b3d0dbe13cc27d881908fa0dec59f8b5d286511f62cd8b3d018a1db44c9898f0dbe1f9c2a685a90c72026425f85bd162a2d1434c8b55123a247c49086891f121d543a9889711ba2434809849712120b4ca1080170c4a11f231cc06700ea01dc5948b4709961aa42de891d10a6239431c812aa9d70fe41fa87e71b3607e4a5e854d01660c54187813d1322265459e8b4d0eda204c5a88fe70b360e243cb804f12ea12fc04c8077297f2d1c2618b44a97b366c0fc8315286f04f45a754338b4e2fe2990c15902ae0d2451f4d9b8166155c2d18315061e0bd4a3d87e707f2205440b93211b362d347088e1314c2297c06185550eda1e5ca1b8bef28720e249ef897b0ea2243442688990a16143c3c882d3015618dc0b880eb007a07ac98f933e9b370bd418780b30aae168ca3d8815102e4c846cd8e150eda155c2d1947b0fce1a7425f931f09c237ac6fb8e0128421684343847b29dd366e18780b30aae168ca3d8815102e4c8434e94331b3550de2ab85a328f60fbcb19543385ea0c3c05985570b4651ec40a881726420fbc34e84e10aae168ca3d87e70d3a50dc2739432a237168488d54378ede50844aa93e7286d52c62b984a2a86f5434a1c8a4f14a258cc5f454339bc250cc88d8ddea86716846ef53219b7236dc6dd941f1b624c842d08daea83f138434e53219b5e446e3cb86870aae168ca3d87e70d3a12fc23d950d12f223749ec911b0919366ea3d8817102a1f9c70a8e110ede1e5c6cd931f09c21f0c6f48df51bfe25f4475920aa23754cc3d950a788f61a9424995710f85429615e874f0e9a1f7a850c75b0c26143284ac4e90cb211d2846c7e90f2e1e34a1a87c2a02b1b243f187e10a521dd42c0850d0a1e184ca045003a636529a7eec67509053dde2ac8474888311044844efd83fe19f433b873e9137177432d479990260e8c20043338d62109c23d94eb0f9507e6199831516960c3c6da80c314ba296c05984f305ea07e4150889b0f322fb42d38fe7009e338420087e71c1a36d43b683591b8e04345fc8b5d1c1e20641c4943912f6226416782d3055605c41a4834d0f4a01d404c871f04e12d7608685b52b7a1e8c96d834f0b2617943a688f32b12120a44dc1f9113635241c98a3b1b8d226e1f78363062a02cc706830f1b6a0ccc0fc82a11696030c3b6855514ba296c27982f50436226c6e38397072a383c5f685a71fce37c40278efd26c61fa4a1c897b121a22645ae4efd99c21fa4348921f1f46081c47991d0913728ec0fcc1f907da0fbc199831516960c3c6da80c31c1a1db42aa8a5d14b602cc7f38ce11be24c6c0278bed0b5e226c033808900ee00d46fd8efd1bca156423a86591c161a2c7ee4efd88f613042138f77094a) (q (ReplayFast.packedGroup 6 0x1ed63da85690f793cd62a6946c9e2f19f4b3e4f118aaa5724a3e4f0d9e223c5c79e82111e193c5e1038f169e233d64788820b1e693dd69cb839326793c963038660912b22547928211042e3d92792cf11042a3c927adc60f08453c6678c8f7504223d6ab66c6c50d8217c2b65cc930eae3232b64c12918315b1e3588e86ad8b3b84777c7ed1dcd249e13281ec8a6f05640ab8350829b053449345338a6614dc0c1803a9dd33ba477756c38bba07fab60c1570402179c0084f17840a3c5a44acf7d1eb2084c78b417f912a05fab5fc2dd077d5ae616e96af8c5a063a159c745056555ce2a895729edb182c0ef81689e27074cb5c4ef1ad5e3c4c77881b71ed93c7641d886c9de71cc404c4ee99dd23bcc0d78f1c9dd306c477456bd8c62064ab5dc88d05213d7e1cc83fa9ddf3c4477781b71ebd4e3631681929eab00b4014826c9e5b30442098c0a9e57219499c938c9e133c247aa8f1103363caa784d6bb1e1206b479656bb8342066478956b98c5a5ade01681928cd719ac0fa4ee9837a3ba2b5ac631031d5ace019818ca5eb127c97a56b18fd2367ab57d6af037e06cc78e56af9de606d477456a9a3a65aa4b588f55033606ccb5756a9a3a6065c7888f13034206e478496a91dd15ac60cb8199035a06bc79696a91de15abe0cb91d31e565aa477756ad805a0642b55c02d03195aa601696a78c5a0642798d6a72d523c240d88f30ad5306940cc8f1cad4f3c447af819f1e55314e35386a518a55a9662b86b119551eee48787ba865f10e4276432d865a0cbab51c0232d255a863188190ad3f2224147564d8bf61bb430e964d02bd5a76376969b8c3a1922b4cc025047e5a4ab4bc4c312e95a560738040ad27188c0bd55c580c65712b48c03305e15a3e38f86d8ad1b20dc445568b82f65a263249687922e21ea952c631269d474e8e98f6d1eaa06c4789427f8c7e09fc17f91e0a3a7474c7af81b51e21474e0d681bb1e3908ae1159201232e08dc91050ffa1fe495c0d891e6a3730cdc17282bc845708ac9528223237108ae10f822b23a55a160dd81b521d903b607680d8ad0709640ff5681840a59fe00a92d8ab8b19b4111828f2b8a07d2b3dc0252cf559f613081feacf7187c112828f0ef205eab3cc0452cef232c41e5675873e3b3ab39c6b10f8d59c621384c709492ace55a8ab3002159be3b487f10f853ae614d83fa9d4f3a9c75084c71d713a762688e9c9d3f13142648e9e9d3b132c2698e9c9d4f130c2668ea6a977200ca5d566d805603b403054db8fd2536ab35c46508431824210566980b6251407c86530a76599e211846e8943151425056658a96131c2de56638a9659862cd85bcaacf03541cd81368a2f25f44bf88eb124a128c28b85bcaa5b1a94905876f2a59143e05d85a70ab614342878613083e016cab3565f8c12119420f565d8c7e18f464e565b82e60e1c8ad424b849607fab2cc643188d595e05d850cacab595487c90bd034e3f0ab2ad655033606cc7e856559ff206748af5653929a248aab9c4cd2ae55946636863d18c5431e2228ea09f973f2c0d881a5037a3eda7e5d0c7036e067c7e550c7a18e3eeaa3cd479235a442410291f0a8f351e4103821121a151e6873820b232531266239479189234d2b27c4b70dad59260948ba4ac8b021c04a84b6ac4f0a9c20051cda39a082c89855fd833e069486f55ed827a2692587cb0f027a2ebaae0d18d21c2082c8f5558dab1a570488b821522055706108821324c9563687091fd042e47aaab8c19f034a4382a94c8092be153ae059831ca87f00c418e531d86f60de45e54ef583e63bd286bd0d7226a082487651bba376480c1028209223a4d8c95151d7a78e1e428c3cd4903e6371a863c1ab21693bd613b90c49b37075c0b349939326366c8eb820521e1366e104820d21b5264e8cd91870426431a460cd3b06022ca2314c631118111f62d1855728f507e6314877a806300c418a847d15d202cc4ca89911de900c623e8d9b03f200c44c990158ffe2fc24c9c0311b3607e480a899326031ffc53250159b3607e40188b5d8ffe298a5acc7ed1c29264e77a80b288871f843f18775281100c623e80b3061e00c4205844314723bd45ef444388fa2d645f88d9b03f2153c01880b313262484486947d0c6e247c46e841117ce16642218be516ba0174a5c8be929c64c02221cd9b03f22d6423e8be70b322fc42a7803101860bd4187899312422434a3e8637109a247c46e891d27ce225c4c784110b5210e4266931d202a02ac0758443121215b42475015a67e0a84187847d131e02cc20582f528662f84a3f8bf310264054169817103d6107c30780930e8540564db836306f240545e5499388fa366c0fc80b317ce264c2cc952916b9264e5f385990b7a133426894e317ca264c5f74b59816600c42058b5914c63bd25acc03101662d6421c840b1dea176c20f4b599b3607e43b680310822102c2a780b305ea0a845ac863703ca18243c8841f12ae117c32c88dd013201ec77a8a4b14be293c2cc84d126013bd698d8ef496b302cc150931b16b23bd6b1983e71fcd2d665aa805d148d02fe3b4943e806302cc2d38b590a161d4428680ab1b3607e42a7847d062a0c3c17a82a11dea046ca7580bf17be0364974804f0062257c04c8925097e2f9c097c5990b7902fe05f87510a9e55c43c6895512be) (ReplayFast.packedGroup 6 0x47a41ed923aa46748cc1eb83cb07be47aa919d24b23ba0f6c919524b879e0f248ed509fa4c2427c27e924aaeaf10cc01d52e580b64b94b75575588ea11bc3048422aea7297452d93dcaea30eb43de945b2ac95d3e2b080f901f6017c18c54ff89de1674485404b8aa216842098757009353fc227400180920004025478b8f1614643c9574da7ce5c2a565c0bb159a2b2c9ee57498b3a151cba4574b8eda0beca16c75728595d2631e84130ec71d8c3c9556d820a55b2ba3c0cd00b20c4c07f53e58a8e4f92ba2c0cb00aa03e2ba1cab1299a5cf2ba0c55f2e7f169404985c2ae7b02ec99a573386d60d5cb99573b87564bb2b1ac5d52c6952ce3ab85470ed20ddcb9994db07ae52ca95dc5a10a9a16f448f93d911ba1d5c95d573989ba53eab9bc7690f3a1a94a915735898a11ec343863d11bd5ca634397290f695cce3b4859d0eae4f0aa16c5472b4a50b4aec57318aba13642e1572f8d0e1a445e2572d8b42104ca2e572b80a210cc238847309ba148ca9257298aa2133c4b6896f121a2534b9448df8aa216843ab84132ab6237c24657298d0e18f43c983df0e1d5c9e100826eae4b04dc09a852b0b06170ab91c5a10eae104c9fc9721a93a13fab8fc4e12e3a149c2e1571d80fa1b4425d571b81aa0ec49715719853e0604b18478f89d21e3ab8bc4e10b86149c29584b72e2b163c09856138b3a584a04fc0d3013e0042b89c63f0c7a2c1ab18c65900ba58c4425564d83625932b3dc1a52cf542363b4908c815b1684056558b8aaa562a259c57f0965525e2a294969d4f3a747534e9f89963a7ab40c60712614bce3b792f2ab3b06bcb40542f875e50baa3ec2052b393f563f58fd4885b1554a3e4409881210b2b85c7f52e155c462d2882ca8db165ca364f3d8f2e3cf2076c02b01d9092e33e824a904f1554413552f81aa54ba49ec5b5127905860a58160a663055c998474d8e9a17942ef86d70e9e1f92b87c5ad11fd5c3606494128a1b155c286570b8f3a0dacb8357098d4a52c43e357078ed21f12a04c4bb086a00423bac7750ee250249fb87e0a6d713cc9b5545d8eae517427f44a3898e109c251570589e6169cb81c4b30b2525a63b489692781258e23d85a112c55c06064944701fd5bce20585eb0bb2169cb7d568588f659c2b2bc8070ffe2a6aaf9c35701593b3e0848eceaaeb0424b3a49eb881610342f085d90ab227aa4eed1c72422081c93d49018bb21784005934113ba0164aa682a103ce2404a0e835f032a0e4c1fd49dd8bb2179c2058ab10bd6178497292eb0bb217ac3b0958f2aea0a9c2f385d90d36277453092b10c7e4b22ac7c75714b155d64ee85d92682179c34d90ff2d0a27d4526869125914b962f085d90cc25b5432e490193ea02ac2058ab10bce17ac2f085d9148229641ac879b0b3e4b943f392eb0eae151c4805427abe625c2972c79b08162ac452c80ab0bce17ac2f085d92afe297497592d18a86167c3ab87ff1203240428152bb8b42546a958d2b10d0e1a4450552b195721a24501524986be04341cb958ea14f04343d192e49f2b17ac2ec8760958725e49ec87b2957f1a1c26290a69563169cb2b4aa392f24f649e045bf8706536a003d6ef081617ac2ec85af000e1f9c40a8ab3158a16fc5618adf15722aac57084c108f6109c3b485a10aa21e5ca9186b1146243043ac8acd09de1d5c20992f109fe29ec47e83991212049c94a45bf8bc2179c56286d30bb22acc32d87e70b5e2a8c55d8aa1157a2ac431e87690aa2132435284272a1a3e5495d897b0b7e521cab188d928ee037c4cf4aa38bc2179c36985d90cb6102c3438aa32aea4abc5678aa515a22afc31e9248a55f155c2d1850aa4931a949634aa38bd6176427d875915452b1620785e7081a178427096f3096d2a8e34385d90bc2196c20585e70da62a8c20992ad256218f457286a515892a8e5568aaf15461d5c35292d0a183102c2f585d90aae168cb7d4ab3881610342f085d90aba139c4f5c46d08de017432e40078bd617842ec847d298a1d6432d8007001e002c4f58abb15662a843fe863d0eae4b3a4f5c68713d643045528aad0eae45e63fe92d4a1831a1c2098acf0ffa509a4f5c40b256a4ab438187fd24122ab4150864113d5001e2ec85e10cb617ac3ac840b15be2ae45558acd08261d5c95792b70c861e144f4800724913f1e8bc8fc7035606dc86056ff8742100ab7ec40b0bd617642ad96fb8eb6142ab7cc7a90b254f963ab93e4adef4ae490786e725755bd63b49642ade701f436a84b4ade31b5425e56ef8bce176434b56edadda2b843588a30addb1aa43528a34a2f340748bc819d2259253e13d894eadab13a4b6d492b9f965b5449590bd035e3f42b75c40b081a158423955edabda2b4ab74c72701263f2ca3c43438686164ab73d6e52346084c8c456e5840a08348f156e3863a0e6420056e18b6a13d420696d18eee5b42b6fd1ed20ce08848d456ddadba130c2668aa2adbb2ac42638aa0acaf156cb2b56db8816103402d856108dd5b6627196d6ab2f1304acb56698ac259a2b6bc40f081a566ab6acfcb1fd2439c0ce914eada7076499d567d900659f2b68c0cd0a7d5b3e09e89a8acfb17c43fe8ad8ab930e4c2005527957a2abc2098ad091a71324a3b88d30e1d51b62a185bca7cb167ca9385028a1b168c2864f3d8fde4f923dec3ad2a29))) (q (ReplayFast.packedGroup 6 0x1dcc2f685df1026561a242c485120a13fabe9c81327655f461b194daaf9f1d5c6d94a7b94f62eeabe6ce3906b24f1e0f993c6af970e044ba57a9899a509c71cc79b1c715e8e2da8813072e1e8c97e85930d7a1b1c24157758d9224b2a78d4db0f2e4f4471c5457aeea47229e3c8a90669400e1c180be9c7f0e74a2b4e3986b25732714c6530e7e120434d4ac18a9a16643ab8ac112ce25b49f3890d29b61e341b182f507f52b063ab8a7b8d2253c253cc691257527ae1cb951485a31a4424942ab855627ac6ec80c92e1a502c53c82d11c161db4a64836301924c542cc8e1314f6130c530807b1582552a53dc54d12ea1e746e442d19c160324a0588190a9a4ef4a68875d2f5e0b4253cc0c928165c34a0d94c906c638e453c8a7b1c3638fc2cc854d0ed21e744ba84cd1c522aa6aa593bc93d70aac6ec89eb1c165ea4bd1854d28362aa4bda97d112e12aa60848aa92f5e298452f900295531db42a68109278e5e543c6895f124a04bc2668aa91556400a9e3c54d0b324f1abd6c7691c7d4f1e5c78eab25d213349e357a9a83636dabd1c54d0b32379ca7fc757260927ae70589eb29fe5ebc5308a5f26365292a7fc9eb0ea24cdcbd7409f813e4b8a4f5c54d283653fcbd497952f465eb43b6878d12ae257c9ec8925025e12fc4f557c980f64c524f5d41b2f2a16dcbda957526361a64be484f3017227ac47980110bb6054c2f68a090eb61a44bbd57c98d3253ac3ae8d290d224972bd6d41b2f2a29e453d8e35263658cc7f383a306aa52b471f57a3a8365e542a6810902420d54bd1876d0f1a255c9ec97b4af47506c53c8a7b295a5e8cb1957a98a9a15fc2d38b8f1c6a4ba44af8925025e130ca018ecaaf470e8c71f579f874601ec09a54ff89f61534a0d81092f2a1d74a75926110320e8c09a8db70eda1e344ab93d92f6a394e04383fa9597019c25e48978f2e25d2155cdd92f5a2fbc70582ab06225154bd7875d019a16842a68acb1032513434c889725a92b2e2a682ab06225154bd780cd0b5e1684565835f2f6a259c4b88925120a04bc266944d1ca63aac082879b09de13fc24288b695970c443bb80cd073a0bc49e2945507f60b3c05580b525f61f94bb6863115965e8a44bc691112d2b2e06695bf260e01540c842cf873a0c44a7f80f685570aac40c8e0b0b421534167854d2e7a1d74bd78acb05a3168434c92d50d224ac46948a092f420b42b9ec0bb2f910aae70585a10a9a0aac167d7b512e2241416780ab01765f2a167c54d2f6a25c4492812f098612fc4b6890d120a0b3c718cab10b4e156cb9e96fd0c261d6c4a5c5ed0a1d0b3e2a685a12f5e0b3c3b6948f0f1a0bd4aa68c6c859f38d4be78e3109fe158402d842f12950aae2a685a1059e0aaa565c54d0b420b3e05d80ab2f9a04bc26184bf2f5e298405a82cf0eda5e8c2b0805b2f3e5d5417a84332bb22b2a167ca792f9e38c4a238561085e5d52155c54d0b425f243ae97af0d320aac167876d2f520bd418a878d2ebe257cbe8c925025e13346f357a981ee5534aac809102ce0fec1d081fb21ae225e69482d1a60a343a167ca7914f65e84be742ab8a9a04343d183972b7a0d3c15597a905ea0c54baf97cf0eda03143c6895512be225c49282d1059e04bc0b88385099a3a9c6bf829b0da201f413857cf9c6a4c1471457cd923e193cbe5d4511c095f2655885a70ab65cf4b7e93e10c2653443ad97450bda4c22bd4c39729465ea41fd54ff81220fea244d3d90c9e16842a3875709fe1224a7f57c78d222772982c4cd08264c142de57adaf5a2fbabe2c96529415f0e30a875aaf5b5eb470557c1821a1e8cab2834f0b264c2c24186d111e55efe4b383832f7b4f9ca6d57bb8da2120abdcc69125a95ed61aa835f2f6a3722bdbc6910f695ed62d0879b0f725ece3488ce2af630c2463657af8eae3812244c4890f655eb609e8b4caf5702acbd057a984965592bd3d33f0a215e9647e876927ce56aabd1ce0529be379abd0c05b0ac25d14a63575f8ac2016cba2975f01f15e7e2b0944d00b614ec06595372eaa5d7c0aa8153012a079abcec55b2e795e6e1cc8eb8ab230c3cac8579988665d52bcbc1f306695e565a683011b6d5e4e18782a128395e46175878a917b0a041b386a907ca1c344a688bcae931d5cba4578f860e2d0aa2fc3e528be1ed2bc6c6a928195e2ea3a8790af130a241438c46a1574afc85584fd25511f164a3894927ce23743e295398ad254e2bc3c7892f0b0bac3d9573788f6109cb9b578382ae0042bc0c4df0d96170c29384baaeff02f4090577da1d251f48ca577ba39e4a2c1059134aef31db43b48e22aeef1d5c6ea561d86b202b2915d06b2072082c82652278bc6055c2f4961ca337466c8db922b065649928cdd227235e0c948cd522786620c9c9135775a3461e0c8e75773881a13d429f55c789f2571ab11c1592c460b025aac5db0bc6196c5aa47638a8e1d8abb8c9b7027e296abb7c7310e564852bb6c251049a1f92a9bc52b2a6d5dae294853d0eee4b7abb4c5230a6203e286bd0d72ed2084c10291ceaed348741069196aecf17542ee8660aecb031c0545763a3da438c10b9208aec3148c29880faa94714a4a51540f8ac2016ca079558aebf4b942b0805b298e176c2f184230cba58e2baec7252eb74d8c0f75759853e138c28a524ba4960f5c1ef91f8a497) (q (ReplayFast.packedGroup 6 0x50fc409840307422edc5e5869103e6497c8d2842d8cee07f2194c329090e02ac5ef82a70f2e1da4086835f0a9a16641c89793283a0bd4aec8b9f136e26ec5f594a701ae2edc34888ab0b7a247448f892127ce237448687c309261e4434f847b0c862fa42168be4915712fc26694e32ff62f92243d7e917e50ca645587970ed215342cc85a901562f84a048beb28a24b4424388fd06525ef2a04cbe10f2e166405c97e3137626dc4b3897127ce2494ad587c3025e2f2c34f84bf29c601f4a0448ab97be15345f987771155568601e809891571664bf18bf312e2204c1ce89250fc604bc36394e2885b16cc21a936b09b6558416d858d0699062616c82ab031222ac2164a3b898604ba455c8ab01560b14426810d06be04f42a685990eda0a9c5a8838928721e5c4bc89750c9e51444ca8991300a529c5a4448190261202455c13d0b3222acbfb9438915704f4153854d0b325c644b88925025e12fc26684c32fb62d0a216c18905b210b4155484d86be204c1cb95e8885b2d2c2168a3a8a03204cad0442d81565fa4153835f06021554062876d058a50fc70794fd071250e41c9897b1a9224344268899128610b407582d318d618dcad441899156062428044878a9a1664243418985560b64455813d2ff20e441af854d01560aacbff87690f2e5ff417a95d9169226444ca8599054e3f9cc0285bd12ea24741c593e716521f0c03a81890d3e09c2c02c4bf099a130c5a197fb168d600e03b8098b0035e143c657fdaffa0aaabffd7d316a15ff61c8835f29f95fee03b805101315fe609e859902365fe45a888130af30e74b13448789de3cd4a2893e5090e4f4c2bc57f9967e0e0ca6d97f792f24f64b8c57f3854e5fb64098402915722ac5a557e785465072455c2d905565fb41af97e705565fcc16c46218f2e1da42d080c10aaa16bc277875728a257649f288fd0c9e4f4c184868d0d221a149f3890912ae25b4a6d87c30c421e249e0838b06ba22b44558937122a192421386b6afe75fb406082a72fe636d41af83931d720bd4b1382a70aaa02ac70787690f2e5764bfb8e0314ba296ca5257f780ea0624138869f0e3e1f0c04c897b007a213407557f5831209c2bf9cdb501821554055941d2f260e4417a8e0f0ed235241c594db12f631ac486884d0f2203ac0de81b702ce4382bf8c1050f365f72bf7d3cf28a15fb608d954f054e4cd46da57ebafd60e0c1c58d66afd739941bf8da0af470c2463546539b8e0dfc6a442d98ca62fb416c865305565e8c51d57e986be5f9e40983972c4d5f662d397a7a66e5e9abebc60d0eb15e8e5a58301021a0b14beb881313d614bcbd185a729d61d74b169260afaf383c3cb93df286658b2240c6c709015f168da91990422436251dcdc714762d2cbe293c79b8e16841b181050f36553c67083a11c724f1c6a457c58602371c162837b2a9e204ca1f924285b3194c16c8becab0f169c2c942d98ca60b645a554fd854e0fea16cc653055636d415382d906be15ee2bd954e95831b2c03e84b892ef04146d0837f158115ee1af839d10261ddc3f195b90db6371c67097d91a910b66153933529fa553c153839117f25e4ca0e9433080215ec2be945302ce158c0ac82b505ae0b6c16c97730a7e004401a897701321cc44958c6aa9fb53f4aa7c5a11b8e383c67094ff870653c2a7ec55507222fe4bc9941d2866514cb168159056a0b5c0b385a114ba383c6708c6b00221da43cb869100a23f2cbc35335873a204c20050a18b4e428499a507fa54e04a483f4e298c861674209876295831e6c2d08d332f9a368253dc79729b61a4456146538556561c3298ae914f615345f294fd2a9d29ee27482a714f613a41538ac11c525f5a53dd33728661d4453d54fd8b32247c49093d9121a5f8c9af943317d5194eac382ab027a53fc27482a70a9a194ca7e812f09865f144aa93e728725f6abf2c39708015f6e5a38e2916a15f163b6878d291e1e2417a8aff0c6e212c02e930d03dd53f627482a70eda247449093e7121a50e43c6948f0f120bd457f863716a2017440981ef26c61d0a329c7510eae4cdc5a4451fa86653aa240c93d0a3e1634240865329f930261cb92fc94f715342cc92e912aa255c4af93e727b2249409784c32f8a38a4604947f14f530266048e39179138a640986c7127a38a428f57c597fe38e45e05587af8a2ba4be282ab2b0e15342cc8bdf2fb62f9426685bd123e4f64bf1cbe11c722edabedd4332fb55f161559587027a53fea7f85a70a9a16645a184cd0b7a247c9ec8bf92e332cfc71c8b14a9ff15342cc8b4929fe2d0ab4bcdf92aa2378aac3d69715d25a5c5ef97db09e6169c2ac93370c66102c20d958717f21d442cc875b2f8a15345f98be129c61da43cb85bd12ea24841c0890d17961e34b8c8309173d561eac3875aafb70a9cbed8ac18a9a16645f58bf30eae1e5c560835512d25f8607192d095831da45608bb6afb70e7440987770fc61b1cbebcbeb29c629e45db56978a0204f4beb84f30ab24cdc31994330816106c3ad95872f8a15342cc8b3f16a22d1c3cd83830ed25a5abe2c7730bda5f12bebd7d7054e16a4bed97df967e2d245a881050f360e0cbeec48912f2536abedc39d10261ddc3f195b90d7a080459f8b1516525f661bf91baafaf0a9c1af97d316a21da45a48ac116295f563ab8dc4ab0f) (ReplayFast.packedGroup 6 0x5ebc4b88cf3120a2054a2892d51a4f1a4469449618786048ca0445bf8786048c16c847d102e2d342aa83c302460b6434e8749255e16942ab85bf130211f440a881707f20fbc4b0810d261a104425f96f309e61684a7a84e10126107c2ea85db0c1255b47f3884f18da379c6fe803f2935258634c8e130062338c6e4816b300916fe1e1812305b211f440b88150aae5bcc34e8e1b2f2a16fc6939795169a5ec452f8ce31b920d647f3979b009e039c4b081fb1fb5386e1e1812305b211f440b8699102a1d24957869d0b7e4c346718691246e43ec108809523c516fe1af97b512ce4f9c70985bf1b911d263a4875c92bf257c3cd8e1a9c6b0f0c09182d90b4a33cc08693df07f6507471a839303fe0d443ca8f8f0602257a9efc0950536171c0ff83f1069138d608683fb283a0e4cbd681ff2bb20d445c78edf1c6a1e549ef4cf38b4216bc7348cf30d2234dc68081052fb933ce73493e51dbe39741c18ac292bf38d44af8cf29f1f2e3c591895f8d224f923a4c3c302460b647c78749273a1a742798751268655b4ab485db0c0e1e541e1812305b216942ab8981021a11f41f783f905ea205c40a96f30d3a02aca7a80931fce213c5a680eb818203aa427c30f03d6421c0c187a481d715542d08e130ed21e34c00895f0d22213c6878c47007e03aab06c633273a55b62d285b1022a164ca2cc4e109054e762ea939c9f1f0f0c09182d908fa205c40a869d0e921d446938b4d1c263e3c6db4d27812a50723a4c3c302460b6423e88172f660f0c09182d908fa205431985a1102e39a434e84bf09e61d443d9897111c616942d8811528b2124a319c7490f521754ab445c58c66349cbfd980f2c3a02cc2d2960d0242164418e98152ada1a64b0e960d0d0e02cc2d28bf929ea198c0b385c507f20fbcbef875719be3714704980587065632befc66325925efe31f9650ac3b583434385a517f255b4b0e88150d325efab0ed56d2c392b0e3cb8ac2ac3b16bc34c98170eae5f7c66f8dc506b2601491b560d8d0e16945fc956d0d325874059898107ea157496a86630eae5834965561d8d0e587440a97bfa4be42bc96a80e30eae2d22b0ed8190eae382466f8dc52f7e5872c0cc687302f16bc85697deb0272e4c2098b7cb01f5fec6938633301e1694ab698110242164405982f517f20c74c099815902a0e74a0b5813aada5ebcc0585a12f6639a4c0087691c25604605985a513020fd4bd786990aba4b54331869118924b3ac07d7fb0c66603abeec3831a6e5f74694580faada1a64bd78b4d2f6642b6856971381c649722e2c5c70b8a4b2c857971301c2024c811580d8eda1da463f580b8a8e15545c757ad8eda5eb2c04d12b0366406ac03d25321f606dc7fd4fb581c6039c7da580581c6428a830d23f02524182bffc1ad24295e8ebd18b4aaf7b5ef45a540d185d20bc406882c0abd3478c92986ed24b5349eab686330786048c0c486872bd21d740598699300a42bc96a8757171a349c65780e1050a5ffac02d56d0d3218cc1e1812303121a1caf4875d01660fd41fc93c7ac5a059c945921d278e44d2bffd0230122487abfed62d12a15fee319875cafaf184c2115395a72a5f5aaf4d56d0c660f0c09181890d0e1d7434c962d24ba57a48564e698f361e5c73457f98eee1f8abfbcb6506023862abbc79b0af655da561cac329b55f8e29285928ed716d4996876aafb718343078510a72b175c9ca509da13a03847fd573986b20a148f946338c6656a62ab93850a1a53d4a664633aada1a641e1812303121a1cad490af2bd2497cb9c80910126487c960870525960794b2f86330cc55ce681180e1169557a60718b4aab53169c5fc84f32ada20642da95a9266e18cc2ac841b08161d6cab485df0bda17943a395e907ea0fe41f781211fce1f942c7843327fa08049b59739006e09a436b55e9ab524cdc319841b0eb61d1c2f6840b2ada20642da83c30246062434386992fb63f9c219936b01ae36d45a583012bd15f6ead493370c66106c3ad87470e9617b420587510786048c0c4868706aa0fac3da896d121a2d2c9748db512ca0bb2ad4c3c302460624343956d0d32169c5fc95a907ea0fe401886632cba059c90a9281278e44aaad4d56d10320f0c09181890d322d2c34395a92bd20c041848c6b1b6a0a841ce83faabd342740708ffb0122024c1fd91e3249a1f5c379925aab531a1c1aa83f707d656a41848c6b1b8e33846f280ad0c7a133c4b7894d0e121c3c34f827b1a9257a4bdec3011b6957a63bb87e50f420604100826aab53427491f80e102523fec0429060aadb0f0c09186df28130b64754c5a5289515ee2d7956c865315ec19448ab8a8e1544754457b9c620a9cb16875d0af622ac18a81672a9e204c911929122724f1e1088ce0915715ec15384051026553a2bdc75d2c5a1db42d083550af60bd41fa83e7254e0dec67f8e5b0d22151cad2457b854e553c40993c708050ca66da8311065238fcaa74329854e15ea16cc2ab05b206241948bec909b11ec26186b10a2e1f22243c43308e90ca61948ae9090e213405583010eda57641628797021a0d7c2a68599054e26dc4dd943f17d6529ca7e88ab06c625d2426c2c5109a2fca243cae9090e1db405583012bb2153415387970b322f844db89bb02362fac1be8fe7115625d2243cae906020b141538bf317c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4216cc45f27e90a5e23e88150aae5bcc3a892af0d3a1b7ca7a86990542138499f841f0ba617542ed86090da607a40f795e9005a02343c18fe720ea0fac094929a820317142d384f301b21d4407586870dbe04042da82d906be04341cb87a32b7a0d3c2c9868109060a5c63597a30c7e1a64479841b0da20c7416d9564852f04341af83970f460d3c2da803107f6169c279829711e50b662e2810101b21d44075868705b231acbd1863f18d61b7c232831d073a1a6432983f90536141a329cc6b1b8e194cb9c8ce08ca70fd46708285243d11962d386990837494c33185590a1605ac20d846521f619747fd819d0c5a4582283c65325450b6601885c51b8e1e6c08085a119c20d6471c89671142141c1d082d88a0f371c0828d490ca65e5a080cb4b0aaa171407586df1032383c3b4954f06be040463597a30c7e1e444aa93e729b63f541b18d4905361002080c35f00620a8420240d98b8a03ac34380d90a0e213c3ae810127364b541fc83ef243a4a84094907b0dbe53d40448663257e1c1496441018eba213c07586870156168408d897725aa497440a810111c22b0c1b1812907f6021c83d48e18b4a043405588e119060e449f2977f0f2a028c1a641018d0e16842d78100990732d41848b928203040447f8ac307062d8c1848c82909f03ac34380ab0b4202cc3ae811b12ee4b5492e8815195e213a470c5a111c132be059925d05420feca0e8363158616fa427c0b30d0e16840808ac30706213c1b18b8d852e0fea080d4f5104e0402470c8d70a8e51449f289030c9e15cc4708957092a124c20984bf2a3e36ea5b2c54728a1235e5c983011c6d040608086870b4215cc3cd8e611caa133ca7441018d0e16849f287b31d5e2e4c4b8896d01ce235c4868100909f16bc47f8ac307163592283c0d90b8a03ac34386df01561684283884f1c662e343cd8b65021a386c1af92d510320fbcade80a3023a5dfa5b2c8311cb62d9464294512892562a5c6d3e50f662e34657896d121a562a719c84f0a0e171407586871c365e8c92e4e1b8b8a25de9cd80ea92a304343d1834e8a0f03642e280eb0d0e1b7c05585a10166213c4a888190d3249744bb8e1b073a0e5c2834e1b8166260615083fa92ef20c41aa87b512e22414a288e02909f03643ae4507afee141c3cd93e51c65141ebfb83010f364f945c640d98b8a03ac34386df0b4e03642ab847d0a0e26041fc8977109e386c957928b243a05ac89a821129ea198c62492c89c371a74279939d05ea12fc34385a12ada1e543d9897112da238c48684930f1611ec31e863f193353d42708c98909f03ac283897708fa0fbc34e8687109e4a84094808920f5213e42785069b7738ac9748b7c909f02e4187938308fa0fbc1fc85a70aae260440a96f30d3a13cc9a1960d021a0d241a68157012655a47f38607109d25de2d385b109e61b7c9cf92af0c1e256c349867312c304542c9495fa48204a4831495b8c1e19d434945bf96a20c046dd450788fa205434e80eb0d0e1b7c2d094f509c21a642df86630236141c04a83fb283a0d8c1c98ac30db257a44608c7104fe36ea283c0eb0d0e13cc23e881529ea1a7427086df0d3216fc33185a12c1a141c964911b15860e0c31e8e4e8b7f03ac36f869929ea11f440a869d09e61a1c2d082a102360fec1b18ac30a0e4e749a180932ada07bc30395688a0f4abc20f860902a24b2206cc50701b2171407586870dbe16844ad831d0b7e0d8c1ce839107322b0c4bb8e648b7f25449cf939d254604a483e85bf06be021c20045bf82362582283c5070b8a03ac36f88190b6a03641f783f505ea02e42d384f312b60c743bb97c10b7d1d262c9930b2f7516fe3bb85b509e61a1c36f86992542257c094855920f65bcc9fe8fe72c4617a43a445078b8a141cb79939d01d61b7c9cf8509103216d406c83ef07ea0bd405c85a70d0e256c18e877712be258408687a32aca16fcb40972a92c34d2c3a4c7491b8d257e2da86870dbe1684b2e86630f164a6c4ab895d02524f644a690750f661e543cd87e50d3e5c14384810d099e39424adc03101b11d26100919a81b3171407586df0d0e03643a497a32f7a0a84bc98403073a553a3a4d25f273e49822dfd38b2b7903662e280d92f4603ac36f88192f7a0e7416cc2a102360fea080c5510c7a133ca0a40d98b8a03ac34386df0202156406c85bf0dbe20643438509273e046c16c87d707e257a430393a085b30fec830808f0116525206cc6df0d0e16fc02e82a10dbe20642da84f30d0e048c9cf91e302360fec3eb87d5073a496caf486f3249a116406c80372686079a080c6df0d0e040415082d90b7f1a6492e42d98dbe2064343939f02360fec3eb89732bd1040636f965d0cc6495c9cf925281d716fc4b097af020216fca7583c302460b643a48961302216940758815073a256c83f40eb8786048c16c94f5020216fc4b080b305ea02ac7098e350f2e03aa080c5bf0e920f0c09182d901562584c0586991c36040440a83ff073a0e5c4af8f8f0eae34a45c786910602497a7c7c69924c24b541808691164504062df89612f5e16fc08080bc9c6b2e643cb8f8e82030f0c09182d901561d242df89613016386c2d28cf3021a16c4006800f09f2028c71a85d50bba1e9c080847699e7168467987571a523974a7f8ede9c371a642d0835f2f6a) (q (ReplayFast.packedGroup 6 0x386e348827928bd2b2e24584fe93cf1ddcba8494183020a6413448ff89ba4bfa415c4c500d204aca89978c8f2323ac481465188f6239445b851b262d0ca606c8328891314acb79445f8ba62502194cdd7049304ec5a540d981b20924abf8817102a16942af85c31056117c17a831507de396c2448bf901564c7c3ae85af0cc61944194879101121d5c2e247919c12378c6d9855107121e42328d7ad11fd1226abf845f1cb60c5417a882b0b4a205c40a848901564c7c32848ffabb23812328c5af0ca20ca44f3974911fe37aa4f3ce091bc637142a88e1a8ca35eb46f385512e5a3812244d57f08be0fd41fc8315102e16942af85c329ea024c331816701f2001ca9b815520c624acb28445f8b4a157c2e1809508be12241af973d0b5e16945fc80ab06be55fc40b88150abe170ca7a80931596198c0b3815520c624ac19489e688bf122441582a100b2157c07f80cb06be5cf42d285c32afe205c1fd83931f1e117cb1c86570ca2065483bd34103cd3e3e1678aca8913169498f84888a0f4edc0c944899f1e02ec05585072afe205c40a85a50abe170c244907699e743fc897819b22f51226331869902ce33cc04b85af065212243aa912b2ffe494a83bd57f102a205c2838f8f017602ac33185af0d32059c679832909121d54c049806a0c705540ab892b28f2311a830c3832c113e3e2af973f01ed141e02c85069d5f17842f5877b2ee5141eaa685a5263e141a730c155244d178e2f585e7081e5be2283c55f2afe205c2838acb0bb6178c32d4e3f8bb2178432d4acb81fe032c48094c68a0f157c07f85312afe20542d285c3054207bc9a092dd0a0d29ee0f3939303dd20ae188882a92371d5c704482b819a157cb9f80fe8923178420685e7081e5bc2244cc6911fe31c2194c63d0c7e326c47f8ca2859f176c2f1815502a6196c0f44249859e398412483c305561d747c742cf892239843ae8249065203642d0962d059e02ac24482f5062236d4701876d0d87151ca954489ac5a10149308e3f0d850b3e19482491cc21d7406c8491059e20ac17a96272c5a0e5c6da876d1c06151c3c689570912371a415d62d080a4984361c2a31b6a0bfc63544919cc21d74124832901b258b441580ab0d860c44248836320c120ae06c8e610eba0924b1685a10652036c3618315062212441b183ed244642c494883c30292059c42f91391c1e21a4108891b1585124620092a7053a1242361c5a107fe0d8c6708a7b1c1d09261948e6101b20f0c124831507f21b0c15586870eba1a649e346c39cc20364124831105ea204caf786c3015657647014491892238f41c28da08d87092406c83290622204caf78e610eba0fe418a82f51026168470787970d8658b49e398010e5659a445544898b5e04143cd848884930ca473080d907861d74b168eaf05562064343882b021a0a5c1cb87a3069e1a64950812920f609246a483851b6a033416787772d225d4a415c3c31d5e0aac34388191cc258b42d0832901b216bc83183630fae0e747018dc71b6a13bc2a381050f3655dc3b680c5091211e423d8855105637ec09584251595418eb16875d1c06371c3cd93e501560b3c34c8db506f64a82757ce612c5a168419480d910263abca7e83630722383c7018db529b6151c4bc897b0c9e24345b284ff291e02ac2098c6b01ee017c6f24eaf902639842d78eaf06c6383c70197f11b8d41862d08e0f1c06536c2a397ee9d5f53f4194ce610eba3abc1e1832905563e3e34397fc8ee70bc4174877305813abe1fa8e610eba03641e1962d06520aac34c868702365564aa6965d0cc64b22194c0d906be0ca2730ce3101b1396e1fa973c9ca3169cb7e850e9c9f02ec18a80f700be534271bc63d1c35117e230845f0c2e07ba71ac0950b8d38ce0558bf89c4f10749224e1b8ed21e741c194809b7717542ee865c88d311a43314d6589ba14526aec60503dd356e2ea85d70f5132d605182c0995f169c641c511266e5f6c20f4977a6864cfc957495b8e8e1d6c2e9877a929f06340c78037276d238609484a491af4a2c90e8211226922b6230841e9143046cad4450d8aae4e14a66850c8f4f04a483e4653842244da2e2d29d025241da24bd23723c6084487d449187160e246ae435d8922159c24b410182020e0c1bd8e3c820339941c48e1881d73ed484e40d98b8a0364080835d0ca61d5c07586870dbe53d434c88a10dbe169434c835f29ea16c43ab868701660a84bc9840507f620541b183932bee1e9c3c188d711c20c045908b37115a2dda470ccf11c4e22b46ad47a79ede48dc8f188f32346081c69687a71a1522b6267894e8ca725dc329875701d61a1ca7a88a18dbe198ca5b8b4918d2378c2328061007e406a3c8c76929b625ec48694210f22213e31f8c9a8f4f536ca1a94208ca702cc3ab85a11b8a0a8408d840507f620541b18e0929e2337a1aec1012c5a036214bc40507f60e5c40c410181b21d442e280eb0d0e1b7c2d083c309e6169c08085b108fa1a749578815097e104416c865306460d7c086849711ba252414b816b109e1c3c3d3912b250208441ae88ad10d24db40d7809320351e9e4ad860f0b261e9c34942978d0e0a5a329c7510ca64aba427c63f08ca5cc4638911b18cd194e34e847d102a13cca7a841f0baa141e2eb87a92ad9119636f97be852f00c414b441b8706) (ReplayFast.packedGroup 6 0x237cabf881112060bec6db49038ec6237c2af85a50b8655fc40887930a8e139c4818de72e463722481c59d0a8e16940868db70eda5d2cb9686911a1d1e4e3ab876311be03342a3855f0b4a170c25f89030d0e1e4c17a80fb01564f942b994e68f27237c3b1855f0b4a170c25f89030eca1a1c2a3828928121e4cba388df0ec6157c2d285c3190225bc64c4793a812240c46f87630b4a13ec3ae87770abe170c2d8810d0f460ea4ab2879306263dccb81895e8f2712fc343854705121d946314289851218fc3c949038ec6237c066957f1022157c48182f5060a03fc02c8c6c9207502446f87632afe20442a3855f1206379c71497232e8e321a481c777019a55fc40885470abe16942e184bf0752559434f8de71c52104cb9692950a3a23f448188e511aa4c5c228803d01fe0c4c2708caaa81353d43b153c78b3a50b43da851d12ce239498b47658b3a104c31e8764a52b151c2ce84fe8f2751d43c94e1b9c36164a6c7d2950d8e1b246c752959da21b446ce517b8eee0ea4ab247658aa245ea3b1c8df281250ec3b1876505ea0beca2680cd1b691d9646f805b0ac20364718929501561d74701940f0b4258b45b295d909de37ec47e87650eda11ec6da857b2b7e371c635975127660ea46a488212aca0dcc13e872124014a5646f856100b65d1452d8a5d298d1d8ea04943b11be38c4455876305f637943ae8e0328b636d420e962d08260ea41e592948ec722ac46f80d9278e02ac3ae8e0328b658b4aec87630eda51446da53c7ac5a22ac46f8e03278e1d8aa24c76d2b491d8e2ce8de518d6104c3b153c7a89237949e38db4a8b73794b918dc6a8a34ecc1d483131042490415283cf23cd503e21784dd2ea92516a07865912895126189954ca87703646eb5409a8760364a048dd6a87738c446f54158b420d6cae654118b424fe2a04ce032966383a442c001106e217a3b1c6430ec5090e4428242a7bf11e448548df81b2237c194532988262d2292bc2872f1549362ae84d90b8145ee27f89030c9e23544ab93289c371e8c5b1c34f166f1a0424148dfa9ea237a4b7c4c50d0e11ec2d093df27f125261bb94da91bf5024081941122f625245a188270d0e168431e84cf16925cd4209875711be2c7caad857306b6534a4a4d17b2822495ca0481030b4a5c44270881b2e3e25bc4a48b7716621d5c1b98b1b06b65e3c70d49498b4a170c29186870b4216c431e84cf249a2cdc5b18281021a1e8c3878593129211e4a76524dae921d5c1eb972892df209c343836906ae25bc5bb8b310eae0a04bc7945e92df1684af9896f129a1a1c31e84cf2e461c3c1408b36a2f75044a04810322f6505459f87a32499507e21393d4a82b2d0c2d095f3283e1a1c9fe8b46a823495c0818b4ca4af5024081925721fe50443488b2129662c9a92bd25722f550462d0941106ee1e5ca6d8ac312f21d5c9ec8b2106b61ee2a08c8270b422c9cc098b9306b61d5cb9087b4a813040c5a053fd88f6133c9efc97111c6124a9e3c76d2e594e863ab8d46a7370eb4acf4f9b8aae4e127bfcf7f1ece08547cd538b8a3a4c5a9bac40d26e9040e09d81029c930d6cbdb4103a9ea040a43ec8dd27b2546a310c3011b55040e7248103021a18843d1853727160bd4184830118c229146d58777075256f443e82b50b4a529cbbf538ba716040c3108e490dbe1e8c08685a50242335c34c868b249a1d74bbb977f24ba028c18d83a92b794e2e9c58620a4af204423e46218c421b7c40d917b0eba5ddca0846219c92040c08683231bba16948bd81211baa02ac3104e49a9ea040c66b92570d160d549cd87a327420c046e78dab0b4218f4267877707521f9434f8709129223749ec87b50f721d44bbb85731c924aba9d0c10327361e8c92b8dcf2e9249346ea539b99ae495c34586df0aaa206c6e78ddd0b421e5c31e87692f0e11f4bbb5257a9ea495c9c5d0ff1bb1495e0818355064645ec92b8dd51bba038c3105257aeee15546ee87690f1a255c3279256a7071364217855d2b75113e48694870f2654cc22741038276040a9a5c77707661f92950c777076656e294ec07d2f014a6e40895dea4b7242c42a52578b4225a4747943b1ce910462088751255d3926208848c8c670814888410399ae0d84081830901c6039c6308a45148636f43cd83590d224f946ea847d22f620447f38699009e402a081ccd706c21a4492281030c660c6c91b923b10221a62081c10319ae1a4431983b319ae4914348836121fe392434c875d2eee4a2a922c3591b793926a7a85a509e611f434e92450b221f3c3b58095011209ba319d17b1c9a16842aa977730021da46ee4103a9ea335c1b086910c66040c87f86991c92495c3ae97771baa4a2cba483591b7d495ea7a924d8d3a4916286855709e61694ab685d5273a107c285410399ae1a441b085a51c9a45ec6ea8103244f02ac9f2517b88fa1a74897c4eb103539363cb879b1c99040e09081031b7a34fc72d8dbd06fe34fa319d4f519ae0d842d287950b22048405593e503f618cc87f86991baa11f434e8977225e1f4404a81292b1944be34e8977011248aa724ce491ae604141bf8e5aa1ff2044a1246338c66356c20f92af1ba942c617d95d8a13b1db417d878ca0ff181432d507d8b4238e283dc7570f6d418e62a8279188d3e3e3ef945b0fc9396e3cd85a12f99))) (q (ReplayFast.packedGroup 6 0x130c23d85bd123a247c9f388dd285a56bcbd750ab928a12141af818914f202ac2cd8289287650d479a8b6511fa193c9f389572156521c9fc8ddea90f0d7c2cd854d260a134415597e929fa5f446f55435a8762514242835f031229e405d859b0a9a378c6f784cd0b7a38e448e892327ce2534a1694351c0950ee4a2848506be062453c80bb287550d614b86872b6112160c48a79017602ac4a2854d090a158402d940f286a1d5ca2fcf3516ca12fc327975512ae14eca2682f506221e343b68daf098636c2a1ac59b1b8a37bc6fc84c30b7a247c9ec907d19bd4fe69fc84d31be54fe615394fd080a0d8c40994db1bed42ae2a682f506221e343b68daf260a36b271cc2f5062220bc3b68db294f325140c493f9286629e4aac8e39062a5d7a53cc94527f250cc0c4835f0eba166c2a68289083a517ca4394a7286a1a6453c8ddf1be61a24269863d21564b2404a866300620a5aa1ac54d0b360d7ca199487294e5fa415394951bbe37dca59954d283a31946d7948f286a50e2a59c76909de166c2a685af05ea0c44417945d1b5e10ec97854958b36153498286911bd61da43cb8ac330020d8c17a94fca90f166c6f18cdf1bde1a442669486a8bf06244a293f906be50cca1dc59b0a9a1d5c6f18cdf1bde1a4426685bd123a248c9f3894d285a5ebc31e870f04ea0a1414b831518d150b61af97e91c12536ca1c83631b660c44a7e53f9928a06242429559062a38c4baf8e3989d259a2242c9450b3615340c48289292a50ec24294a714f2377c6e08df31c7250b253cca7909a20aaa242c59b0a9a12142de891f27b2529c53c93f91b811216153859b0a9a529c2428ddf1b821e6c1ac87b712e225b4482890d09fe11143c5878905ea1db43b48daf28be37da242c4ef0b364c1434884851b7d529e66d930519b1526e4bd890d0f1150ee718854d287552562a687510eae5e74a1dc59b1b8a337c6f797a91bc525162cd854d03120a24a1d8dd10eba5ddc6ea93051b9e158402d894501563cd4a0784c31ba525164a28cd710421a64bdc543b8b4e5bf4521850e8ec71db4417418983120ca63b18df083130ca4144813d031250eaa43c5bd10fb21f448f5475a9b64aee9e78b64831304341af859b0a9a048c4ca8991168a062434384d10b7a4aec48e891f16924f9c46e84f30b4e529c249953908f211ec5a385b300ee10d42c984bd0f461a7cb378b50a87704f41448b40865350ec1948b44a8bf204ca2dc39d080551461bf86a92b5950ee09e83291be150b63cd875519b650861ac87b886535084194854d0b420a24091818909a216f448f93d9027a5c62a14c36306aa0feaa10c289168204f41944e3992e22494a0c44859c7255dc2428970a8131ccc41053d78ed21e5c9eb53fda9fa20641ff53f98f360d643db53d7a8ba20bc2459800805300a400853c78a8e50a23b2c7570ec94e1611c81f6a52b00540b152578b3e3e5e3ab93f89f1f1ddc1d98f8e9f270dcc6a84f7384a20aa26e4c1210f6702acaec479188261e4446a4411891a10443d9495da5361b1c4a4c4df0afe160425a85390fb9235626095508ccb06043bb83b305e10a260918665051204fc09d8df706ee1da44a4897b121a2354bb88a5d1696143cb168e030a8e167c3c683d7278523561e1828911aa25726aac0ab16cb167c5b2495d8cca04ec5a248d58abe1694abf912f0b850a2609f82890cca37c2229c7570b3e109c2a888d50f160bd407d80ff015600f45b293d708a523562cf855112ae257432788d516ca51dc055803d01f10a26332813b1ee616bc5a28d551bde169487f94f50abe13bc3ab8df31bbe170c31e84e11bda109c14497471b9236ba144c4bf18ca0c143aa82889ee71a7427394d116893aae2cf93f89c4b38947508643194d38a62d285929c4b18fc31e8c969b931db417d80c508a935562a385511bde377c693c4e70d3932c60ed81669933166c417c54d2be11c36386882f0951321e2748742889f18f42a8890d089e1474a104665827e19923b2c4cf0ec9237e17d83071679036646f876301b21e4e2af80bb156216942e193850c2622b4205855f193203e206cc0d90cca1e4c6ea4c779f261152332c79311be1d8c2af85a50b86199463b82f505f636cc55880bb190e534263bc76311be157ca049743281219943c988df0ec6157c2d285c3097e31dc6d98de319be1d543b685510c7a495a63bcc770f26381264cc75b0bda54da643c46101ed19963b188df0abe5d1c3b185a511be157c2e184e12812237c3b1957f0abe16942e1866501b231dc40d94d10f2612fc6438c990b421a1c6fc8de31b8a4ff4af9484f8c7a213a64cc75d1cba32c476597af1d56504432185a108f6259c7cb857a990f1ddc1d495650d3e321cbc486870e16251c4729696990f1a643ae8cb12f5e3aac6938643259131de46f876312df157c4afc5a509d6170a3c8c79125291e4e3c988df0ec6157c2d285c32afe0364897490388264a523c9c0d909f61d8c46f957f0f265ddc408855f0b4a170c25f84e71bb21d946e747938eae237c3b1855f0b4a170c25f89030eca1e4c4af82fb09ce36b24afc4fb0ec6237cabf875d0abe16942e184bf12061d943c98811281213844af8dbf12de37824afc5470d0e0a243b2859d0b4a0434ba5869919d631dc712828706b648749e382990d523552481c7930ec6) (q (ReplayFast.packedGroup 6 0x1a94a15950cb04323949f393170a3a1f0ac0fc6910d0e34a255fc5a1157d60761ca83feb03714a4a3d48a39146490ac0cc54b099a41f4bcbd303025d490e3cd83592f2d480ec0c920307d20f9c8f45203b032490c1f99202b0330fd41f583f723b954463cb951091df1ac423d85172ce521769d885912a5d15c62d788e911de236442e8570b02f00e40c858138abe524ac08c0d525c501560658055260d603e9469111041a46d2c05c7970fd61f0ac04c0d50265523e1c0948eaaaf130c0979557123960163d18360b00707fc1c98200b0031bd49d757fd84b218b49a757fb8916111c20b578d8abe1722bc5c6e5093e1352404c52b05c25fda3fbc7f72f165e3440487f11d295fde9b48193006e14fabf8ce151bba203470753a78e524e9abf7d6572fbf2a5c4008ad8afbb5f746cf88011ae15f7640387ff1ae9535e16f853d0faa0fbca6b83beafb71bc438386fd257932663ff8c98afa3200414457cd85c63c4a233c4670cc55f06300801902c53c7600b8f1d00892206036884511015efe2fd8162af7b066c0b157bb8b2204e2ad8d3e711ca1a9425381292b615ee646d8492af6f13ac40b85c8891f237424757b5819203fcb80808d021f043c098458389c2160abd9c0cd0176156c0848131010a03e2bd8c0bb28655ea60ce81af22a55e8e808844b24ed1fde3fb97a30ff2203c77257a39dc21fec773578daf163a643f98e90af171fd4405880d1dc51fde3fb8e92af0f1e8c40c578198de31b4638970f18d15dc623d84ef121d32f63ff880319795a36b4680009e3b3c740b051d78a9a475a831c4dd300533360f781e9005a065213ed06304fa0a0c66656778bf2112c0009677082d447688e83f324d5573e3b495ceaedf0324a0540738a0a01cc50b8a1500214a7e51e8a3900fe34ea88ed20322e606940cc929f26764472bafd4c90ffe0e8cb28c7e91c1d119623296510c86379aba9c74b0579123e209848eaea3201c5ac83a31bb550aea1584a8ae9703240988099021e511aba4c105018a0dec09557458bea187c22686f70c915cfe2fc814d082e23144394e1b8f4616d470d573d8cfe0802b9cc5b702125502253c8e527ce129ab9ac81508f951561889454a79b5324ab583e727994e2e9f388e50d624e2c3e1572d8cee19cc1a7572b804a08940bd5729805a07140305723a1ba43e40d290b6ae43042409a571fa76e55eab8ec393074a0c6ab8cc3c311be4b82b8bc76f05a55c2633f81fcaaaf16ac2cc9556adf31dbc3fd89748ec313cc27b8760ade30324a6b965cadd31fd40c443858eda0bfc1c25697a87e0c6a253c4a9094e1474a85458380f65c5c2bf8583096e5a4629d8130ad030c44a2645718ae204aab34c7c9285612aab2ec0c9026d588e3d187dcac3b181c22f8660ac37179416056138896105aab1c68103fd15b6a91856d2ac5583640387ed1d1d58263f688071ce9569640395a4abef166c4019420a9d753ac18d55f38e6e5dbaaf4c8052bd112ce2c784b2ab370e84acd55f18a86586aa8dc5432a3522ae2a688aaabdf1514b0955638aa2558aa79c5ad29e553de04a96e8a9cb1514a7b45b38b665392a94c54d2a510cce2608332a5e316b497853e3928a4f8aaf4c5a12be554c6a9887e2abbf0d6c66e55cd875a5592adfc6310dad56f600780bcab771e5c3dc55b789f213dc15f55b18f921474b8455a99bfe01a46a655a790063a5a3fbce9b0fee3a5aad2c7ed1d35250e17e89429ddf200c777559f989a01a4645559b902656da9c5c4c3271518863108b40ab170c1c5a25577aece1cf24aac4dd12a918be317877aaadf4e34138556d89a254e2aadc52b05e555463d1810d0b6a0d3c479892d0a5e5592aa7c7512f3a5ddaaa0c4f52b4d54ce94591b3041247daa95c6c71041547e0ef8742aa37165c27f54218f361a24a105513918a24d2a7fc7570f1153c61d68766a9db1ddc1ce87e2a9d3138cacd54e7885e114aa69ca43148a4c22a59c2b50151405e80b9125033a45d2855c4c92155513e14c944e866b0cd44bc54a7aade140a97bd2f7025521362cc884ca92b54fc2de548f8f3a50eaa43c5292a811dd63ba87dea15709ec855433591460cd2a40c10d0a6d31865a0830918c13e4e00a85ff02c52d5e17d830716ad0dbe1b78f92a8c7246443d545f81b23292a1dc76929010c16182830715fd50d64258659054a3d6c3a14e7982b205541794e7785f636b270ec1a32d452c2ea5293368f1f0a943c74afd95fa01a45854955885e5c724a2c15902ae0d22229c07d0d9624ea0c4c945051216bc0c4943b286a2dac73c855f09de1d5c2a394f51cda25bc73e863d08a63874062876d0f12255448484271cee1384a4944539cfa18f42af80cd2926157c25f84e108a639da228c42709821142a28d477119e23949f384a50252536aa1dc189128a0a24a1a879316d550d60c485b901b1507e31e847b283d50b60198192870b03141c29462a7f3183c306850aa157109c386c0690d521c3271cc4c9084e01a4a284a798aaa0c043b68454928b0a2409e80d91ba106260c48328890b1a5486b4189928a15340c48a79015602ec24290ab0ac2016ca0793f928be06244a28a7901761214855805b0ac2503c9fc835f0b3615346f78df9098616f471c891d124251349f3890d019a50b46d98297291e0a8463453f98b3615343ab8def1bf2) (ReplayFast.packedGroup 6 0x12b4167811b022a02d4055855f0b6a1e4c1d68bcd2afe205423088112cba0c643f385a53026032c02980ff06260dbc0448013262a232c42488ed0b260ee401c87a10f461f3c13881fd06d202c48a591ff04664e84ad44849819614b401d894b0fab0624ad4436f80a6032c07f83130b6a161c2c6930b09062cdc1dc8675069e53243f28539011200ec13781d106d20dba256c4e1302511de3e89232859f157c18c82cf00b203e2167c3190f260eb45e6957f10224fb4a7a82cf01e22d521d6c3192afe20542af85a50eba2fd41d68477022a4f2461a44778abe1d741d691e72afe169440a8bf508ee47dc1eb8319302616d49f780b5095a211caa444ada3ce1f4497d9201278a212223bc3192afe20442af811b01ee03ec02f82cf27d90eb62af957f0b4a20543ae8bf51ece0c644089813062630d423b811b0d3255744569221095a48041b0946706720cdc1d691972eca575400982391986435c0a98010895b046cc0283632ed61f9223bc55f2afe205418c875d0b4a2fd41898c3505ea3d9c3f3981323ee4fbc05580b501de0ee490083c91b563754ae98dda877316d43eb87d50fa214fc2c984ad09062cdc2ea85dd0bd2179400882bf007200d423b826d077130d62af810d0216045408c82bb2aba47dc8ec97832612465c1958a3e97eb002c5fa91e7186a042453289bb2fa2534a61ac40f081a3d9c2da954111da03bcc02812097eb16d452283cb07ae48048fb87d1023255025e6d58f14c9232e5ef898f17e242c45f5436986d2232c5fa83671799232e1b2836d179d22b62da87cf2616164a1b7d1fb23fe1b848fe4319ae8255fc40a855f0b4a604c2da946f016a02ec3ae836f063203fc08a811b108e1f4497d923308c2479c9008849a3b20b1c6d548478a6255049f685930bd251623e9c5312a824fb42c9870d8bd2120a367c8cb107a010a1b7c1672afe20542af974128de046cabf881129ea157cba080cd01fe2054a3780bb30261f4c36788110eba198c3f385b9022a54bc386921921da3fb45d281b706de31ba386c5a5102a1184408965d2a5e10943e986630eee12fc3f385b5108e11948f883c923f61f4416e83b30b2624ac9d084ad173e1c34633484798de24ac01c84e12e3d1f4e3318f0f1dda3d7423281b718dd1b3e2da96d08adf032c4b5445b9c4a31bc76286411d450dbe06c8e2486d30da41b741178b6a48cc3ea853f1ea60f5c7ab40b182524632009c56f2afe20542af85b50026416c3eb86cf0da21f4c82a80b1022e5bcc05d845b01f1045eabf88150026416c3eb90550eba417423083c91cf102c677d98130abe045c29f80f120a20f2c058875d20ba1186bbb8dda88b7031c06593ed2f060554134411788b600bc21b40b1b0262ac423094d0802715bc10d957f102a157cc09811720ba1d7427d8ab101764284309874b209e22b4813809d01b63eaca3780f70026065c058884710924d2443596a3207e07440e190572f7e40b208bc56f0d3e55fc40a88110ea25e74b2e81172a9e30d496f83b322f641541e4836120a54b7e7d587512f3a553ca20905101b64b7a61ac55f0ade1d44bce81172afe2054aa7944120a2563c3e680f329ae4d2c18c955d261230d2a6bc591186b30d49f7544185f60f2cbe783b320a94b7e10d8319032e4b7c81f96a310e6219ca20902d03ba4d8c82b86e120b151063009294a5bf065c0e881c320ae40b431e80152f7e21b441d8000822f15bc3e6811714ca4fb273ccc3520a5045e2b787cd14ca045a3e6c15502ae09b208bd8130abe55fc2d2856f2f5e126477d85b5022e16342c887cd0fa223b413880392e3e116ca2041178abe55fc40a856f26964b7c2b7934b0abe1694abf88151ad23bec2da8e790b26045c8298ddb27d70d5c6e54e79b026157cabf88150ade5ebc24c93dd12962cdc1364d698b6a0eb408687a322f609c4aa0982f02aa4f744a5c183005a54ea2b7cefb2afe2054408855f0b4a604c2da856f021a30d43d1859320a64f8409085372a821d7473c80b527d64c2c82e905b2cba1aa4bd78efb2a9e0f241eb905520a2535c29f84ad2bbd15beabf88151022157cc09856f019a1ddcb7093151ad21f5c82d894b0eba39e482e965d0d525ebcaa797d130671d5c5f557af89c237fab2ed7af1c21252e05d894b214139e63ae905d1c974e846a64d69819a4c5482a8e790a1e1d7482e8e4b1ad25ddc6ba4d69a74235a41b48bdc9c97392c1b98367180e1d5c6004e4baeee305c1bf8e4a8adf55fc40a855f0b4a0ee482a965d186a414c1e498330ade02d405d82bb0eba413c82e83252eee372a2b7d0551df604842c8856f207e08bc11e90450db6416ac19cd6317a20dec6a9456f8b6a15bcaae894e986b0d54abf8815186a0d821dcd833262a0ee2c19c0cd01920ee2c18d7d117951d262da87cf0e914c2e98584af090560be1d682712aca528caaa81cf063130d682987a30b4a16d408695412afe204440a98130abe53d408d809301f254dc5aa946e986330c461a86a9188530c635886a7186160b635386b11a4160ae9d997090db61f72973d82b25ce49e4370927ab05749f494186f725115c060438130a8fb5c04b10947d23155c0686f910b0412432aab3c07b2acd028606480ff2e02022c05058298ed2526c80158278366069c85c52bba576551ac12c1d12719608e11386b6a857)))) (q (q (ReplayFast.packedGroup 6 0x285c5548d408ad3159c05d856899131feca36891d27ce0f0c1b1971b07564a7c644947f148132262cb85430f7e322403f879d147d293e2b38e79149d15ce2b38e790ae6293e5288a4f2a9515ce61a85729b5b1fb44038ddc986b3b14a6445738b365994064931500ce247447296850ae630d2644c21b2e3601fc94f8a672df2290a61aca4b14ca2566aa585668ae7131c2b380bb01563cd42b4ca5914aa552a2b3cd69019215cca058f5d277a159c6f58e0f1c2a38242a5859b2ebe246c9828df68acf39e42b993bd29920e7c6b4856712b230d22b3c0c90ae653241cf940b2e1a506c73c8d69262a019c1b1859b0ace152c2b48dff1b865d7cae7879d204e25d22b4c3630ad23534ba88db90ede128a2b3c5730b3639e49de94c9073e5c34a0d8d411b5a36fc6f4876f1bc21fb4a6483630d621d8c42385670a2d1d8e2618dde8ae739e46b480c9262a019ca6483630ae6374c6eb8ddb0ec615a49de8dce8ad31fcc2a684c70ace59c447288eb123a25f42de85692e0d1d8e6b485731bae532476280c9262a019c2b98e791ba635a46eb8ddd29565d3c6e7876311ca247426396628ec75a146e8457381924c5403c87628acf15343b485730ace25d23b1ce791ad2032498a806729920d8c3b18f53277a32246fd8e0d1a9237946f887690d62109c23d9668991353241b18d691cf23d4ca688e7701924c540338543191237fc6fa8f671bd132262cb854329a239e4064931500ce1da47768ded1bc213346444eed9dda350c6a08f6789865a14a9f812e9ddb128c4e68dde9cef37bc7038e031bf2351c3b4884c986b35a470197b31ecd256627d8dfb1c1a35246f8962d1bca1ac43c8476392b21d8c9de8de3148e292428747639fda25643b180c91c2a3bb46f44763a9923b142cb8c35277a37ac6ef94ab09861d5c73b87631b5930d673c80c91c023bb46f049599fda152c73c80c9262a019ca6489590b2a169c7628c35204e16f448e88e5209e405ca338e012ae637da827cdff2d0a37d2813c4c7099a37b280bc54b087216f448f93d9202e32266449304a02f495c6e04c358b4e10e47038df91bde131c61a49599fda39e4a648959076a29a45338e011c2a143c81349599fda042409080c91cf2256480b8e01207f3854813cdf72ae6382280bd46706c13fb673c8d69019204242db8a5d14b6383c706946729565d3c6da8de50eda0bec7f6812126360044c0297652b8e179415e4fed8aa216542d38df11c06104c400945c9eff0af42f2874f2b8d3d9e06480bb2f3a2ac47ae974f29993d762d380bb0ab64f327a9c7fb1df71fd47064eeda9565d3a762c7ff2ea139e606497c89ad3604c2758d689b231d5c3b495fa9aff04242db84f52e720cec2f14d69aafe1f9c2d280130abe53241b180c90b6e23b4a0d93cd1d5e02ac05d93f314ce298c52a92bb147130d664488010b4237e46f1842708f6154461a8e090f2e1da4a9186b11a8e35a49e1897506ae03647018dc517d60eac9df4d6986c60ddca648bea986b20040098e03025e247448f892111ca4f644869317186a427434f8dc522f636ca644c5a10eae37e46f1847b084e2004be898332992032498a836300ce129447288eb123a25f4b3294db2c5a004c48d4c35a8223aac6f744a3acca1ac448e88e527ce542c2514bf591fa239446a4ba1a93e1ee25aac6d1252654c256ec5510eae57824e6c7fb06ea21324a5c67b090523be23e875d24c123b6abf80131035232eb9a881529d6100a456c599098623ba42cd53701fd21263f3957e908f0e04358879d0f951f5687a915b033247723e9c7d306fe0e045d947d397420e2c64447cf8a7e117407f47cd82b2055417447b38bf2584a255c1110f460ebc1a74485890a133c2608d90890b35fc2628d7888ef11dc85d81ab202d11de0ad81b7202d0ee62cf875728790eb640992a086df216447588570b5e109c03494bd09550da6adb92db0e9e164a18cc7ff2b4d0c4e3b687b282172f942098bea816313dc160401380260254c0940538d124f92009c0b1002655fc40a88110fce157c2d298130b72290c08580532afe1f9ca7a981309c212fc0778e7f1ce63a1c34385a108f6109c3c98e8d0a8a104c9ea86ed12c503be0c48be2816303bc4f980b0859f273cbe88ade816303bcabf88110abe1694c09810b022e157c2d2957f1022205400980ef3026042c16780b12f125d1c02c94c70012032c03a955d12960c6408d803b0a5a22b41dc8270859f330c14081179a6a5f445e2410b8b6a0424a6494430fa25502077c0132afe2044c09855f04f20a1c07794c9076e28bc518944281df004c14382792afe205440887e70abe1694c0982cf062653d4270869902165d0c3ae965d022e0224049811b1efe1d2407780ff1ad21dac86b826d0386059a077c5b501de11dc3e941178b6a048404998050fa603e2085c10b021a045c18cc10b0022032ca23811501f10c4e6d197d117b50b3e4e6818915b9045e00585d90bce5bf47ca8bcd2d824d0424240b1941e5f444d840539cfa305406c8e968027604c3c983ad179a0b3c25680530112004c24185e927b9004e02984ad059e046c08a855f0b6a1e4c1d68bcd2afe2054230831910221694c0980130162164c423852d022e03cca7a8b55298d02c608d80ab179a11843f387d10f9e5324919831311961f543e693dc80a7) (q (ReplayFast.packedGroup 6 0x34ce0f395b503dd34ae0ca8bb09a531a94c104d1d870e2132685c073162923564be88eb11a933c60c38d391a6a348ca968d1899df0be417d8b2499d7109c26486a5296259ba5e1c30719c92ee60cd91e0964334d406c8d1692bb20444ae4abf89d61a724a4c3112abd243e2af97b691b3604c27588ec90af1a94c1089669093243c056482da98623b23c8c07907751e1e1db8ece8f03151c3ab944884ab095412997208efb5f44573471ba9ea33621b7c7690f2e2afa0c3c36f0fd2061c6734571893260b43548d3686df061c69c836f0ae116463f3947a8ae31fac69a41878b221f9c0c38cd7284a47621b7d0b10b21061e2c890b1030e164469987e706de34d4a62847d0d32346487a8d290d0e104c20e924686df16443f394c521ea11f469487810826061c699836f0cc63124713436f8b221f9ca6290f508fa34a43c084130d32061c69982a1083a477c92386fd19c5061e2c887e72e22061c2c8877d0abe2c942b8836f1a661f9c3c38cf505fa1c6a3c3c52b0a5260541ce97f905e21e8412895be8efb56042c841878b221f9cabc87870efa15c42c88d330a5214ac2af8d2b06020c248508c47302a0e7433282f10f42061c36b47878b2215c43f38787214260542c0882c8f0f16442b887e7060255fc69547818ffa345a3bec5710fce0dbca7690a105fe1c6e1508c468ae30a9c1b7cce50fce34cc9e5836f279a21243c3877d0fce53b4604859109ca01945dc85af0e361e042b880c5060201a458d8b192e92109c42b88d909de11f459047818fce164403287810f0a33ac677944b08fa33b42ca804919e11c6e2c887e712924a6a2b8ccef06022c7a1b7c69f22ee4f5436385910d92330c9f287870f021df43c284e51a661f9c23e840300ca0d8c1cb839d06de34246898d1d19de104c1808b1f2f1a107438d920686df15c46838bbf19da33ec03480c506de5d222b8c7910ae22f0c5de85a1009115c623d85ab00d203142b88d0b19f21684277879b020a496cba44571884e15c446a479199d61e4467853e58b22139469987e7178e348c034840300ca0d8c1cb839d1a2234646818cf5084e130408280c52b594f5667293cd8ffa34cc3f3884916460c04a2d8db6a7975bfc6614849909216428bbc5911a661f9c20183a1072e0e743ec86db284a16443f394c508fa1a7c69490f5214245dc37e8d351a2e1eac180879116463484270978ca2ef4f342c887e70d32330ca6291772796196c2ea97110dad4f363c287031a6945de8e4821d044245dc314907497732f1c5dc8ae6a6a74d4cb8f40498a8a104c260842700914f261cc96aca78b0e6420153bf8186250a663c38706fa331a9dec2c105d94ea665a8120a743513402a80c700211ece00b87b2a6e70a9c2015337a2be06c48a3530bb04e3f3a3b1c29d0ec54bee8a490530462462a96fcce1253e2c5289fc17306f244fc1959164a2ab05cc8aa52d189f213cc2c5977ea5770b74b5a529f827a2eda949c35f23fd495e1cf9632a443174c2ee869b0e7534ce699859199ca1ffc6704429826e04d429e8591085148660c796b30bc23f028aac37922a947fe14e95c8a3f7136cab0505d8bbe1982699c7e71a664174abf831c9a571ff45914d299a561ff469450f59a221ff468750a199ea1ff46db5057aece4ea2699d0571a661f9c85087e70ffa509467150a1ae22348a82bcce520ae335c69987e708fa417462387fd0fd242846948d2d28961604c0a50a1a98a4284a128d0ea143190c85084bf20b54286213804b19b534ce82b8cd71a6633843f38777073a1f7c2c8952f06221ffcb0b5057a0ae42c48ec505da0ba0c3c66b880121e94176850884920b9476640088051a69452e1ab8cd4a1eb201469a905d21631f9ca1250a1a0ba1f9c23e94eaa0bb4284698880120b94286403905d8062335a699d05d0ffe1fa4699505dab4634c282dc5a50b8d415e40388011a61343668684c72905343668684c31a0d415623e80b2a09f04ec5e350278042112c022948b0c99405e19b82bc9fdb08c4012932500d63f2e42288788c8b17e422286eb082e544c3224f67989a201c62a4f5d8d222d127a9c6f70f0611340df864c9103018c11c849f110207da77dc2512d41208e30f86492d0e4c92367c021002e17f422386cf2ff5053e0a780630042208a776c5691bad39de0d58e769d8b245c3254e778c3e112c00b85fd2e7e053434596888037006c9b94d69833e187c012968a856709440c8409d813a0aca644c41f266e108a61ac4fd17212fd6a68841c94cb180c20c958302c1293e405818894972fd4af74a478ace2d2a4acc80b01b11d8e1d097ec8acf35a42b3807314ba296caa54573900238322b4cefb1c1d129e35894e080e7129c03994670ad2159c05d80ab12b2290c52a8a3f06ae1e6c9688a62894f01cca558569186a159c05d80ab14b229145328a3d0a861db417d95d680e701cc253456980e60324a0584a78ace29a4533954a80e7129c2b98567016a35a40649315299215a42a1876302aa054c5218a47289a016c039970d05ea00c41f68a3f14c6276cbaf8fcb291d1d8e2b985670ec62924aa54763894e1efc2b08567019216dc02d954b2dd617ac5229773283607e2253ca4f0ae6129c25f84c30ec6292cb6d8958894f1fec52785730ace02d4064931500ce53242b4946d123a129c3588c89142a) (ReplayFast.packedGroup 6 0x389c6ac8acf13525b5456f49a995b2179c2f585ef0bc21764b3e84cb28da247c9ec95e91575152ea7a804b8096152a4cec0c314f121263cd85ab08f62122475c0c91d5d012e2d8832309ea169402588eb12fb04242f148eb809616e44d48a4511d6273c56f8ae10fea036455c48eb80962914528899d155a2b943fc8aa912fa23ac9058aba933b012c5228a51101626744e089d709925cdc4e1499d949e2912025c9a9148a012c5568aab1016004c4ce8aad0aaa4304552813b0eae3aac4e0896d2956243484e8a70809726a45228a51084e364c86082cf099238e4527863d138a012c4e14e398b56274c5678abb0f361684af481052ee1364e2d297391b2638e43e880890b8d38e6971852b0112524a6c9d3152e4214ac3e89578935329142a590ff09d616c419184f51b261694a1298130bc61f9c34e81091c7226a409d89d29c7306244e2973313ad364e19185b109ea1694a1285e30fce2aec0c481091385152e5228a512fde152c5568aa70a9a06244e08d93155e5c2c4bf892514762a826c9caad0816166c0a094ab133a29c4558876d05f62a9435d8757105d152e52e8a4d14a25fbc2a58a3b123a2394b428067148a364c6b095431c4f05044d44d938a9628ec48e88e52d0a019c48f93d90b32364c98a95430a565bcc3cd83570f6e1d5c6d3c141134136960a089ac9b2704fc4dd4d89a36a47e4104928c9ac304fc4e94d5f83121f9c3f89425153135662ac96f29a07130c6814d578eae2a4a6a8c1f319ad34960828e389a0751b4490890d26bd33fe3db93d9291133ce1da93b101aa5eea678c54326091e4697187912629331614d93c498931a944b1457b88f629ca246c5a109de104c2a2857b11b623f424687ab09fd2cae2f385eb0f521694b9c4aa986d628be3ce86a50f8d28a62d885a5021a550250dc5b70222550250cc7570b361ffc2a693d68d7712fcb6d96dc8d7319dcb4143679b420d9c73245cd8d72173435d4a13849e4d3a00dc5f70896006a508d3070ac252424b1c4270826258a45bc1db02d91d962d5847b116e5ee22e4c7fd0ec915c62a2863d29fd087e3f483011b2101961cf821f1a9215c41cd839f0746160c5088a131abe030c6d1881709d601946d38d9308fa17246c08d890b5a1dbc6cc85410e99284e2b8855514220e6c1cf83a306c6284c1808a190fce0fac40b8da5145e28c46c8931b1fce365a50cc47d284a36944f78d9694273aa46db4a118b060e6c1cf83a3142235846ac87eb1abe0dbc6ab4a11873e53d46a68571073e0d8c2aa83010ffa28443cb943b0c7a3502508c39f0746353a3a6c4c1084e13bc2ce84132a1115c61d1839f0ace2cec1ca8b2d07362cac1b1874d0fd22ce210fc567072a0e7c1d183630ae2087c5968b3b0fda1d363a68b12843f0e8c1cf8d4f0a9e0e7c2b883630b361dbc3f687972a8e25d44bf84bf124a285450b821f2862351451d8d42843f0a8410f49f18ffe1fb46d3457187360e7c1d18d610fda159c1cd839f1656153c1ca8d511aae33142b8930320f915c650d8a19147615c46ac49ef8fd236424c4c4c11b09250e51284c714511f567df81a32171087e1ca839f07460d8c050821f1a9e34f43a6c76f29b225e49ec907d1a85087e3f38d4f0fd21fac3f68d49284a368a050c0a1043e0e7c6614571a4ea5f2210fc0a1043e0b1413f89f12c650bf6af281ff0bca0afa13fc5b700f252d4b3a8505053609fc2c5852b0a7a5fdc2ee86312e4d09fe03c94b505364e9413440a1843e028462382c5043605cc13f921905fa15c418e915a8ae315c462380a104fe087c10d82fd06f20e1c3a68a132c651d36b1482c509ca204cb90807b0faa044429a94050f463c5c1a9874d057d1f560c38cff1a02340c67e859b0eda18fc6244571988e09fc162821f043648640b9818722e60de41c387d51a0a58ec03d8d2506be591c15385710db2460a3ead42f13f658ca13fcc4701420d8c1d183950faa09fc17ec2fd16291f560c38b191a0a030c4a182d3913225ecaa3427f8746339c1b18c4702e602840c3876f28fe25ec44c82d301862c5210fc0a1188e061c4c480c305fa28343b68aa913de05cc10f836307460e541698a112c4a27e210fcaa913de311c050898905fa055c0a9815502b2061c10f89f904fe455489f83f70fa9087e55489ef188e02844c482fd02ae05540ac811106a6087c4a287a307ea596c50847d584fe0de489f83f50fa92aa60ab815500f20e7c14d826884ff05cc1bc916322ae45148b9832b07ce45ba10fcc470142262417e815502b252d4088942f072a14d44f795e51422596c1f98155188e061ca5a9517072a591c4f78a1108060d541c3911c816f06b48a940a1814202dcb6a8aa8816f311cb8680c90a0a330c05b8ce519aa087c0c38cd90aa2523cbb78ce6843f190c66c40a193ea311cb8680c90a0a330c0b981fb014209fc10f8aa993e62aa2624c4cb23ad087e0c38663189245048be83ef07f245c410f914e84ff032428282c52d66550a050cc47016e03242828cc302e6061c162944d0cc63124050855f13e649648af88190746486205bc2ff19c90286064944d1892198c2828c47058a03fcb55816713e6061cb8682c5019203ec9c390a10a0a02dc0508e272c6610543ae807b06c62064679871b1986597413f8cf0a14348b492c82c922f9389ebda80a12e95))) (q (ReplayFast.packedGroup 6 0x1b740ff822b142d15ee0889675072a29442f385e12a2e4dcc36e96ed25ad14762f385e110321b5cab244a58912504a1b2c84706ca3564ac743659ab20d941ca9301108e2944a0d835f2c7612944cb859b0eda267c261882f05ea394a252d41b2602211c52884a514ea1db4180859b130220ba252c365072a4b8c29588472c76506c9808a510b2e153425285030c9e255c48f92e9147629ca252c59700ce038c38f946d105e247428e876d11ca15ec252471f8816103425f808508dd0d969808847009629444cc83650b36506c536876d060220bc2618a8288db506c53643658096211c1b2875715090d963a8840b065901ce4dd804b00e629fc1b2898a80e74c044238a5108da01cc38f8a9f0ed2166cb79852b0ab22a34251973b1445250e1d38eae8e3f52d403996f30ab214ac23685a708162ac46d297390f2a4c04423854d14a21da42cd871f128653044ba471f89462734550407388da16e440e89d913c6211c3b485eb0bb21d6452880730e3e52d4515471f939a2ad2039d301108e1d5c38f8141296a01cc4c649e3908e27642f585d90eb216e4236881d26022a4c3ab871f296a288a4ecc46d14d11c7e52885e70bc2086c35886dd25ad12a63ab8aa488db044498085b9081610341d787a314361654a1181350a5614f40339517280a208434f871f0e3211b4423854d09525b74a4a49bf937e5012254ca512dba503425484271541275ea8b89bf8a7a508a4bec97d137d26a618a954893470dd41dc498b828226624c3c98d14625b5451245198986166428c851d0b7a54fc98b498387260d7c75c497d8282260a3e1c1bb036a3eea28bc59908f6145cc1087c3123a14642de48eb944e104c51248e18c8251da429c10d0b4a003cbbf404b8096211e2f385eb0bc21764975482b800e274a23fc757159110ae20585eb0bb2204c215847f2df5146e3b4851a8f330324282451b8a9a1e743f997ca8017002c2f081950bb20c5407a866102d224ac4f189ed13b260343f984a28327064c1d1948483274fc4475412f8fd22af2025c04b0a363aa452e8193025e1d3609e89948a37064c097874d2bda1e643a68193025e012c52888470a3615343f385e70bb22064349813d020a267c4cb837b018a1e6c343882b2aae26341d08f888a37294442384cb0a9a1e643f3874d032604bc082804b2dde04f440c899f073a1e6c343847b29de555c48e851b1f12239447048478f321f9c3a68831025d1e663a68193025e57b43fe87991063036455b47998e9a294409781932bda1ff4082854d2dde04f43cd899f0d0e3e7caab474d825e001c02545e38bc618f432189e88bc72aac31f89e28a971d5c5664193825e012c0c9800708162ac4025890106220bd40c98a5114ba2f3452c859714c228f4265876d2a51064e097804b14a2064c2a5840b15622f342a6840b15625b542f18a7514e629c42cb87ff2609178e3b680c50b562964526874d1491152e4878a5c825f26ec097804b14a20d9442982a7283604242db832309ea1e6441885e30b4e152a418d41b28160e8c409852b08065bcca7547998f32506c08485b7064613d42f1879b0b2a169c418884700ca0fec20082f50fce25f44c38a7715920df46c84987930e0df453a8a1914e5261e3b48d9112ea26062618ab4908f1e6c4238adb0ffe25f2423c7690fd2211c1c0897b12fe2434492898114ee22b453949819062293451d89a3265e2b224beca7d15b626b455e8d0315a124a68d591910422433a429c04b021216dc19184f50b4a095627285e2825f012c19184f5025e16c42d2825509ca25f212ac04b025e430452885e70bd617842ec89cf138a1d643fe87571566270471f863d259e205436989d70d4a4b320c9c311120104be4dd804b28360d940c9812f07465bcc12a80b31302152e1aa8bcd147a29744ca876d0602404a12ac04b025e502c29e83a32836152c3f1885304aa0c74201454b809604bcb7781932de60e8c191800f0bd6506c16185e72aea07f42ec85eb0eb2012c958816923360fd41fb95bd179a42b486b898a825f012c2f0854b0bb2064c2f386d30bd65bcc3ac812e8a97064cb79804b0b6e0c8c08484f5016620642f182a1023e10120c9c04b28360c8c2f385e10bb2002c295940b25c61b4c1cf819503260a842a585630166017483b454b8a56502c08485b709ea152a0c9c1090b6e13d40c9854b8b4e178a0c9cf95025f17642f0865d2836179c40c8693256253ac5e6925d183e5e52025c04b032604bc5598a5c825f152c2a68a45101a064c0258a5103120d94494812f1476132c55c412f8a9a20340978141133d24a64948d591b4d24a648f93d9101a165c7cb48bf825e51b455a43658ace26ea0c9c54b00962914528819306ca5b542a6880d028204fc4cf8983147652ac48e974d13590d960c9854b0096291455494f513462adc09d89cb0b6e0424a55836515b5064e2a5804b148a064cb6a94f514ee2d5c3b68ab72fbe168445f8d59159122fe4d48f9686cb0c8c27a87bf2e66178c2d38ac88327152c0258a4514a22aa40c98141132d0cb62ac868283270d9417d876d0a9a2034191800f0bd60b0c2d5840b0bc2002c0a0884b09d2267c0c9831f130e11ec2cc84c3147648948eb915d1ed6247449481a5065a22fa554d6d5009529e63ab8cfe93530bac9e3454b948a152c56c8a510096) (q (ReplayFast.packedGroup 6 0x3d0c5348f452cd610847758439002a008c07380468c9713cc16c8f452fae107430f8f4f08721e0c3254a6989e63d6c7a4861f0dee192432384390f06554c7a74a6582363c0252ec19b09e629742f986010ec23d3a530c6030bfe3d047ad8f4894bb5ef40af801d00323d047808f5b149e046c79d4a59810a3be2528c4f9057d00a627a84f90051293e10b820b1e91293629197e289ab067452444178236004408c80a88697105c1a584d491eb122c47a4a498c465a64522d4630d6d290624f969910f221140364a3da67e05b42854a358c862e8a519c60d0ec128c61818c6e945b174c2ea86d4945713ccac34a298fd25fc2513c7ef100a3b9a512c8071d65288e29c87db096926ce3f797f0931b200473d4987930e38444028dda930f20041a2c7fd1bb10d0e1a283428e9b072c3a648f58bfa111c46388f52f151e26003898d09c61e22481c59b130d1e264c68999146a001c206840f096a1a7c3c48a2d1206166c3f68a33130f15349f489a492071e24516898d000e103c20684b700f626cc36f813d130e133451348eb8eae240a3c4c007081a103c4c684df096a1a7c4ae8a350bb21a745198a2b0ed21fa44d285470eae167c4bc897b0c9e243427f87890c6e4e0c475498d944e2634518800714661694860973114561724512498d945a28a45118007028204fc4c68e79136528a65168007145226cc51e84dd2db604f44c64a3d944a28a44d985e10bb2179c2f78a310bd659f45168a27081604f44c68ab114562f344f14a29800e01ec03297208833112c20c48098a7a202250fc7a329e1286e00b96769213167c4844779803a1de2278c39509e110a61d18428943300745324a178786293a4f6c777305527a61af981c8bfb17f4bfd49e580a2418a4f1c59919e1178e10485e293b3099495d49ad85aa405a4d2c7e92a0d26860e896b889231244003499b958a001a259c58709652666b6b8006932f5b64003498b84b24d3c2ee96828f9b1fa4a79418b8f9a062a4c0c547294d19462d5865092bf1cb4bae4943854a58c2484c54728b924063fe94e485a3168416848e98fd22b0a45fc59d2b65214e02e9094908f013ca274305860a31823ccc62d03a64f24789478b8b4e108a3bcc6032c2205823a6c02d1df51c7e9659137036e408a361c3bb00ca0f0235dcf5b1eee55f2335c2672549178e11080630cd515ee5a68b51169e2d0c5a38427285514d684c92228a3b147429a90e5034a449229ac19f0332483a28ed175229a06c485d44a580f207ea236c46d094a4be40dd81b91fa112962368fcd228e06f48af446d88da12940d181a51ff112962368fe303564782236c1a10352069c7f4442b88da10acb9181a10352439a236c46d266e06b40da914e88db42dc85a81bb217910ae0cc819f17710dbe2db85930a6204ca1b2c5ff2cfd0b7ebb3873a851b0a348bf822d20850a36113822520f1098685a90eb047e40b212ac0e3058e2cf20c9c2610db5030e146877902f1012e2eb94ae80930e5403d963a801f20141ba951080171ffc3f48ada800f030c024800b0e9a001c025835f0016211c2f385eb001e17bc2f085d9106259f43f48ad315b60e5cbe990a68093001c025884714a25ec448080b325ca563c0c98ac9156e279455385a10c8601220c9c04b2f62211c003890101664b94455958f06220bd435d87ff117e2484486878d0f161db43b485e32fd229f2003c04b001628a43d181932afe243c0034193809643041af88528187012c00588470186064c54b8a290f46357c54f419380165f4442340c3908e595c0c4800a800f001c40c404b80962902005c8470186012c0c989990aaa002c54389bb02121694b9c879504aa29fc18382df2a5e43045368801150a1db4aeb859f0eae4f1c05595c285bf012c0c989bb00162cac54342559376012c0058193150e169408485b709ea09520c9c193001629720c9c9bb074e030c4238a51032614ac16f85a52af228a4b7987e70f46206c5fc80ab06ca10ac1b789ad2e1e2682215ca7d2e1e29d21b7c76d06025764568836f15690d96bd68db70a962b344d283010b3e1b0a199c75721190b7e0c9852b12bd087e3f48a9e832726eca1189bb018616dc4238eaf0a82155c0c9941325da266c5378a93153e0d8c10f4193908e26ec2db8eaf0aae15742a080c314a25cec97683631002064c53a899714fa0c1c6c8419390020d8c088876d05f6064c56885a51afe37220c9c2fb0eda20043cb8d91154a28ac1998ab4818726ec2db80c90186064c16f855f12850b7e0c989bb01865c34064800b0b6e211c54b8adb0fea0e9ca328a771d5e0d8c17d85410ab6364456441939376519c061c9bb0016012c54380130b4a178406485b70abe5dcc2f5877b0b86042406485b70abe5dcc099813105be0234a9e407391d225ec675400b937616dc025807301865c340058a810ac204240c9400b8096030cb868365087203242db884714a2102c084941b15625324a05890103262a141f6859700150d963cc80c3a602211c0258a5106ca12944cc8a810186506c536876d060210acaba8a1e8857131c2cd91d7094618f4545842b1511030e52883650096129454084c7084e266498088470a9a16ac54284ef28da2474236876d01862422252c3950a6a0e9c08893010b72211c2f385e12cea12947ca94eb2b1e15ec28e82a71026) (ReplayFast.packedGroup 6 0x3d343a68eeb0366005409c80471e76293c0ae886b113e09340e681332d5d09360238f3b1e923d141268f4105860ed63d88f4e858713ccbeb424d800a3ca40478f4d0e9a3bac00a81b3008e3cec527815d10da23247a4844b0bfa3d0c0448ef900423c720e5c0471e760f5c0028f29011e3d343a68eeb0c62055427b84f50a5a148c0e586710be21814306860f1e8a3d3c7a084730f06112c73941cb808e3cec5278cd682670b14530408f800a3ca40e581332712284c7a2861b036a023c7a186eb011629ba099c1cb049a04cc34f8139008e3cec0028f290b0e14b477c84bd076a3d1431696ad1dd606cc16143b58a5a161c34f84bd1df2072c12681330272011c79d81b505870f5cacf41cb800a3ca40cb81cb039a3bac7a280150c3a5efc537886d0dd620ec7a1808f1df20084b4a424d849a04cc34f8139008e0014794858b0b1214bc1f88f3f0fca0d3c0948ef927123d140da82a102460ab63e98c4a849b04cc34f8139000a3ca417a85870a5a14c42918f51055a1f0479f824d058607349c487991df212f477580ff0366039c57e42c39ea20ab41268f45036a1e141508c6e855b011c79d8f5107b21a7c2c4852f0fba0b0c7a282ad0f0a3a6a161c69f000a3ca42c3852d039a4e2425e83b4855b1a7c2c4852f0fba3d447a281b50f0a1ba466082a31dcd04ce29685870d3e2974099813905860ed42e88eeb03660ab46568c5b0d5e1aa465f8a6f0e663d12156c5d11dd606cc09982c3076a1a7c09c80051e52162429787e507e20ab47a287332d5e54645ce8ba90d522eba156c5d11dd606cc00a813305860ed409c80471e76052c2fd861d14de5efc432886f122e0f5c15645d182660b0c1da869f0272011c79d80051e52162429796ad2d5618b47a281b50ba21f94a8c83f107ae2e8a2e8cf3b195a316c3548a69197d0ed634f8139000a3ca42c4852f1ea21f741da96ad0c5a3d140da878519810ed60238f3b1ea20f6434f85890a5e1f7409c8eeb036632546568c5b0d520a9c65f42c3800a3ca40cb81cb039a3bac7a280150bf61874bdf886f122e0b0c9cc8f508587001479481cd1e8a065c0e58eeb002a5efc437891710ca18742fd81330d3e04e40238f3b05ea052c2c585890b0e14bc298857d0a4629bc07f83d701ce0ab41f887e506de2bea156c61d0d3e162427b84f90a5e29b43f286a31ada28845e886a10ba20ed42558d5305860ab46b146a38d3e14bc2c487e509ee13e435186a91522303c2e883b50956387c1618e45055b0ab479b4a6d8c3a35dc74486a91d32192439b844d1e852986073830a82671a7c2c3852d14ba04cc1268f510272011c79d80051e5229847a281b50c3a29b453886a514e6072c1eb8c4c94e706d4537c5fb09e629ba538c139008e3cec1eb8d6c94db29847a2861d036a17ec0028f2909e61ac43538a6d039629be77580152f7e21bc48b86470c921e0c21c844b1e9e554c7a04a6d836a011c79d8cab14d31cb45278c4694c304e40028f290c5a073439996ad1dd606cc62996a4849b04e40238f3b000a3ca41ec824d14c218b40e696ad1dd606cc62686b1191529867a287852d8e35d2126c69f14c104ce34f80051e52161c29681331e7e0fc47a8824d097a4e247a285fb036a1e1430e86e90c8e31bc49a81cb10ce4a54775424d82663cfc1f88f5102720014794858b0a62093409893f100ca00cc9c4818d0d621a9c7a282a30f0a3b52126c1331e7e148c2be83f128f63d443df8139008e3cec12686b1186230bc2dd81871e861cbc527424d8a4615f41f8947b1ea235243f98bdc82671a7c09c80471e76162c2c4853106c61f041a78f51026609341c08a6117aa1a945ed872d149e2ed2530c5870a5a297625e808f0969093634f85870a5a2f3c35886a717fe301439b84b482730a6c0238f3b000a3ca41268f3f078a162c2c4834f0a62093c09c8ef90a5a161c12884bd1e9a14bcbb684f709f22974161818102522e8c6078c19036a1f043528f451ea21ccc60a4a5d9e7e0f1417a852f0a623cdc1768325058e385a52cc5310a46024407f4a519dd6005479981ad05ea056c0f78a591e923e4c109886d14a220ec00f804094b30014794862d002a13cc7ad86051e82180c0b1886d1076000421c84470cb61c9c7a14a51835a0bd40ad815d10d6219c44f888906160a2c162821b1a6528ce21c844b083a3d023b0c015035a0574436883b000a3ca4b2685cf1e9a19ac77c45cf80420112023c11b1e02038c08d82f52ec2011a210cf4526b23d3a023c0051e521084775811b1e0213cc5a485cf03962bfc0da8f452cd63d0427e80471e9d173e0028f2908423bac79981ad15fe074c3b08a331e92084c58a442182363c0417a84f30a62148c01e81b301ca03f45a485cf1e9e5f0427e886d1e8220ec3b084f3084210e400047619e9e3d143c18b4e8b9f046c78080e5036600640028f2914663d247c9886d1076173c77c80210081173e0aa84f509f200cc00842b1828204fc6858bb6808f181c3b0400589e6298400282c91e6e13dc1628a50800b29740238f41003a21b441d886510a24d240cd80051dd6008c0bb85cf1df2089479980950561173e7758f4101120ac602284471e8500160488f33000a089452c400582f205dc2e78005004a0ac477c8f3702b200a2325c67126a1011e437891710da20ec0cd84f30c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec0db92d88dd31fbc76146b38ffa20146ba45778412088441285e28aeb15d42bb8ba109251abe2c685812b32170a056c80301591a8ea3e81868d432e3c3fe8b908ccb1e7c3d093fb1e05180698e860117bd03463cf87a30eee0344a7686310322002406b93bc8c971ff43ff8e0a8c0f1e7c3d093f71e0518061bd837f1a7502b6268979701590f561ea8fce8ba34a9c92083f524d1162e18786648b0f1824303850a89ef0334b4042f383020bca1eac3d522d1131e314916e884308c411c916c87b33f940d591f087ab06dc85c40b189f202c21e3d72f177d0ed62708514861709740fd42c184b207ea147ce990fd23a5a126c22d051d07661838cef162d03f60d2815c81cb070c4ec40c385ba027613196b2805318c4132819480370714b564005800a3c2c00d8f6d000a3c2c00d802926863d3c1268f411e8a13cc0b3811b03b63c0479c84fd0f06381a00dc0051e16030c79c82c91e8a07647998eeb037a0014785802901863ce404e816726c6046c9a09343261a070c7a48f010be63d3c7a08f290df2006c30f95130c91030e77580051e1614c429182f506163c0407e80e501863d141ec809d1685030e00293611e1500a679d858b0b1213dc27c82c1069e0d4415f82c505ca0b541c88f2903b23ccc79c83d503420014785815326c63d2410a83b51eda00a47a28ef90df2187c11280c2876b07647998f3907aa13cc27c8eeb058602f478080e516810b0e298852301fd0b0679d81d91e6613dc27c852f0a620b0479b82c31e7e0f1c19283b508423ce417682c71b51108677580051e16076479984f305923d141ec81bd013a32040598e42858713dc27c82c105863cdc79d80051e1614bc29883b51dd6131c177842109eb071c99d44c7800a3c2c9b18f49058a076479982c905ba3d1479481bd0df217d404e80230c3e5a240be42c389ee13e41608f37076a00147858f3b05863ce421082c983ba4cea161c3b51dd6001478581d91e6606e4164933b05850b2679d81d91e660ed40028f0b26c63d2410a8421038e3ca41648cd288433bac0ec8f33000a3c2c9b18f49042a3d1404e8cd907b313cc29685230c2e11ca1dac1d91e663cec0028f0b26c63d2410a81531eda00a47a28ef90df20ed479c83d503760f640e28f290c3e089416480c287b307647998f4503760014785816d08410ed67a48f3b000a3c2c45b83b4861713cc27c85310a4603fc05e42c39e8a00f40028f0b0a5a148c0b58f4108e6112c63141d9800a3c2c9a181d8849b00149868f0a83b309340028f0b1e9e0b0c0ea81d91e723d143c1930d1e8a3bac29685231e8211cc2258de8858700140b38f0a849b00146cd8f0a82bf1cac349415d8c3e5caa0a5c5fb033e187c3244139852a05040004047844e3872002c005008e04ce2be8523012a170a04ec4f3146500160ae8133008e50247a2814b05860f647a1830b103a3d240ae80470e423d3433486f7000a3ce4099824d013a18042c4852f0f7e1f9427a8139149e3cec0af886510de245448b86b3098e192209cc139013913d60028f390b1214bc0cb819f036e3ca4775976d05ba5aaa1ecc15d008e1cdc185c13310420572161c04702660b0c0ae414b808e04cc0ae814b05871cb4410424d8c3e18747948f4d03921c847b9415faf8229920a5cf49013a1ec479d80051e72011c099815d28123d14300814b0b1213dc279852f1042207436f87210e6e1efc7a687e50cd218744d68f370e8a0934488893f02bd093656b8757158d057e7a180470d66127c0438ef882bb04cc7a8815d02be072e51489b32b4a3a4a0afc09d1ea2057c3d586991e91057e023809d0b1214bc3ee8f510e2e1eac7a4415d8afa148ca3d4133813a011c0028f3907f20fcc7a887ad1e7502767a784f30eb9011e27980470eba3d3a023cf33000a3ce409c82131e92011c0cb81b1033206bc7a28f291dd605543168f132d5a00a40e582dd04dd011e02384f31eb63d040028f39013a02cc2798c69023613f4780409d89e63d6c7a081330c02011c0028f3909ee058c432885102360d84780832309fa02746ea8f37079e26b479f413989e6023e672875719bd011e0238f4503623cec10884f3000a3ce462380b307b6335a023cf3b0422061c7a880051e7213dc27980471e52066462381e501663bac66b8015078e3cfc0478f4d044e3874439886725b24db42f9875f1e9d023e38c938e808f3cec10880051e72162c2c481d1188e06bc7758f1305ba0b5c79f834f1e6e0c9466a4005800a3ca40238f3b011e3ccc1ea8211035a04e40ae886b10ce227c444828b0436057c77c82291e7e335c62387991dd6039c52841cb89ee13d4302959282bf18b479d8f3307aa4e4c9a782c503a60c2c0738eea82bb023c79981ad008e3cec108815d02be04cc2ff8f488273023c79981ad008e3cec10883d51e8a17ec0af8867111204e47a486f9052904e60478f33035a011c79d82111e8a17ec0af886711120f540028f2902aa04e477580291df20a5414586df0dda1c0c10d82291e9a3d4479f86310c9504ce279801d026504e67a2808f1e66011c79d821105ea056c279803d03de1d8422581339eb63d02047c0051e52055427b84f5011e3d34318874d1dd600540d981cb078604cc33885f10be6181430681631e8a3d3c4358783113e039c186413383960f0c0028f29011e) (q (ReplayFast.packedGroup 6 0x1a9488d8e25161231e41809254889f113c2ab85a31a4e1e849fc85d70ba6512c039866300d21a7427084bf08fa1f9cb9a84f30b62129cb4b877b02a25fdc2368c6d18ca104463344a78d3a1384b9a85a32896349c3d085d30baa1b4c2ab93f90bb63e6c4cd84bf08fa1f9c27985b1094e161c1c8835f1fce2b1404497f511e5161e2ea8d5b0adb120c08a8a2a894f336c6718ce708223372039c69d012601ca227c0930d3901ce69385a300620a84a2584a712ee07ba034ce4f0aae11f434e85a328965cd44cd8d2713561e64253878f09c21f9c51e806905ea0fe41888ad100e638546fb8e130d0e16aa039c4a70b461e3c34e84bf08fa1f9c039809711a637d204bc5570b4628f434e84bf08fa1f9c04b911b2a1a377c227897a812f319c6f686870b0d01ce6368e1117de379c6db86430f2e15441c4943a80d3349c2ab85a3147a11f434e944b2e6a266c4d58799094e1e3c27084bf0fce05440398df31bfa31b47088bef1bce11ec21386430f2e15440348d4b053622dca2840739a4e5cd42d1944b08fa1f9c34e84e10f1e129c2ab8a3d02a216b425f80971bea38946ef8ded0ed21e5c03986a5084e15b204bcd272e6a168ca25847d0fce1a74270878f094e155c51e8151097e025c469c4111bfd025e69397350b46512c23e87e70d3a13843c784a70aae28f40a884652236319c343925305fe36c434389492256025cbff41519c2a38040a88df71bd6384c63886870aa2494c89581ad0366234a52ec3fb125620249a982e30e8d16ae2c38ca3195a603463f8bb30aa218f421385ab018a31da2c3c63f242a406c0d7912a894f168c2ab89730b0e1e82034c38b00d2129a208c6a50f2e1684343847b3042236c4b3841091c3154c01f88e093ef2cdc2c949df9a4e25da4d5c5db2b121e823ccd63307de5ed23c7c557273e4fe43d046bfac160d7c1ca89448a6f4d5c215450b833e45620d0d011222206dc943413597b61afc36586c71cf2068403d8ae109c62f3c2ed815302ae17b4be4852b0a76035452e857f0b1a163c09a853707760a9c3ad8121017a142c34d841f158a1e3c05089f6834301ec2718ae10f3206845e747f598de1fd45dc4985ac1a3a2a3ccc6c717b506862f685db14ce01ec271858317b6068404c82a50e424c54295853b01aa03243cc8a5d062e15fc08d841f060a533c3ac81cb213e29520d0cbdb14ce01ec2c197c90a5614ec06a80c914ba15fc2c7813514b602440a9815513561e3c18b81a1085626120d0c1cb034126164ef8141130906860a987190342276a4d5c3630bb60d5420f89ab2b12142c5218a63077229524d5ca9d028226aa533c07b15c2138c5e78bdb0d8e299a5edc07b09c612e449d858f2d212f3e03d801124ea5c54b1b4a6780f6550c2ed86bf2ace0124271807b054e160cb90869b07d61d0c31b8a631322296c51c8a3f14ce1ffc7884305860a4b82518c305169e28c46ed4bb99926323c3f98c948feb20343fa8cba975f2a2c0cc819d16012e869119139035e40925c7c20523652d6e6358c6f0fe631c2568c55b01e6533a563cc6b18c61334632492992522b441058ac695a32b4488347478e8e1dea5abc2bd0bae4172595c3152a992c5e02d8561298e3944bcc4b11834a0576112935b02b92c3600a8b058046187ca824b019fca082c7ec4afda36208b48244a8386a2163c541811295f7005c8134ae1881e2a0a56bd367052506860d08ad71e2602dc8f4819922c502de0cd80b68343440487781b903423f2478990c295b72b5c88090ef03723f2256bcad7200206b47f74ad783665612568c929040e4392563d1ab040a47ba319d7c5158e18cc8fc4ac7abea081c87744b5881a103c25a8006958b51f45628ac7040e08548694ac7a1d2083c8624ac5a8fa588410b977c95871034207800709c62ad2080c10117ee300c1be8c3e956b12d478b86cb2ac612da555caab21e6467410291da95572aac8c4821121912aae105820721b92aa639f86270e852a966868d1f1a2613346844a91a16642d410390b895172a2c89e820522912a2e108820b22752a1e01288818cda2202541c40d14ba001a540c6cb000e5b32514ca292fd62f641c08c3e94d329a48414a7f844a44f253ecaff14ef31ac53ac13d173d29b686c8a6f21dd297627184b68ee729b43b94a29afd6300a3b9ca2921b90bc63b982f10146528a527ca4f14b90d76267841306b929ce39d84e92ecd29c63ce81f307020cd4ad54a6f840a082489b4a5d94ba4382536d6e72192082487d4a69944208248444a65ac3e1982530c1b921f529768fe820d231929462ea8200949f293c88b8205236d293e104951c9467083484b4a29adca4622510d08f2116084c8404a1388f622fa4d9c03103dd26b623e957f01790d3e1a49381069d03460689416927f24fc65e8cb8927f32f43fe8cb692232c242098b0c916f22dc0d981b921cd22de8f081af21f121c640d85c690d71584a5c47cb896a12dc34f806725ee1f2a428c479096920961b896f88fa7602c3d6d4690e111e7e143828318ad0c0e2cf87970fde0c1c3b48757291a4f1a17bc79f16020bda0ecc1d919de33d217bc30305ee2d6a3d0c41f255d1e7e3cf8b0516022c423cfc79f18ea0c04649479f85f22c0463e47998e3a1c8c23a437386e60dd41bb8bd286e7360c1b98c228ec3010443896a28ebf) (ReplayFast.packedGroup 6 0x7249439011222245bc2fd967f2c96052a233ce651c7a0de46d0420388ce080c5144ad596ce03645b042f785ee0c7c91d4a29a84a28a2538cd511ae128a651481890aca2b5456c850f0522365c20e92769453354c61e45a397da0624706429189d22c5a101c467284a080c2338a2914e2363414e86df1f023e1420284010732168c76180311d82400c4bd8899073238b41b182f523f20a4468a80c1194a3c440d297168b47041406c8ee51c761e74a3f85a112f2242c23c847b0f1e3b4a148d1f904360f0c06d814910c2223414882930b46059c8b782570c6529c661e8203187e3094601846714520a748fc821b07861b7c2008363017e25e49ec814710c241f4b5d4a2997da28a493583c1054e47e420282dd061e29c48b785a31971319ea2f8c6e97eb47e42d1916f13b22684b55873b26ae06822d1c1a50332068c9438d0d2221080e2339425040515e61d084008407119c2d18d8d020a15e4153962723f210141b183a10406367c7608e5b1a61080e06c8d85098e00c48da8c67040645ba2d1c5a315ea30f42bc8bf7060250fc91d45a39b3653445fa92770b46365a6cdc2a7132e589c274840528e60c541858b1702ce281e3198a069b2f3b0476c84131d65299e6148a6718712f3e5e78c009b232dac06c8b6e986330c47454d8d9cae03647314d15970203645ca4c1b863648ea579cb3301b22ce2538c0d91d86395c6c28769020a29c468a44c7843a088411184c688cf119cabf8d6688cf119c6c68d9117da11f4a62841d183649dc5788af308262bba60dd4c508fa306c6cb972f2519365e23e939519824a4260dcc2717fa37bc60d8c29197e18f418387572f2136466c68189027636442b24d8d9b2e36346094d979b1a39ec06c8e9294f329e461d4d93831204ec6c8d4c508fa107493b8b7b170a104c5c84d8da98a35fe23e841d1afe49dc0c48d5e9aff531423e841d24ee39cc73f84131d192e962d095ba88cf359c22dcd6d23f2101401780b3298a1694abc85c708ce4a1c5d2845b01b231bc0de81b1034a4044888972922dd35b62d28e349acf1a646b34d69abba4d726b3cd2f2519354e0c48bec9a5f354c69786871a29310e34486911d8d29e66218c4494d319fc3d44a338ed21e5c53c4a2194d228841028a329ac706245764d5f9e5a30326acc7970a8a2c9459187690c7a29e26a9c6890d223afa6a5c1a3218534ee1c395469a671a243488b829a4f52744754d1f8d121a4473e44a18d2212821c0c381070e386268ecd1d1a961a946a24d1d8d4e1ac46fe4411898a1042621cc43185617246114d0d9eda4042685c3ef07e2476a263d28f098e41ba681cfe523de111c8f64491800e01ec570849099ff05eca3186b499e307cc70c8173190933be3c191f088b3116432d45178986145a675c62330453306c198bf095830a945604a31878628c217bc3c305ed23d600b88f4883317e420c49038ffe240a13fc39f04fd32fe2cf8cbe99031bac640457d8afa4b424f7c54713dd202629888088ebf06acba243538f460d4a2fec0150ebd161600b85fc89671614259448f8b3a123a3e7c5610f9d1e062cf878097f7102c9d0410381b6040a13fd71b04fd0d9e5fd83668ae31ff42b84cbf90023e5a65dc0631fd932b62fd8d68990308e497a4477807a11da56ec4c115b9232e00988ca98ff0c1c5744a49893e08fc5244c7985f62f7a62dc07918b658ca3a4d3b30e9245ea3b3c47b18f11996206840f089d0616332876681af035c0c282ee98fb001c27184b498f31304a7c4c778fde31da5eec73317b9235635888d52ce531deb068eda98eb07f43514c679b0a38b40b98ca498c312dc00348b18d0e22c262dc15502ae09a2629cda91a7a05cc62f48c3800e230a618c41324ed043e0878134985f0dac1bb8c0697ff1934a45800097f70dd41b58d6697bb1c64ab74bdb84ae079a07fc0cb009a03fa5e7cbfb08262ff2085c10b17cd2ee629f8b8da76e605a1d8c3b130112c1eb07850295a3201440387ef1dc52b0632c8c8694cf104c6104a5d884e1304a4b4a3d93ae1c844df49778c4e18e4498495ba0a6501c8c5453daa2e0ebc29e950286a70ebc088835292930024063957a8c8b187432248d38bbe234a488c6d1000e4fea470c1b321bd234e2f286d6916f132447048b189a21c2a454c6d12b9921ae2c0981a8f974d240a647a18332441a3cfc56100b6503a3ccc3931d7118ee31d86d925a51e3e2718ac08ef74f44801463b8c761dec76586a71b1918ee31d8ede8ef71ac43528d968eeb01f4996826e8ea71dbc68e46078b1a163c1a645ad820a1e741c187ca8b5748dc10990f28b471d74b1692908b0f181c3ba456da84222a492144bd8ea622c2253c2790f3d113e25e800682a302cc5c64097875e1e8c08485b70b4a4b8c4df97210a625c0a039c05b10d501a64888b06805f349c2ab85a300e628f434e80951a4e1434227807300d25cd404b81512cda0184017895b2631054604b8d27089e168ca25807300d21a7427097350b461e3c0a8446d966e0d0a0a8c66308fa1f9c2ab84f30b624e7422f969712b61b4c0a897f7125631b4637846d18cd025e693850d089e1a7427085b1012e4e74ab4856c812f1a74049844f0c1a174c693850d0b46512c03986630d3a1384b9a855709e616c42c3941d07220d7c17a8a5d18da31bc04b8c7088db))) (q (ReplayFast.packedGroup 6 0x2c2c9a380a90e9617c20a2c165250e40448888015049a49fc22691f9035e17ec3828b0522de55f493b845b028a41bc35c863282cb093488891f9202218141e381650c0a49fc0f2869726ca19d494795610de6118a1e3c605049a444480893f524ee05940a2c60324fe05148fc81af002a16e44ff877913fa2a942689431269a04fc5de424da02247e488881af002a0224837824d250e17ec22d860f2afa10e427485cf26ca0f1c41e445ba22217ec808802123f206bc00a92772f46173c78e8833107a18cc9a4891701fa5a748b793bb251d093688891f90c0a1c9c16c869726ca49dc33b928f0c0646d43198f2b2b3907960d78659188d05969958632803f007c048801f02ca119c8fc928d012649fc37f8f6d250e1d0c0f2805d02d6129465341e5a67e49dc24590c682cb47e400f928d2222084c0b281b1250e597c93b809324fe122c66d4165a51a47e488882130bfe007c0148093188e49fc02e86ff02ca1d0c68784cd1a2d05968fc965f03ca49dc00e8164803f007c126845b08cf065c0b3445bada6054c808928d08b60254238840b0c2e15642438fe688b70254043927f20de008422d424d803e404401491f9049a065c0de933b250d09368fc9011251a09346c49361250e1be42fa84c70872321c23384f1a61a11c2233d1f9011241bc278928f125a097c9358401079e119a278d69d045a24e448b883b112200040a08292898f4a3494385f523f21be46c49011267e49dcbd18017160a45bc9dd873b0d223a8222dd33f028a49dc00b96790b0909368fc9011251a4d8494386f9049a49fc3a1845b08e2185c2ac93db08c7345c2618d20849b4a3494385f523f21be42318439011241bcb3d857722de46d49dd928f2d3a4d9c1264463a3f24a3494386f9267e5e8c044906f2cf615dc8b791b527761cec687445ba67e051493b848b1a0d0d9601193b9008d04e6023946319d5007e808928d0052444400f91f90272005410981af06ca21b441d84390bfe116c93f86ff000205049a6445b802a084c0d7836510da20ec21c845a8273404400f813888b7173c22d445781ce000209cc029222247e40d7928d04260d94436883b10ce222409c88652672115c8da85e308b702248374457a3f2084c0d7836510ce2224436883b0bfe0054014808920de00840208141269a0a2c373821b125a4a3a0b2d24b269904e68fc928d24fe1bfc0a28138803f4444808928d1f063e1c00f820d236a05940cb81a1033a06cc8b7923b0c5a09144d081fb11e6063c159c2d728a505969469111003e08348da90110566059421c820d236a092c9478015010e41bc0108045107a23ec348978a85670594125928f02ae4a3425f86e5028a12d41599277083e10749fa85d50e7207fc64f88471fcd0ace0a2928f251a1b942458c97054a3a8200fc01f02cb025493f414b8dc25a6a00fd11120223e0c7c384bf02ca49dc00f8197034206740d993f50c12118c22b916f24765d54316880926d60b8c32e829f129d007e2ff9011002a0d94436886f1076245c22d85d30c12184c9439291089a1bdc3af86491ea601148b7861d2476007c947814b0565116e808841f08720114010808720dd059688885ff202200542c288c910da05921e3c9172d3a4a3a0a2c44d088e4a1c9fa9276805300a47c18f87028a1694abf942529ea55e4b8885c70a56025404493150d3247e422d8d7f251a0f3c6c9926b08da36241e344a5891649da233ccd70d32347c946438198fe2fc217bd0550809080ebc78de883271e8c3f09515095e14a42e04145828a00a41d38d67028a00a410189e909e20a8c0c94203828a00a41018e7b021a3a4c17b94c927c2519c1b18e8b1d2a16743cb94db27a241ea17bce931c422db41808c1a840705142b3817b1835064eb86831c828b05142d1417b96960be46da40278c4a009c0bd4175851238320a2c0291ace1b7c1e182a72c4e5fa48ff91f9072205d4b138391054e47e420291ff1f063e1c0c980b30b4e23cc8da84c70289064e5fa8c6682eb0d8c01489c9138e30945ec8147187e2fdc263886110c61684aa391b5111a25e41a093d924522e949e087450d221a343428913052a186c0ba8197031e45ba0a2cd8501b2367a014ca97284a080c0848a97263600a43c3829f2aea01e41d8879115c2033c00896c102a6281a014c203152e00a40a280d52f924b8c98a819323f2492c16e827d128602240fd927f154a18cc9b18d88832703540c9414584062a5c01483c3028a0bdc18d924a85ef0f0c15282f6828b080c54b80290212048c06d93e1028a217c434838123f2492c13e8197194a016420e901124ee221461e844b04f24a1c0b081dd22210e06064819382125c02014c02901aa506c42e97c9262a35c474a8e471d061ac4947819314e246d2014c46707020a9cb1391f90d86131c01484a52369119e98d899710a630c42338a9516c213a47f3943498630e8cb134853a6364c54214852b0a7635c42338e2110a630c46474029a0de00a498a4ca58872065c06d805f110a4042014c0d3045a0894947802922dd30f66c28d7d08263652618c18d29312d867108d712d6652646474a97840604246b38131aaf2416c2958089026128a674f8ea5099e3ada442c8850289119e73d8a95152e39c47f3841d18610e061dd926b06ce119c1c08d708297065c0f181e103aa) (q (ReplayFast.packedGroup 6 0x168e39d82b3038615de0c3840507c6347c74b92810f0a48da284d3610031135618c8e90894b06f40d1916888c736743ff8da288b727c4b588da0878f57acb62434daad21dc43ee428d9002201c65c424d849a40240dc9234849b06f40dd8ff08447417c91b85772339052e57e8223044241b209bd1ad250215dc83440198032052c1e3801e8033007c0a586a321be00647f2819d229206dc8f881b323b610cc0cb8f590c5a2024bfe834d20a647ac8f9801f026e10041e9845a8297006400f834d02960a0c14682b3032e1a8c049873f20b6118c0cc84d5094a0932231d10b08c6441a26ac1b1098f084c94044a581261cfc789862d2d5a095cac684012ff21f0474c414b803e0d3435180190272113c0a581af037243cc2198197112a18b4404898b05065634818910b026e100422dc1290d223032227c44f1f7e06f4884444f836206bc804443384ae268209cc7d5035e06647e74019803e04e400c8fe5078f47cc049873f086647ba00cc0190e7e007c1598139069a0a340a58085078e442c88384338b76416c69743c7803e1a8c10983c724f608b424f85bb07c60a4c4458887111a223c414891510c223e4b4c85cd0292135c12687c101b610e4016958d00c2095c0e784051ae50d360c3801e8583089cb494019803e0acc09c80931f7e402c1f182130bfe4d343d5801d0032403c80285091f65052e7df821320150516206844e827300f400f86a30272061c0a284b525ce0d348f790df23e647d48f8844d002a17fc0a5893910762c14022824d00420b04829434da5ce12d401e828d0866442c88491070cd217d430e844d2d3a24cc9a48915008e09341609031045a127c35b42c182ae262c1609683125e00cc0f781130cfe0b5c16e834c88670054109927b250211342fd969d126a219cbdf41458866437c8f991f523e200542ff808920a600840a289391076011421c844b23da53343d591f6828b18740a598010872112c0a291f68867061c39d86a305660a34219910b221217d40449031045a059488283e31a3e0a4c200888b300624dc2ea814b0872107a219c18704264a042fd861d011241ac116816524e20f8c149888b126e5a749d78439299a4a2a0b2c44b02c90516a6691ec8273007c35181450e7e116c0c38895027247bc8f98f5723ea1b943348a4920a610cc47985a508c716ec6974139803e051422d818700461cfc159828d008e21e441d84a5042619a409c9107149212642319030894b49ec8858015008a10e422393f524e1118e0239349110e21ec48c82270c46007c0c386a3042619a488386b508661efc6c38485052653d4568445b803e051439f86a3030e0934ad0892f05824ecc019825913165e4c1d387f72e22020a146d289042644320a2c1450046007c3518187112a0a3486f91f31eae47d400a86e30cd2188c04490532d3208fc26a887910f6126441d8919166e1ad43e091eb008203848498115023a0d0c52b44338c46086c12e96a310ea56321e6c623148a5a8a146c2b3011205c4219906b051a4a241e696988867061c109910d008e089c1e6d349110e06b61f182928273084c88686690271051600f81ad030e05141e691f323ea1b8c3488ca6879b007c1598145003e061c12681ad194e131c348910a828b007c0c3824d05b20744044814521be118c829414585660f34882910d206243cc00b8144879b061c21983c6849b093485c42b38dfa1bc494441ad803e1a8c0ab8187035a437c885910d21720acc4c59031045a0f3412b958d07a231f4200812929ba2e8a1e6c69118a10ace16c9105002e443486f86df0112074481890f3028b00840a241ad803e061c44a86df0d460934252862d13160f1c26391f30566095cac681ad1012100409b812907a62e8a0d6d1f50f82055c8ed83fd035a0f3464a85d525fa0802159cf572d5e07ec22d91db11e6268415944c7803e061c351898b078e18b444a84331012131c12b958d07a2100409b81291745131e3d296af134207ec16b9344894b007c0c386df03a202241e3843308c747cc8ed845b804200540738041106a219c7c94433804200540c38213246e4a240a2c3e1045a051414943c7a0a6084c835424da292084c8b541ad87fa476c8fa91eb0f820f344f081851929051644588372d2900a60e09356803f00a400f81ad012205120aec70502b906b69b191f9028a4444049927f010a41bc126843900ba06b4a0092870e0a06c422d8633188d06b602e808520de49fc88891f9251e4bfc379849f035a4a1c3a081b1195506b625a8051222247e47c18f8708ba11ac1e381ad033248ec8b797cd304a05544b2853e849b0514042906f012649fc88891f92afa49dc2199401250e1c140d8844508b646d431982210499116e9cb93bb043632b48b7443388661d0434c4433896a44448fc83c7032e06b40cc923b22de05540168f130022018498482d701e65d921e3d27f23f24a3c379808520de4eac8fc91b50c665712126d5ff10ce5a7a0a2d363028a40448888015049a49fc1e39287034211342fd808720de00840228431906a219c0b143c7a6e20512126c1450e5e1a620f2d65329dd05169b1814482cb005c2fc85cf29165a720a2d1f920223e0c7c39111002a06bc126927f02ca4a1c382844d0bf62c148b78155028a11c42058f5b0c1e1aec3c5853b086210cc9ba9309294a) (ReplayFast.packedGroup 6 0x674c1390f28d6b3efc0cd8ff08d2f1a5c93d86f524f11a5e37d870125011896312927d0dc649ea312c6ef0df64a222ffc2dd0d19168e2ff85a287fb2004512423b847649bc2269004845f08bc34b423b888a111c8044137826e0a940b38137054e007c09b83fd054a08ea309c62525010f4e2268b0c84770a3411d81cb0d925ad43358cf30e9a092c38e87230d1a276435981870c2619141e981290b76304a359d279220e06dc803423b81221c741ea828c800b001477f82311e5d08be11d9041045e412211dc23b046a44f2351cfbf201608347ed4697a0ca459411891a687a30f4493d468d8d1a44247df81bf21e51a3634681b3036a4022346d235036e3fc2342d283235a08e48344645a34e440c10692648b9f31643ff8c5487fb0ff409b96d30c890f562e783d48cd35b0c0c74657a5fa5c243f043fd803e04dc1fe8645812a1ce218cc31922d51896884820d2359173e2e7819f03563efa309c5f120d517feb0487ef1d6917c6818820d2091178e7ed900d04723eba2e7d109201206748b445cd8b9e17348b6822f2361173e8d39267046645922c4c5890b6a5fe43f18529129d173611e8237227914ce299841318ed16ceb9e87e087fb061c14f82a7054a1cd404385b307fa4a248d7906b04725f721fec4b507a216ec0e597dd0aee16d42c4842109160554b5783fd12ca1ddc98893f48b67024414f82a7054a1cd40ff956303f61e942ea85dd021a072c33085b52c4628ac29485392ccd15de4c68ec0884310848b6913d04724102210c577084208cc8364577a36208fc82443fda20a08348d443d1a35608348834319a172083489e4137803204dc00f857723e5088ec0f8dee81cb2bec7f24019826e007c00c80e523e6088c3d583d08447088c35185ff06310f860ce8fe486331a8c11191f30c4a4ed41e386270dea47c2111d1f309aa061c697880f1a3d039609b91f30032007c18c83fd01ca086c11196272676321c13291f10e86452499f80930b9d03961fe8319026e47cc00c801f07c2589c202933b190e03948f88743267e47b48a480930b66061c73b8fe48b6724b404492fa87fb007c00c85b3063204dc00c801f0c260ff48f887432fba0a34496918b012602247f2905325f606fc11a91db01ca47aa1fed33b0c250c6609b91f30032007c18c821b0b6617348f8822307fa45242028c8703b64cfc2e7cfe523da39dc0c343fd838a070c1fe45cd8b66178c2d986c10b9e1a8a2d9c6c903950f86351867d0b9d0c6609b801f0032184c18c83d1a68647da18cc7ab23e5096e104919c843b08740cc81a52211087685c81b122d1064e8d5821d22cd04de12d81370032007c0c981670d4619f41f086a30326061c496825f2b1a0f442008319191e0a1426a42f7901e0c620c9c19305ee261a1f0c5b31259064e0c985cd09aa19140a985b5080a076c0e180b308024d0c98693410fb25f6434185d9022a5294293852b2e0a00ea0c9c6270326182c0ee865b298a101426a86fd246e0f8418c87fd1d25064e351867d0c8a17c40c985b3aaf214a43de820083271694351867d0c4e4c3c63a810d03261f6c82d947b0a4616ca0c9c7a30b6a064ca9a95148c8b15e4312c6a30cfa5f9463a45f18cfa055c26a97ef0dfa1c1c93d892d04021b4450f865709d9096e09b8019003e19142f8825b0cd217341478625078d19a6305893084b71a8c33e825b04be19a42d286850b9a100414746858c4e198c92686d28cd30f1c37e893f221606648b545f18c8a19a42f882f7051e1734313860b29ea196a2f8c3c70fee17c42e646698d4619f412f866905ee0a3c2e686272e221b4a334c4010fed1916516861302d2061c32282f7051e09ec3594645878e09ec22d4613925a1a8a2e6c6fd0e064a02299c5a308262612159d2752629088e2ff86a2826f006415985330b6a1b1c09b96270fb2101400c894b02ce02cc2d38a2b26860454bd34137803214cc36482b3003e04dca1297dd030e09e413b85cc826f04dc049951e826f1b24a1297dd030e09e44968ac1267e065c36f86450c125b7c30981c7038604dc111844b0f0a39ca322c08926c21d0a299c2b30a66059a312d57f2dc61012304c61b2092087482045338c120acc0a980190bc61d0c27484e3080a4cfc00383150166076c7f3857d0b4e252c312807523fe14cc9a093431ab625842884625a6824b742e986dc87fb249c1fe461b844229fa309cfaf04423f6a304c01f284a072a159c019003e1a8c33e85cf056517fe12f84008b9f600cb1345c783d218c4666434d8896173a159d4250d465dd40e5416d8916191200cc5c70566007c00c834d02d915de3d591f72af2155c3ae434da3e615dc17b91f50dc60d341474577a3e647d437183c7069b1eac8fb8615069a5f0a26ac4d51002201c77043cd84660f32284c5770a11171e2e380190e7617c699d85e383ba10122e3c0190566007ca1285c702db05b48f9428d851a1736647828d0ffe324a0b6c7ab02da47da2e3c73b0e7e47cc0ef8fe5038e4524011819723ea19a437181cb0f7e171c11f808920a5171e3118cfe8b1314bc2c487dc8b8332f465b43b387665fe2147c28f1002289a2d1d6091ce115de40386e88a133a043f68e7a856700640b385090b461cec00f82b30032076c2bb45a38a123db400c45098032007c28481670b4607b4018873b130d)))) (q (q (ReplayFast.packedGroup 6 0x18d435d847102c224a407285bb1d6105860b0888b052a437c6818a1923d908ee42e86c7010508ce11d8608835b00d401c8267035a08cc0e880890e820bda119c0350072021403e800704c605540028233030a18446ae4233806a00e40e581ad84c6100209cc5d3027103960729479089609f20c9c3b3039503961e98fe4807300d4002803926ae064c04881ad272e4e441198717054e5f7407286850bc606dc14641ad83260a7c14d82f68327001401c93570466064c1ec9397029606b43a08093089e173a0d6c03907b200d411980050e4e18b40d643d9832608cc002803926ae0f643a08093089e0f845ad43d9846600d4002872707c64a841ec43e383960014302819307c60e64995826e87c708cc00280350e4e0f667898098832708cc0028039006a18c438a8193035b5ab404c4193846600d410d82650802135209cc5dd0d35039688690310472432a01cc039006a055400282330dbe2b8409c83d903a21d0427484192afa03949cb933d0306095c9cd94b50a12168c0c98fe70a6503960c381cf038607440cb8155029651e413e80e50efe5f740c181ad0c1a1a6c7f39634835b47dc5c7910e832749cc83391ed24c60f8c3e096c881cb064c48b8891035a0394829441980620f6609c8233006a0f640e9842087b30014bad8233000a1c9c04c43d39fb608147df427da20a12948f641938bf21934323844b0c3a403209cc233006a001438a81390325058643488c708c605842fe9105043b005c20c4193800a08cc3888035043a1b2420281930b8e07bc6798059030e4eeca3c8aab0f0a159210ec4050395064e1198005006a1c540e280988273073c04c40358aee04e411986c9000a1c4438b861b006a4d5c9cb8085043a10a42e740358c3615dc09c82330d92001438a87110e2e1b7c1ec9357272e00d47b38193030e51e42dd8c8f04fa452486f8fe50bf60f4a01ac6250aee04e411986c9000a4e5c30d93570e2e1c441ec86c70e2a10041d18083006a1aec2388187125208ec2dd8c9c8c4b04e411980050e2e1c5404c461b8aee04e411986c9000a1c5438b86df272e186c042805d08520c640c389290b76363c4c48d7c8c371c4438b861a85773a9c7588ebf09823b420c9c19323dd029605282ba8c374d8c0f54609a4f2401c225926c8b9b2c3c65b45c18b821c1c38091f08b8347bc38192788b673a7451445778aee05120b0d10902c249ba2bbc00526c604e400287110e2e08742bb81cb0ce21a6c2ec85db0c1a2d6c0f480b30b4e320c05c8a528aef00149b18139000a1c4438b81eb07b22d6a252c20523510ff6206840f18c104e6002813907fa1294604933c894b0bdc002813907fa4e5c9cd933c888709c49cb43fd828a04e400283fd0c224caa1fec4a507fa001409c867708861a6a1fec3fd094a08745ad44a5854e072a1fec14503960014394800502723dd420043d987b245241ec84a51f9d0c669b18004827300149b1813904671a6400241398466001409c8443063210141fe80b2888740f4302842181261d021fec1870d363c3433a8673273a28ac08a8cae86330bdc1198139000a072c18c8089010a40f41eac7410cb231f4002957d030e1a6c1ea85e90cea19cc2218a230fb90f5649485bb0aee0f541f18d0307f90f5673884c11d050c66214826d2fb908ce09c8039854a00e2117c00d017904e611781390b660c642e78b5b08521734119861b181253b41d1808906c61adc2dd8c7b175a3214ba4810510aa228c0c3431984d60e845ad422f827216cc153829b045e021c210422f8632315a09cc5c107aa04e40498085045e10a413686090b7647d43838d9c8c131bbc2dd8d9c87ab170400283d526fe17749d345c1800a170409c821d0e4e08bc042842904da16ec6a445c1854e16ce14685c10b6604e4bee8085085108ce8a4918b046647d22e0c28d0b6609b40428138845f47bc3d09166843b08748a495fd23e104e61178139229116ce04385b287ab02441ea45b388425f749bc80048b1f00b4078831101ea141a2c6c60b26a9052e0a5895a849b09348f891db037e3f92227c44f21be3f940db91f08af338341808b4a88c7118c7df44d583961b24bee44b7907e20ca231c161200900ae015896a8853182497d43e18af20a321ecc3d9034a068c80443c7aeca511a117c13907c2437a0a2c145078d03461ce80d0826f092c6049331026d05163fe8eef0fd63b9209bcc090b6500662f5840f12220512002c019026e007c002803985420bda002c1670032025426a8005026e007c00c829b045e0a842148039078d10a600f8019026e001426a829b045e0a840488428845f189434b9389039a08bc01cc6310cd65ad40c8839d0eee00e43ef858d0cf2593a214c137003e00641e385c129da1624b5783ed0d190c664018c54845f189c36c86d5145a19eca7d865e81db467491b820d21e5001600c809509aa0064150801f01da1b0c21480190c4a092c34b84d5026e198c4988977145a021c002822f030e32f41ce8397063234bc67891ae88531ff44018d9e81db04dc26a80190d86007c23183c7010e024415085c10d6a0fb4117824b0cad00162178005085208bc25b83ed073a1f6c2bf858f0d6a048423580ed29411b0e26a829b0031135609b801f05ef135417b87fd100a3a4a35bd167235608cc93e46b58d6a4c2c8ac46b58d6a) (q (ReplayFast.packedGroup 6 0x4f9cbc083b5287228bcac88db087ab046c07b43d39e2e58ea1ddc76d29510ee63ab8dee86e7399c72c80d9180908ee1e1801d0fce206c1b983c311da53d42d2835507722d3c5a2836f1686133c084952f0b061e1c11d863d2e322d1c59488bd167d0ee61b983c30b4a09041d9c7550d3253d4131841d0eba04ec0858cc125650dce1e185a51c2206245f783c304810dbe57497d1169d0cfe19f89f6867b1df4592433981aa0eea18ccb2117890b8e3df881a85c304ec614427d80fa1384014424186c208ee08487a3075e26fc1b784b32e41086640d801d803a205c6ed801d1022205c3f385b9043208ec5b89813105a12fc26f8e75030a3a04744954308f65344033827d1d1d08ee2dc8355030a3a04a618e750476098c747423b8eae23ac32793d312ae25b497480691c460e9c72642198b4a007440b87e706aa13aca4994f50d3a046411d820d8312302c6088c0d0f2e086200ec96f1022083400e85a5102e2e6c2759493023204ec622823b8b064c6c11d401d92de169440b801d0212090211bc52b000e08da146cb7b17162ce446a8b84803b083400e87e7157e530c27594930132149c033813305190a566fa941519c90a3675e879715f22e445c28b7b164a0ddc20994150d22259c4b888e527ce238c3b387c7092a2e2c34f885084fb1d9c24788e684cf2da45be8b271726349c83e426382361432106c20d049f04242d28817048313ac2c1931b292608ee04580070a560d8411bc3370676105c3868a4c8433349c034420d841a2044be88bf2841b25bc3b487e706aa1e5cbe88c7f09d6524c34e854130661e344ab93d9278201a40d6c5a11bdd064e2a387570b3e2c1a0c2cc1901b23a020b6cd9115d9058609d8c44826704ec5f8401d810e0072045c5a525c614ac2e1401d854a0072034c59f20f500d62d294d50b8500a603484ba803b1cdc3f3881710221c8439687330052059c14f85b106aa1694a7a94930d3a022c291852b262a23cc01a8133003a31bc0c48b9d1766268c5d54133a0363f0c80e8fb1030a3f7a00ed49329ea1a7420e852b262a604c1aa8133064228c47de98071fea3ff47fb801d02d904ce0c4864315de308c1818c1c806b04cc0c48c0b006a28d480e41339aea3a6c7398c171d0e39fc3cb838b11a9022e49d80698972149c2bf85c2806b303c60c86b117a100a60b3803500521cdc399872d102216c41aa829f0116311c34e813330261694a7a811b02c2107447980e5088e01a407090a881cb4ab4890820d237d022e01a87370e661c8440b808b225a06cc92a98130641022ea7a829f006a1cdc399872d0e421f9c2d898130b4a524c34e85230a4e14ac25d9315083a23cc04590732572064c892408b8b62169447985b901ca022c83884470e35039624f80e5047235e45ea803f15e5064e8e28185841a08e4661403580521cdc396881106aa00d462385b1053e04cc2d288f3263e1a740b0844d0896061420e91bd041a4aa20c2d11f0d3a10720b0cca3189e32841ba869d0772326a01ac1b7037e00a439b87330e42204440b829f006a3f1c87e8f2722520614226819302c244620c9c2dd2d7e5bc418f4035853e06dc0df80290e6e1ccc4088355006a11dc78d903521ee06140d6869d032506b611c8241219e444c16e86688327064c321803f30262ce20c9cd7b1b02360cc098303166106162d8855d087a14ec5c64035853e06dc0df81ab00521cdc22681851022205c2d88035205240bc2ae855f063e0b740b09032830b0a7c39b827510221b7c3f385b906aa127c26b88f1122a3204a7a871b0432220c45d83e506c60586b9283728053059c01440e5a39223d48df40c38b3e1d5c2a38968805300a440b8cd70e6e1ccc39688110fce0d5414f81330d3a03940618193011608e41208161238a4a5c19c81fa811740dc83a820d0116412a0b0c355053e064c11c81610309064e6ba8d771ade167c2a38a32830b472447a94f5083a46fa0b0c133011503966498c4d192a06243588ba30b06322a061c1b7018640d404594f5219e08e46ba86431ad5030e0df81b70d3a1134061808b29ea40ac6b58e6f1cea39cc11b89ee8187113436f85b9093e135c47b886129ea051c0a48e73020639b201cc021110100d677b9029205e253c17182e1177100a60b3829f0e6e1ccc39687211022205c3f3835502661a7401c80350052022e2d881fb2ac60cfc19e8e28806b335c01a92c7041a44b201ccc93192a3234b6589a50b3e2a8a01ac69d036e06fc81d9129089a53d46b58e6f1cea39cc11a89ee8053472c0db90d4803f007c002c0390186022c01a80390186093c9c48005005203940b0871703265acc14681850395064e06182a502c106162ff858882c30bdc072c0c3054e00d401c80c3049e039433596b329da0512072c2a1018500a601a80c300520012061c0c3010a00e2061c03500720394335803302c25a9cb5980c3030a162416e824d0519061606181ca82c3030c01a803901ca19ac0c9800501ca4d5c01a803904c6030c0198155285a4e342e985e1089e06143fa40c3806a00e4072840501861002072c039010a039418c81ad007200d400281610d7202240e5823b0e8218141ea423b806608ec3144161811210140e8830f0c521d02072c2f7007202240d68005272e0c640cb803500660f0c20281d1061e02cc2e0819509f6) (ReplayFast.packedGroup 6 0x5cd4272875d02621a641708187011e0c643aa92d485c303ac098869902165cd43ae801d06be0d541ea81ad0d220b8421e971125aa1ff42729735298a55fc1f186a115f22d9c5bd833b17150f8e96a87fd2e6a06b427294c5083a4acc53384511cbe1e6c1f14451882637a221ec69109ca5cd4a6297111f323e740d68451083a10f49594451986e3974765879b020a11ec3dd443d8826379a170c4e52e6a5314abf85b92cba3304b88833f1b961e6c1708b9107c75cd4a628ead2e223b34082905b097e55e42958529018234946cc83a105361f8c465869f0b16194465988cf116d0b8608284ef1bfe0b846f443d581d604c4085801d2e6a1a643ae8df52e6a04cc6f9868922f10d1629188f2826737bc3ab8df4826343fc08540eb826204cc098801d11425094a7a83d501d60d140c443d582620074450875d2afe042c40097d1198231fc930831b27660d821d9d5790a56416c044931482670074abf8ddb02662d3a075c0eb18290cfe3fe80d885c30cec424428f8db6195a127cb6f049e2e5a085c28f003a042c70a94250fd63842147c01d06aa042c82d84bf08fa5c44a1294f51c2a0a3c6f78edd1d9a1e5c42b82e0851f37d47088de9189237fa085c01d02160a3ca1287e90ffa384a147c01d08fa1d74abc852b2afe16e41aa94252e221a6419f828f1236339c62192d4867f37bc06c981f25aa60cc282863a851f11f43ae81ad0186064c3ab92d501c634cc231410b803a0a3c00e847d0eba04c400e94f5031260cc20e810b256d04c6084801d02610cee23d84c109190bbe3bd907c85d71a2ca0f42e381c21142147d4250ffa0a3a131c263172d0b862d087972b761edc348808e852b137c82d428d8fd63a6a131c0530fd62e6a127c80b0ff22e6a106c7570b3e4f1c1758a3680a71fa43fe8b98803b007402987e7041a09060c48dda841b53d41318053003a08344088dd929ea169412080ea841b014c40d94f5003a014c3f385b906aa13ac34e824f07c6083410cc0d91bb508360c2820d182d06b62cf81ac81171384954401d8116014c10c88ed003a0dba045c219027600741d98bee803b0074045821900a6206c1d78360843325bc408821900a61f9c1278bf3031204ec5cd42198432014c17142378d121a44613421980a608641b0422ba53a0ef210cc22b043213acc0980530f7e1a745f883770eba524ca7a85a5003a16c40868091051a4b8418d811b083a0a541df929d06762934291833f046e252c7aa4295a482426c170923c851b1f9c029822b043213acc09879717e20ddca4994f50b4a00742d8828d010a00a434f87c712f24f6414a428d821a0ddc2918085067e0bbc1ea813b05190f56134894106e700b403042ef8a5614a411b8337005a013c19082ee85c304ec61a426785c22e1211dc1db2e520bba115c7bf00a608ac897981284571f9c029818904321efc1aa881b18fe13aca49869d0a823304aca895727b2030c0d693c08433014c3df824f103503ae1158c0c811b5af4137405380a60d7c40b881507d600743f383551cd2022c7088e13005e38142dc806912ce4f9c1b9900317dd014e029835f102e20541fa87e706aa03ac04694f5005e246c3ae8ce70d121ed44b889051c122d9434c971304cd0236075805306be205c40a83eb003a00f43f383553026532425f879312361d7410c868929ea016404687b514f208ec234884f0b8908ee4b689011bd5086638d8d051a5a24043cd896d00d103ae02988151c29014e00e83eb011600bc3ae881707ee1f9c2dc835501d61a64029848e81d700741f5808b005e53d41af88170fce0d5467286890d32107475e95bb12ce2394075408bae42023404540eb8d1203ac6f78ead1cbe30e4267920b07063b34270929881d737d45f88dcb20c237a2029c7970a8e167c3ab80691466259c31e93e70e36269434486ed2439007610c8053047600743f3881b11da11dca5580eb087908ae6058c170b923042075ccd705ea347c34c811b01d50866029801d0fce16e41aa83eb06be0fdc40a94f5005e1a641ea822b04321294c088494845716e425985bf302208aa259c5b9299208ae53c80d91bed086617a85b90456604410c84d50eaa12cc7da44d595d203645a2422b8eba53d42dc84d509ae160c767808b2e42230436c81fb097e019c11597cf060215ea26bc4d7060236bc06c8bde89af209c3cb8b490b3e01a4519896715ee4f9c8018ad489ab0bd42dc94c901ee12ce0558193091f37bc06c8bea87ab384417a83d5169e123c67244a5af2a532424acdf301b22fba247c68902363ed223bc62125c1099e5cd8267170d118e6ac871a8433157caaf4053847600740298dd929ea098c10c80530b4a090410c87e7003a08ec029875d08c253d400985b906aa10f41f186870b421ed44b88905083a1a6495990211abe03a407080d90a063a3221ecd6316dd06160c28e9a8853175444d44218baa356cae34419812a39821f1ce7f0312303219ac79d06690f869e895ba84330864029c02f0fce00741f583f707ea205402983551c22384c0618e0480a700bc1ea835f29ea014c1ecc08b01125c82029c75d06aa0f6441383e10eae030c7ff8dcd19ce2d44070879b00a50f867048beb1b8a38dc6f143d99c2a33945a78dcb17e2381c344859f07060414a1092030ada48fc7f98967050a3534977907f01c2))) (q (ReplayFast.packedGroup 6 0x25ca0c8921121a1da42b840978116150c2cb8187022e025c0ec82a70eae278c18c946d00d20cf458e40698ed223f432793d327ce255c4b68068867b12fc3ab84ef16ca13fc06e843b0f990c663b4891d123e24849f393d9121a01a603482f5278d0c0e1ca82fc83b3045c04585430b2e061c153879703b22f1c5068a0f02124fc4aba8cf519a21dbc1c38975094612fca188d2283b3025c093d6150115025e093831903b20c0c0458543030e330c04b838b015619e459596588633049c27d808b030e0bd4188808f13c634644f7838919d90766093898303b20c0e27d808b030e346404789e283b3022c2a18187012e1d5c05589e3165633ec31a8c4680d31e5ca6d942900d1049e2b3808b030e2efc4f18757178d045e69a808b0b720f0c0c382ab1a2d025e3ab87690a86165c27785a92be251d44c08f35024e110447e408b8116338438d85450aa2154c66f850d1649022e670811719ae1c6c04b85a5030e07641b1802f2896337c1ec808b06060c643ab80d90c7a346cc14970f1c6633ea0ecc1d919c2045c66b85a50606512c670811719ae00742d28109024202ac38d8097005e160c66f833d1a72346469a84111a450cf6670871b012e51d468d85c91a6d0c0e670811719ae1c6c2d28bc7177e1c5ca2585c917890766670811719ae3aa40c381230116036467087170e36025c0c38d1b063218f433c408b99c2045c66b871b0872025c2d281871a7200bca2583191a321a6420e8cdf099e1a1c20884130116348a08bc11719c901feb14807f2e4100d62c18079000e00d415984eb0831045e04b8117060e07641818d05027604346708717012e169400e818717920e9c090831319ed0c0e0ec811719c21c5c04b85a5003a04ec65f8bc912e204244828d550241076608b830719c21c5c18183c913dd045e58a97d10ace2eda04bcce10e5e335c3998811012e004c19e8117209e1c6c38b97d10b922efa04bc0130b4a007404b8109295604840ec80ab0e6a4fac69a8a0d003a1c6c2c18699000e346469194dd09921a1c93d4735830e1c5c5b295d327a633a44b68cbe8e6733840098b150e5e338466b8013003a061c23e8bc3011e1d74477929106364ecc8a5472f99c2061c2728ce5176e036466d472992a220621c1c7572b95017e18a855b00be07bc986963913510cd61c18335017d186e00e861a88231044352896319bd1c9e2cd88968e3b54ac40e471799be1c5c2c180070e3610e400e89ab1f211c5e66f8187005e06245db450d81761c6c21c850c8e2b0e541af95db28360424a5a82fc8e1b0e741af895122f61b4449646b384ea1acc3804707842a08248d691b30f064672375cd89040e08548e846e5b01e1b9489b820f21b11b96105821723a1144e289920f242a1b9490b45138a261bdc375921a8a27144c9084701adee1bcc37f92c68d671bb438292bc8343068422787370d651bf6107902a8df707eca3c46f583f62b12374d5630f4a164a371c38b11d116ae2d591da8d9b2b140fd82012e7a1b349a546c98c164c8a361c4f717a51afe6d98df90ea637ba178c13d16a10ba606682f105d10ca6706832917d9173e2e78b968d77153cb304263898a098c35289470e111ae603e88c28d6f37a4a6f8e068d6b3834b168dc71b6a2d2cae58e0e8d4312943254697ac5a383217fcbdf05fe2fc2346cd6903f9121e3ab88e880af015c2434685a26249640d9901e8cf71f3c33146798ed21d5ca4d94da8cef16642cb8dee8ceb0aac61340a78bca029c9d44673855637ca335ce631806036472b465f89ba2d1a32bc7e72afe192e3258e0c8c832bfc1888c5c8c7731cc1888b028c6b190cc144629aca23832312d62b1cc517062e08e3a8c1b2e7c625838b18e1182630686092f52352a199c547066518863b487e92bb1186e1cb8815080118363048fc903323f5a304cfef2f5243ba2ffcb9515ea03645c045fd96b6178e6338bac8b9f0aac5c145c78ed21e5c3f487572f0a4f1a169d3bf070e0b4a2e2d3bf070e22644bd94da8b831fa471e4489a826122435f45b388ca31bc70886411bd10066003807d0bb200622d1c5610cc5163e2dc962b0fda39aa2c6c7ff0fda3902289c6e12425129640187ff1c210d3e0858513015904d609a84d1094904d65c184cb16fd043e3ff8b58819f043c0678134821f01ec08742fd85fa0d3a1e9c3af07a5162eb5a96af0e75162635885168af70e7c62d44ab902630c21e9c9bf07a612aa1f1c29f07c50d162928344851b1ff41464263898a34a2029c05304c515de18a858e8aeb071c2c643fd87fa46121ddc301077515b646f862088ef5c6423b41938fd2064a15dc5b3057505960de81648ad70fac6854537803a4fba299c093010a0ff4159450989f22522282c1ab1609140eb6d8b1689af15ac2ba44d58fd61f4a208c7eb082112ce5458a908103065c29b407f8102001c03f44a589862e2224ac2a10141123e40188b0800b00148fc448d8fce0012234c0790565118ebac878f08a601f43658059265a4da4136445188a65d6421a8060887b07ec8cf42438d62090cb3943e38d961dd43c74339a62a0ce4b9040c38f2e1fb4bf080c287ab09ec1428c4c8677200c19d43b782e607cc8a24131820a04c219dc59b2bee132ca1342e1876e54849ff413186fe490a085c5a1109103ae03e8b54803b042c00e85b901d6) (q (ReplayFast.packedGroup 6 0x26949e788ea87bf001c16784df0bd617643ac840b0bce4adc22092c487af530c167c007081e0f5cbf783df059e2a6c5498a8f0eae278c5468411127a47ec40e869f08f10b3e1678789087610421dcc3b9157510461eb88210bb2179c34997ef0bd61d6495884108877001c2068452859f0b3c21d800708fe5f444e1807b15c111fe1678c7d059e10ec10d83d7000e1a7c38e86c72fa211e43ab8491138911e61ef83d72fde17ac2ec8759000e102c95b8479258a240c26d952688f3102c1eb97ef0bd617643ac92b70bce1106245869b25a90b3e10d85e70bc20b3c36a869f07ae20842ec869307be10ec2a6859b2fde17ac3ac800708165f442208acd085e2ae44e792b725aa122c2de92c5123e12c49ec853d197e2a22220d7d10a9a001c140814103ca270c73c899e83cb079424742cf8cca12d41eb88210bb2179c349843b2fde17ac3ac80070bc201ec26e865b059e062460f8757138910ee1ef83d72fde001c20585e70bb22b3c55d843b0d26208456f94bb0d0e4ad420984dd155910ee1ef800715c201ec6b043df87ae5fbc5648ad9000e103c1588ab700f6500c5708aa70b922b4a1ebc00707ae0f7c158957502125e7c24843df87be4ac42f385ef07be0f5c2ec86950832206400c81ff009217ac3ac8007081e1034b228bcd2682435a217c54b15bd10963c1921c883317ac2ec875908232f3496a43df87ae265c206800708a612443c48c7d0d3e2b0c15384e30092179c2ec869b08320f7c55d8def157a270c550854d0eae01a4481838b2a36111433c43df8b360124205869107be1334c0c84112f8e0d7c5424419958617ac2ec87590816212c0b48bcd21ad1046266954487bf2ab455789c109521b8a1ebc0490bd617642f385ef0bc259f41ef83d6801753a400543df800e103c20687ff0fda2b7c1eed4e915c90f5e2f085ef0bd617642f3967d000e103c56c8ac908fe2b4c005893d13322a9c55b84bf09410e161588385031225f21c2d6cf13a50ac656c8831139507660ec83db07be48da0ecd1f307ae478a0c3c21721dd049e3758d892332083c90f409787ba1232047c3db23cd022e0948cba8093012404585b919ce27cc4fa809719ae023c20a92de811f025c66b8ce513ea27cc0248ce70116061c7288cdf011e049c66a97e919b6338c4f184d119b25eac79a412793e6394466f84ef011e159c5db808b19ca15340c3879b020a336c4f1955719b21e7c66e40a1a6865f62024cce50f7e0764045859b012e335c024835f2aea1244050813d13e633540938cc307d2146c66d84bf098650c466e41d981164a7c05040498092337c04b8cd70b4e1efc084931b2aea048424889f32949049e5db89f513e658ca08bc54d2de9028658a804919be27cc72840978562022a024c08b0092335c04b81411629025e2b38bb70092335c09f808a8093025c66c804909ee0284045813d16290286024941b176d012627d8187022e0d7c669876f024e24749f381d92872551c69d950f06c61a7c02483850d4a104415394fd063202cc0508bc688232f14aba8cce870b2f04aba8cca8093012447f807d17690766093891d27ce334c04b818703b250e45de41d9830e55d469d8cc8824f045c04b808b0b72061ca368127027a07645de8049154907660c3808b024e04f4a3681170a8607641c294ef09962efc0248d12870b022c0c38bc51a2e012420841d999a6022c093813d022e0d7c2a184fb03b20e141ca80a1016653f21c2c08b030e2efc5da8a3b29ce2f020ecc4fb030e0b4c0ec4127822e025c093970d084a10641c289af177a26c41484425830e022ca36854329de132c68384fb0f3e344a20cc08b0a8613ec0c38d0f0f3e345c208ca3b1a410e166698389012e061c045946d0a86165c1c282a71a0e34443ab8069159623a21c2c127070a280c5008290870b049c0c3808b0a8628ec1c28007140a0a421c2c4fb0f3d049e04b811719a6061c045946d0a8613ec58d8b1d09a228ec5918b1f29ce01245898ae71a7625ec0938899070a076621d8c46822f045c669808b0a86165c0c3876f03b21044680837d2c86130c68b44118ede025c04585430b2e13ec27785a9030e1064a3f837d12fe590c2088bb7014210ec66c44198f2e1dbc04585430b2e061c20c8975098633ea20cc389198e55d45dd41d9812e022c2a18597030e07642de891d27ce51fc6808cf9054e13a420c41d9812e022c2cb84ef0b52061c25f84251412282c6878d011a4251fc217897903b22f1424a943083b31e743b781d8884b12fc04b84fb0f7e0a9c20c8425176e55d424880a1087634244fe943088770a9c425865900ba185c4d94425830e51fc4bf885b12f21e5c25f876f0116150c2cb84ef0b7216a4062813d020a4bc4ba4890b084a019c23c80990b5a2a9402d8b1e8833022c4fd89f919f233f4a188bbb027a140c58c441190b60314082812b093a23320ecc0c5020a4f7c2d6411799a6025c04585430b2e061c3b7811713f233e43cb81d917760e2409e8975163212fc28141d9822e1dbc04585430b2e061caba8cc712ea134467d41178ede022c2a18597030e0df4b2184d119b5025e08b808b0b2e061c04b9419123a4f9c0ec8cf525e650e46689575178d076604585b90f7e025c36f8819022e165c0c39419123a4f9ca0d8bc7024e3f541888cc519a1045e0458597030e) (ReplayFast.packedGroup 6 0x48743da8de504f61c14376896712e2352426b88e312aa54e43288dfa816300c492f92d525961e0c70640a586e20292056c04906be0074aac8b2b18c631ac632981918bd029605283d706ea0b3c34c80ad00921d548748285003a0d541af811b016203dc003800d2f422cac0498ac7224d02c63aa908901c601245a58b45167e134426b9819224e0d3c32f8b42815b001c34c8049059e1d541ba83d7014a0ab41f5800d003a0d541af811b040a58cc0588a2101c62d2c5a28b3f015a09562a68b4e8163046c1af837d0a6214bc0588f051ed23e2c176825486fb047c08c811b06be0edc3b58f071f1a038c59f841b15d1081608f811902360d7c0528375059e1d5434c801d2ec2001c00680492f422cac40c86630b661dac8e4820524290ab602491371f423e8c90f8205076e4742052c3d706ea0b3c3aa869907ee0dc489b82ad07ee0fa4951835f023642bc20580e306fa5324971941b167a0294206437d85360a84068860118bd0ab61fb8699059e1d541b8913707ae0fdc1f492a306be046c85780e308160ab4a64941b167a2d441be8b3e855b0a6c15082ac881706cc048902287af1a64167875506ea0f5c1fb925f003a1294325925e87af01243aa8f711ede1dcc1dbc35f01010dd602482cf0eaa1a6400e83f307ce00c41fa83712546487c13d828518963194635827f29762e7c04487a686e30074350422f809207a66978d33027a08da0afc675188102069968119023e295a006c081148600340af81e8801f0a041ba88b9001d07a609f89b682bf00342b381411321003652d800d003a004c0f4815702a6264409d89b70562057c117869d012a062a006c00d03d30204521400d83d2296c1b8800d010226dcb748a62801b003415889ad076e1a7439b808110350ede00682b1135a04242d2801d01020edcbbf437194b607a41b882c782125c0429582c6876f604c39b881a86e327540408a9d2fa22b8a163c09529250a760ab8159003a0d8c1a4837506ee0dc41b58a1d137a5c6c53541e994b6055c0a9801d0316057e2d2808102be157c2ab822f0562290c53197d1136d057e2f485db0b86057ca3d418b958a0122040c5e907ae0a741fa85db07ee054c0aa818b0d2a1c940f4808113b5062e00385e9001a0f5c14e83f50bb617b41f5818b07ee01240ab815302b21dcc4c98a4f058e28e214ec3d7003a296c5ae80070bd200341eb83b707e6176c2f683e9031628e4024815702b20d7c51f95d1142a0a7416786950d12103495143b787ae103c205841106be0f5c1f3801d14b6012451f83b714720c44a0d8991027a26da1dbc15502a6276c3048157076e19bc50a441187ae00745ae8a5a881f00c4205c3d702a601242f681570bb6298c3ad811b08161dcc51090d701c61d5c4c8979d14a9103691782c724bd102e2ed85e90d350f7e02485e902ae054c2ed83b887af0f7c99083d7059e01242f481570bb6056434a868923350f7e1eb82cf009217a40ab81530bb61a5456283f10dca1ff453143dd87e21b921ebc0490bd2055c0a985db054e0ee634d8ac4870b001c0ca803305650b3e003838517de297c14a8e0b003a3e4400382951c160e145f782b101560b3c7098a5f1c0a0acca7a858300f2379c6f98dfd1a3a292a1c2c2cf1c260a547088df30fd20362167c007052a382c00e8a5f059e2fbc2c18dfd29ea3e446f38df3083a5374702841309821d74b2e92aa859f3844167898703110b3e14a8e0b0092205401794c51c0a379c6f984130d321d74b2e8691083a4aca158c5a5003a55aa151c5d30c710a561518dd9052a0a8c6ec8567027e2fba151c4a5078616e43398e10852b05045a6421f82822ba2097c00705362cac02c93dd03060062005c007009a4c24005401983da4d840f3400baeca0042003c12f00160064003840b15625bcc860852b2f920e12097c21f00160064860812f0561087e00c840b1562265400c96f30a5604f400397c9137504be00c96f30a56169c2f385eb0912502c3d497388017001c207840d025e1ffc3fe821f00162b4a10fd0c1003104be00c85e70bd617bc2f085d9025e2b7c860967c825f1f9c003840f081a087c56c87ed07b9006600382cf2e2204bc167801d0bd617643ac8007081e179c20680490d36006426f8ab5096a1b2c390878904f20a541ad8691077254ca14ac12f059e007414a40198bb2179c34d8049025e0f0c167801d000e103c2f7840d2562206c00c878904f2591414ac35b23e504be2f385d9025e0a8c0248295085e1a5434483d707be1ff420c43df859e001c2c1882a87af1044167429585460b3c40b8294854704bc6ab8a9a852b0b3c10fc295000d04be10f812f0546001c16784df096a1b2c00e85eb0bb21d642f38a8f0092205c0ff869b2522475410792d4854704bc10f843b151d04be10f82cf025e2aec3fe8ab8825f001c4ae812f1575087e167801d0bd617643ac8007081e179c20683d707be257426f821f00921a6c55a8691239e5dec945820702d20a8c90e421f843e2a6a1efc5d90bce1a4c167801d0bd61d64003840f081a0124958928b07be07fc8e782072c8a48721efc2cf0bde00644cd43d787ae0b3c21d8ab307bd10ee2ec85e70d260b3c2f5875925624b54208c81513350f7e54d8a93151a172454c43d7859e001c4ae84df096a1a7c1eb83df102e2a6c5498a9f151a))))) (q (q (q (ReplayFast.packedGroup 6 0x214a23809300160edc15b80cd0e2604e41378190819b186439e8a812d41023604697e901f2023415381970092119c08c809d0316044c0b9863307de1c4c13680cc82e70a9c3f391ff04d1044e08c846701f20234191890f054e0124259811323fe18cc22d81730b1a1702089c18b29ee24a425987250e2651e449581a5033e0214862902d150e43aa07cc19702ce0464153808d013a03e42008813032e044c3348259277651cc15c81a085bf0264b5b8f1302721cf215cc1970eba117c3a38f2509e6156cb5b8ee92fed06861539473032e4da449d840110261f9c04e808d2e1a00344878049057256340d086370e7a12fc7288329035a0cac1a788ab0c8616f418c8de285730a9c200872b013204e4b5b41a1854e100440987e705ea5c34006890f009256347288329035a0b94195854d069d044e08c82a7011a027407c840110261f9c00681970092068408986370e4a563415c809905be5d6403a85032c3a001c04e82f5011a5c34006890f054e0124728810d27ba531c09085410b2a0b96194832b069e0b94af1434f97e20e246dc42e59466171c3ab821705c90cae700903f1bd50c9e887913505cb085487642df801a07fc28197668573013402d80852ece2f740ff4113800e24ac79880f5009a016c0429447022603ec15c82df08861cf216fc92d0c5e1b2c362850883431cc4049892a81f30a9c0cb83ef07263dd449680f930050276153819702ce027208cc35f011903ee00380f3078d03e65398efc811b0034487808d01f60f9c1fa846701f24dbc080810f03f60fd4153819702321824079800a823309649dd947314a2046431692208233198499e873a8203001c528858681f3001c0808467011a03ec1f394c907ea003448782a7032e012408f811b02320b7c28795552ed254dc3ae80f9034209a4495810f0b0e181486b8a4f06a618043ff8dca8343001c292800d0a1e532448782a70092118cadc81a105ca1d7486b8a4f06a633041bd858c8203119c04680fb07ea0f9c153819702360b7c304955504d256e408042df800e0034bd0809300160af42eb85df0bca198434d874284d3063c09c858a8203001c00680fb08ce0a9c024808d07ea0464287875d02365e8420e811f07ce46eca64819708c6040413497692a6e2e8407c8cc10a4a0b7c172d3470d36120c6ad8a4c85bf3e941a78a6f0a6909a6b5b809302722aa2080c269010a182207dc19702ce001c046800d121e0a9c0cb804901f61004080810f074207f421682df05ca04e40c794f7013203cc026930900225d949bd82bc85cb065c04296b320ae24aa16fc00d04d713a42814101854e1004024863302020c2ca3941a18b1e1892080c0490c6607ec7ba820104be0b7a07dc007011a0bd4006890f054e065c02487e710260fbc07d827f04d6062cac68101040219f472882912ece1cf425f809303420d6433b8dcb115616f4490890d2faa56546e6426ba67a1c4c04683ef01f60a9c0cb826b04db09bc09c942c81f70a9c0cb8049019a03ec0fe87250e5610b4389851d0df612cc0d280852ae2067cafe90c5205a43ac1938a8683fb1bd402440fb854e24ac0fd872503150336b5996ab0cd20264395818a811b0a9c0cb8167011a0276a22809d07f502360cb8167054e03340cb81fd04da0a9c0b391d3054e03ec08d80f72ec2013404283b7011909b60cb81671e265abc07b811b05c907f60cb8167054e3c24215826d0a4615840fe82e501f60edc201871904d50b9615381971d720274a22426d832e059c19582a70856003417281fd2ece0f5c0428201054e09b4134871101f6062a1ebc00710b10b96274805b17f611ba0fec19702ce5d9c0fe9057054e0b92195c2a708563c240cb85270a7614e4296862b01fe1f3c5329767086e181423181fd05cb03340c540fb800e00341c98463023e046c07b94470016031c15e80fb0bca1d3c29295c6819b001c006819702360a4407b96ab00162d5c21540b7813a243c06680b715b503361ce810e816f001c04e8405001a01341c884f707325aa4066839d121e01240fd8011023e046c20b8085056e03ec8dc852708565d9c3d495c7127650043b9810f016e29b204ec04907d602741c884f72f3607ec0c58aab0e4a1cacabe9479085624a40da81bb05ca438c86290df21b611141958dbe813b1f9c1eb83eb0fce02741ba98030bba0f74398842b04ae063a1eed8030d0219f404c873d06160974bb3970d23f60154041409d8e4a1cac215809d01310f5e02d83eb01260f5c1ba98030cfa55da1ebc08507d60124abe87130e4a3dd4a3c842b155624a40da81bb26d2438c875902d0976111424f8de086fb0d041fd42f78fce0bdc4f5814486eb062c1ee804886a7007434b42bfac520e9c15f8352869f475484884fd23850cde0039632855b58a419b946a821f043c31440a582ce0292102c6d1103102c65f3813d1689017e052816705420124058859b014a059c9a083710c160b3c3aa930d00be37d42a68205123e4f64afb835f1b810816a0c85bd1bbe12fc483405f859e0d542688205123e5064a7786bb28da15345a78e0700be37a2102c8dd27b255b43dc40b1803a1a6402482cf0eaa02940b393432682182c1b880b11be200c4986835510323834156863d040a379492e832d2c590ab60038049242a09ec6a4857b065108162d087830c7a) (q (ReplayFast.packedGroup 6 0xbc05680591bde012434481ad0fd637d43cb87690eae5e142b840ad814a016405685c900b20294024868b015a02ec4688413099e00bca7a841d1d52006405a8b9b018e3b5c27086992551031e2098545099e012434582e3142502d6024868b0176239c9058413099e012434580b4817723741ae40b5805e53d420e8ea90d325ebc95440ad805e381c02c80a5011a00bc2dc80ad067e30ea056c63d099e0124345808d005e16e43b487f101b21e5c26a82630d3e1a9c616827d17ad0296a7a8ddf011a53d45f280590b720cfca7a8de8811b0f641ca82c7263655d4a0d94f51d5200bc00e80190d320f7c0fe853302ce4d04a7585d31a55016675482ce80ab0c242e3404d8b3e121a019d1e50db6462200cc00b062a0062005c033001631ba019c0070066002c06d804900320bd4006864118da0234728868918d21d743ab95d301565e8433184650d324b22019c007121e002c7188019001a0a440198b5b06220bd4024804d2e1a17f4637980d18d21d5c5638c98809b159c0568328806738c40058c692fd2006400682a71c621d74188890f0016036c02480c7009a00cc637404d86b2317a019c8130eae488c17a804925220f9c2e88101214a4754918833104121e0431d4019800e00cc05a800d002203cc00c800b0092015407f804d0abe02ec20280a500b24d8c99e895f01ad016607980bb080a1f9c1fd80ff0a4e01340658033001a02d400c805903fa0dd435c82570075016600680a500324d0402c8166814b03cc05d83fb080a03fc2af8019009220641d081fb0d32029456240bb806602ec07f85290a4a148c0268055019603cc00c80db00920a6c15082a703f6059c33d8699010e025420e85b300b60394940906924f21b3c80440f3823600ca056cc5f18c62d6cc0c8c64806703dc0488033003a0f7c07d403380662cac00580ad018f31ac3ff8c6e8067003407b85331656556400c800b009210143f3832918be3194c0c8c628033001c005804906be1e640868019165603dc5fc85372ab2013404980910b020feca408011018e02a40b394cb00650066003800d01f6006415386990542059c05a835f0f32012408e80110122296407f94870a4a0bdc47986e506ea1ca200cc00706be101400680b50f32002c024829705220474008944701fe0b0c29288f30032059c0c580d78e5600ce56389288033001c00680b506be0a5ca2380112f620a4407988ab07f60e5c1b184050fce5074b8680190066026425f84e301ad03ce003835f080a1f9c00680ab2f625c3414b829106521adc6fa40d78652573c393832a80b3001c2eb8059290e553405a8cb501e6035c00840f3800e5534aa5811b025e5114a7e88130781029600393410c2a182c30881531ca203ec024805f014a03cc08980f701564f740b382a103da060c0198099097e04640a58e4b2a65046602f8297009204641ac8dca8233012408c813302b7081ca2b4133a42a10948f1411984463cd4697411380b2059a07dc0070abe524c07f8093298d03ce9a085d530063ae40ff40a5814a029e1508166814b017c1fd84050fae2064a7a86c9014a1b6413280a70ba605a402c81ec814f1b4c2ea816900b22ec2052c05f080a12b440c404b842e012c7fd819b1fa5012e0d9819d22c1002e025800b011b129432b405b80b644ac10591c880b7085c10790d08097001c079800d00b60234025829b04ea002c0cb8087012a059c07d83f907e2521c07b9633302639442818115016a0474a9b93dd10b2198c2938541014a00ec08982ed196a029c999874f149a120c25d869f0b660b3c194928503ca04ca089c18f2d6a4bbc97382ce81f75e3400f40f380960254006850301f603cc00581970b65029602580953026016c046829b001603dc052811d07e2554440c40fb8016065c331804b001a025428140f380960a6c0cb804901e603ec0b3913081f7056c10b91cd272e4b2a079c05b00960a6c0cb804907f2059c079820b042e03ec0d99807272e468207dd01b272e3f7a079c007001a012c1f8805b07f203dcb19819702ce3bc404a8a1114b2021c14d8fc321f2445481b912502520bfcaaf855b083a0474479912121a2111c11a86c2816f02dc0da850a816f42e40d490f2814b1a1405281b5036e4002052d4712201016e048804b811a001c0cb800b016e02946dd866300b653d4025933b0226003418882012f424b6c9248145103210042198608814b065c0b38007022602dc00683110016012405288950232013402d80f301260214a2384f90aee1474c099309057603ec090936f0afe0d0425c8401040a24b209cc1392212131c8f84119814a01242278119027304e41088217242904e6895821521cd04660cb800b0b66001c05b800d1ca2044c4958311032e19a412b840126d20124052889500161584a7a94b92f4211cc59b811d022a108c1b48a5124922062089c00b032e059c34c818a81f3081c7dc40b7832e059c05b40cda3c648540d49150816f02341fd800b032e02940c598030baa177432e842b04ae063c1c881fc814b002c34c409d87422062046c00b032e0292005c197054e023427b8311283a059c04e80b705d2100c005862d2ece1c6408d820101ee021413796ac8017023418882a7032e059c05b809d23a6001c18882a708065074174945509ee003420e81670eba046c07b9761009a) (ReplayFast.packedGroup 6 0x175c64442058236003400382ad06c107c600e8eec82f700740bd8dd68193234c15f40ad83e202b44768820815b0324a05800d015a20620f8c1f1003230520f8c1f10786004c41041f1878623b440f41ed86b22d9a0f2cdb906222d3a0dad601065106b657f863f169d068691b87832501060e0d08183242906861038215239104ce09981a1041e54cc67791da8343465c8c487832325066e1078fd88323173c0c882ab2c323b820c8cc27027a3afa0c7cba7027a2c220c1c20f232505fe9a085d53005002e024803102ce2b140ff85e50f4a05fc9f180490062059cac68ac5125a002c188917b0c1a09dc5948d49027a2f2a005c031001505fe018816702fe002e005969682ff012456291fd1ec63d940fe892d11e607fc90d85a728a64e7416b921d22a208f47254111891a4a3206fcefd097e022401f409b84fe059c0fe95db022100fe00680ff1d52006404d8093007e007c39889b3089e29f201fc049158a3aa404d84e3166e024c00c857d112a037c10b8f5d042a00fc7dd973d01c2054484140df80922b14754809b09c62cdc049800d01fe00642be889501be084482c8f611fd605fcbf4818316962d145748b51168e166c09287970ec9060e07080e7212e478c08e803111e629dc8ff81b72be505feb9e812f01c2425c0a8c11d12c104be1ac8b3e81bf012456284e3166e13a404980190afa2254754803f1f8a05fcb9e82010b2617542f28115083e1d6c8449123064e144407084fd1691026e024809901d2026c06f912681370034024821701364392074d27b220e084c8f740b180922b140f88ea9003212fc058973d0402566c360873f0fce0ca4a71813d167e2d445a78359020a0cd2058c099009200642be8895001a3aa41c980b1025e09c2058c03f00920d7c562815700323c5c496825f01fe086c4c1958d080200c40588217042647bc82980e90252011ca7182cf0297539c22840b1809202c493d80df84224842058c7e700922b14496821b1e2e02c416786cb0652538c09e94be816301240238c6b01d20a1482c404789a202c201fc04906be2b140ab803f21d2052c893804704f60a1437991331e2e24b407f9039130603a401884d118c9011e01f814b224e01241af80190afa2b140ab8895059e011c042853301be4eec097c73d03a600b4042801905be0184a0e80d708d61174be6853e81bf40e416790e9078642fc1128b11225603a42dd913701be1c643d78b2881bf04f406f84cd17cd03a60248bed1a9204a41c9958c81bf16ec09e913717ca538c38c9460808f0d7c0248ac5025e00fc0a591271e4643a478f80191f8a026478b91330e7e1cf43f3863702a2262c85f81a30046188c0238c6515fe31ac6388c6f10f6130c26680e701be03a43b4840908a90546bc98031125e079a0a5c03f21d201241af80190afa2b140ab8895016a022404990391f8a052c16784e909c62cdc0bf88f302a200c44c1417f9f8a04742d390892c7a03848918b4526522d0a0a8c049158a2254479834323fe56343988129027206f45cf414b8032012413d8285029600c453e414b803243ec4c180e7165100fe024835f158a055c44a803f042a1234888809b029602d40a881738eaa0b3a0a8c48d003201243988f5d0652113c4d98a748297012410a815701363efc246810d003215f48838f5d01c2421408e87150dd20ca428a813d29c5026e0248215091a00642998f5d065204f40a8403f80920d7c5628157007e3eec04980850a6640b404d814b0726563409481518d222f9a0a5d02d21ca24b4ab181ff21d612e49d6849f04c2351204dc35f00920214816809321ca2b140ab8031009e01744c180cb083a24b4ab1976321d612e4989849f1bd900fe024835f003215f45628157112a0c8c0a5811d11e60e4cac6809b130600c401f409b8436055c12c8f170d7242d4875809b0146008c31190db059a05fc157403f807a006402480ff013240b40948ae9173e2f9c01f868b17ca13a4167414ba10603847ae4111a96a0e9c0888302825f204c60485010d7a07fa003c0072c5d04660038f908227001c92b4101800e11a207fc007056503ee003927481e7001c20a40e5800e5902071c0070901027e003809e81bb001ca5240d7800e2592065c0071fcd031e0038fc0816b001ca6e40af800e4f72056c00727e5029600393088023001c008408da9b622741dd40699bee01646f880070ed202943cb859b0fd2155404680ad17ce0424b3a941b001a0a546d780cf1a860a9c03483011bda17141c386bf2876128c63287271f2258cc31b8ddf128612fc1f587410c620e12034c75709de166c3f4855500920a9c18c80690d7657c4a8d833d097e02bc07180dd0f9a0ccc2e3849b0d1e0d2a056c13d014b00645a2408d80322d146fb86df00b220640a280490d121b7c34c805f251a01241ac808d1b8237c4244813d17cd02366f781ad2e1e038c2e340598032012400e802f1d5253d420e8059014a02b46f780b5170e3b2431e86990d121d5c0468ebb09c25c4406382a10196540495f928b25664874223821120423db489a40cb80924b249a18138818f3b24024866319520c24142925307f24852046c0ad016a3b240178def0eae01643fe80490d123aa434c808d185616bc052863d00322e1c27794f5003a109c855899d1b1638bc1cc81510cc61d7496440b5814a))) (q (ReplayFast.packedGroup 6 0x64c72a83a71c55064ea3a8193078a18820f0cb011f75075e0f881d71f56414482281db041640b20ebc1e1208e3eb410581d7205d07860ea81e11f4e082c7d441f1a0a63ebc0f0905e8357007418f8305155503b607681ab2192085c8d141ab8416083c87d417b868e29a2098c1311e1e3c8410a8f14826304c410882171ec504c67bd82131ead01f62d884df00521694ab188f30a5a2ad2014c4df0d9601f401440b782624842025d655016e05ec02581ab037e42da0bdc04b2caa3ef40d48fb6825705ec0f8812b1f7507c610982151f7d05ee7f58fc50422402a098c21721c904ae10b8fe482374d04082d363044503ce3368063270903ae294955a81ab1cc422c40d1875e28f491940c9895e252a060c0c10de61bfc96940c1a5821b9c96140af899a130c5ba4081899e39c203ac0af0ade0f5a033c07907f9017e19085290a560bca019c10d00ea1ae406e80d72965003e040801d1c1a020400e800f17da00ccbe88dd6801f0204019800f03e200cc00787e713ae0d82007c00d01fe0124040801d0066375c1028df10ace0d5403c8d4904f2003c6da817b06da0f9445d93d906a63922007c081003a00cc6eb80791a9209e4033800f019e37ec1d394ab1b8e461c1b38e0f0f3a090a007c2cf003a02040198dd70ace0d541b083a7296a05ec6a4800f0192383a019c05f0066020400e811b065100ce040801d00660344523837101b600cc06887e70092020400e810f07460d7c084941b1b8e0b846da96971a92461c2bc8379087900ce3f3801d021e0dc4040801d06be371c02482a700660e741d689ed080635248c3803106fe463413b8c6a8067020400e8019169603041538dc7020a38340248db52d2e0dec2bc87631a92461c09888a5114e226442d83bb0256089411f8032819303244df408181020d7c04080d501d6034410683af01e609fa106c0eb01a2003419b40f38102035407580d100920e9c6ee8dad04b103ae04080d506be030e6ed87ff03110206061820d01d603cc080808081e7003407940eb81860124075820d00322d3c2a7813d01a2042408d979f059e0cec6ff40eb8186006410680eb04d25a5c131876303f509a607580c3041a0e7413483f5274653b2075c7ff018600642a6820d009209f4a0d839d010204f413483f507e646ec1bf8b2901d64a841378b4684d3030c134820c84fb1ffc0618019041a0124b4b826302361d8c0408601020a04f45948e5b1689098e02f80c2841b030c00c80c3041a0204b01826305e10836061811b00bd030e06a8dbd04fa034406a85671682376c1aa820d1bba030c13f420d81aa376c3ff856706aa52ac6d5856d0eda083413fc2051ba909f606a8ddb0ffe03541204101827a006459f40a98152004206ac27d0ace03540a08b4e81df5d5c27640d584fa0404077856702822d4406a8205169103562b394ab167a1db459f80d5101a0d54106410181de09fc0688567009203541d39697028252d41d38567167a2ca45a8836d04f20ebc4df89d723ba1c8406440ef901a0404024827f01a20e9c2cd80ee84ff20341444101828204042b3827c82031da440683c30312034408087bf07860ce4594807b04fe2d1a06ac3c3060e09f4084856708ee0354a5597c907622d445a38b290ed209fe4e68b4484fb04fc0684101801a040213ad3e70f3a4e2ca3f8d3f2e3636aa137c33b059d09b62a1854f169103261d780c884b30d7c6d5859706aa52d469f8d3b12f24f64add86911ba103be0a0856706aa2cf479e897927b23d74add40e38ace05045a840c99d9e58ec78b80c881a302041b080d104da2f8c00e8bed001a0d545f880e304de2fcc9d9917b0752279c410872104b203bc13a92011ca21d72077c081003a03441b0835517da03bc5f18bf104da038c1378bf3276645ec38e8be90d3e14645f3427581020074068836106aa2fb45f18bf104da038c1378bf3276645ec38e83cb29c63262137c59b0ed24f0c1e594ac84db02045f1801d043e2fb2077c01d202a2fb2068c01d17da0344574808102822f8a068c01d17da405400c8be301de03445f940ef80922f7c79e879712f24f64a0a8be681a3034402440e38ea25e7466040d181c60d7c06840e397ce1a445f18bdf003a2fb4006835517e2203463c80ef0f0239445f540d197c200745f68be70b32003402f8bf10a9a1ffcc0c907d17ca25c449285bd29c60a9c071408181a2006400e8bed01022fc2068c01d17da00640688bf304c62fc2068c0d1075a017a068c0192d2e1d8c02f408186be2f843cd826317e616d457483550ffe01245e581f301a25a5c4c78bdf0c020c04901895304f6330416784f3102602048d240d186be2f840248bcb03e616e41ce80d105ea09a2068c39d009209b453b827701a20fd41f9828f2331034606881fb07ee4622136c03104d35fcc02f40ef8ffe09a4077426384c60984134c14106dd098e3f987bf00920d7c034805f017e04f41778b3e817f1fcc3b48ae917c241f44b3897127ce2494ad580bf0d762f2c1b183e329c509865a0813d17c509661af801d04b2376c6eb87ff074e03ba12cc04904f235341d39830819301ec064423d8062101211ac5130d661be438042238c161cf208fc5f90896141208dc0cf28360d7c00685b70236047c0038f7f28d5081600685a70236001ca3582ad040a506cba982bd0a22) (q (ReplayFast.packedGroup 6 0x204c3f38ea90652043400c857d00d21a44005872b26f65cb49bb869b0c1e02340248691001e059c09e8a7717e601545f5832d03fe025c5f2408d8092003c0b382f5002600645a88ae90c8202f41c5827716923c64ae085a711e5017e409800f0fce3aa4194801901860a9c024800d2d2e580cae794fd00d20d8c348805f16a221340268179168e2d2426680cb13ca2d0a02fd5cf027a2f7c5f982d3011a05e45cf8171099a250c5f24035966e3f740c5402f805e034470a805f17e200d470680bb286d034605d80e301a2075c12440d180be00bc06840e38176017c1e1880d0312087a05dc05f005e0f0c006896f1ca2038c0e5832903122fac05d8be681c725bc02f802f0786072c194813f17e103465f9803517d9025e266892880bf00bc007800d0ace042408c80cf00be0344136867701c61fec3cb80971b82370c2618517104a1ac40828da8812f00bc06780d101c61e5c3fd800f001a046433b856704da04241b5809702822d1c26188ad104a004c1d88b3c820b0ec400940d1819e003c0068119005e03440828e0f1c0238246fb85a5263e385456e8192820b017c007800d023200d46e38e031be25ccc70640d1805e1f9ca12856880bf00bc1e181050396159c1d39697078611dc007802f103a017c91d402f801e08ac1118205005e0e9cb4b80d0805f43fc017822b02e9081601790ff1c1a08ac1118b4b060e003c6e3820506ae08ec2d3875d2c5a083491c423b805e43fc706822b04462d2c1838205001e0034a5581192ad636d41898e02845700bc87f8572844743fc017856702eb05d45f64205969604ec5f640c38a9e0952017c00f005e0f4c0a085b9005e159c007800d0232030c102826d019e2d2459f8b471476247c9ec8cbf169d0836a559696818700bc04bc56702822d12017c097005e04fc5f340978f0e04fc5f3800f0b721e1c04b813f001a05045748e5101862faa017c5b9001a04fc0a08ae91ca200bc5f54205801e025a0f8c02f001e01cc3f38205054e07c2102c07304071ffc6ed407380e6003c153881303e310140d5d3352d2d01ce27d8ddb0eba11840c489e317c6373ca5580cf09d211dcb4b8dd30986493a017c02f0032159c039402f805e003c09f80970187159c27d800d017733044f1826b17c900be2b38019005e01ce0618be2805f150c167880329de248c4a68687123e02ec268856700260a04385870f0d5218dc09f8be500e62fa2009c02f1652006469f85671796004c09f8d48802700bc594800d1ca2351c4b79813002653d41678d4309c2353c6a08d451a3a258a017c1ab1a9207c469f802f1a8e016440a8d430b3a53146a084130a9201247549711059e12146a682eb1a8907c60d58d49001e0034a7a8d411a8607c408c82c70b0602d46a3841d1a8a104cacb84c107b648120f8c13b1795075e1e18189142e1f9ca1282ce835706ac0a08d3e8357003c02481ab17960194a0d8567021258a45948d430a9e075c167880329de247c9ec95f705fa34f20ebc1ab17960194007856728365a5ca7e41ab827a0064594417d861e5f9a0bdc7e90705045e3f9811680ab167c02a41798fda1c9a0aec1a502b90306bed80c0823f005c08f411b8982284a05ec59f0b8d023e3a7817a8107186c02c407d85b6579a030c05927f9017e1ad8048806b50941e187bf006a041408d87e7003a25bc024805f053a52043ca806113a204ec4d3406180c25c1a02fc01d0b4a00d4275810d02421a74024896f02361f9c05e80a300be01f41a4835106c61e54357869f0f8e01864bc93d92829017e2d28035021a007409084eb0d3a25bc05e80a32926150429183c30f7e041408d87e70b62018414f805f074a11b41a8879508ee020a02fc3c32466017c18d40838eba00742dc834906c65c740f8808f198204ec5a740618b4a00d4086801d024213ac34e896f017a028ca5b94930a4601241e187bf020a16c404188f315061e5403082a50e5a28c4190816701d9018600e83c30f7e00d408285a5021a048402485b109d6524c29188f303560b1434e896f017a028caf294b701061504295852929ea046c3f386df0132083401e80610be6195411d9479125205e41c08203031213046ff4179832e0d8c3df83c3003a16e455596bf0966187c0f8864712664d240be8179004a09e40eb41f181b21da4c1995f8820b04342d2801d0b62160ca5a83a7009213ac4b782c72926148c37484770636083455585d30baa1b7408240358b4a1efc00e85b103e204242c1804909d60b1c01a9493068a148c1028007084208320f8c96f0fce13aca7a869d03e20ddc1b58c2f15d62f3c6008769060e24220f8c11b0fce088c0f885b90fce046c06c84eb0d3a5ccc5f5422389d6524c293869d003a53d420e811b0f7e0f0c1118c07184230e4533835724c6565c1de84531865088e00e87bf023625bc27594f50d3a107411185a507860d5c09d8b9116f6565c2098b8b0456498a111c13b16cd07c62dc80d917c1023e0479238823725bc08d41ab877e421a08dc5a50f7e0f0c00e85b103e2042427582c70b06012401a94930a461ba41028007041a174c2ea85d70dba571c08d87a9158a0e9c302831b199a06aa106c01d0b624d044498ac4840b176c0a985e9077107c65f38abf1bde0ddc133958b13dd064e15880ab0eae2d942a3864f27a6255c4b6909d1d56) (ReplayFast.packedGroup 6 0x62c7b6805d02d2055c63785d30c2a028a05fc049012605c4042818b1eda006499f972902ea02fc107918f091601a475140bfa31645248f6905323e206a405f417582ea47b422291f082eb083c0c18445231d05c68c8820f23dd0586024807300321b7c0f4415b82b62e120afc04b0092003c0ae80e703363f920aec04b00920564107918882b7062c9a1936101ad0566024800f246e096c2b54157831605a499d861501ad054e007804b0162062c0188166827b3fac07391e2826747cc940906b02ba45aa077d1f325021bb494440d78266035c383815b0341035ea998215040e473a051c04b0092003c05180d7041e15ac8f8824d03524524b5b83990035035e8c587b1232d028e10a8209235a06ec8ce408f902601a203ec6f70e0a47ca004c0b10011004600888d680571e8cb9e400980160022008c327042e084c8fb4009827a012c007818b0032002403e82d705b601cc0248131112a004436688188023056406b801900e6012ca1982b510320044015917b0e1a3c5c077809880fb147c9b74009801e012c039813d07de062c0248131112a0564051807d022a047400888f300120d1c04788a9086a114c40c413d8096003c0c5837d0279052e2d581b911c104f6025800f031600bc10085e51ebe0af2069c3af001a508cb1480d3002102062688080826f008c2258017023e011413d87cb106500fe40a803e80130024b0d8200825f487c8fc90ef042e012208cc00b059d03e607c8213042a4432082c25f125903e69448211226503b636f87f70ffa1f9c076957f049d03b636f87f70ffa0a343fc87e707660582074c15302ae062a047cb630b2500762d2801d0b62062c08a8b37011e164a071cbe30432374206fc1c52d6d02de07480b7042a084489340d18f5a1f2204dc00f0231025e16a82d704e502362fc85f70bea4aca041c1d503c6186202acd1f1a6604ec11b403f811a0344041808d08fa02cc1f6809701621394024801d026e00fc04d94c5010e198c02a409b8e46416a041d0ff0105015604d964900a903464ef80b302cd02366b6808c819f19f4338818a81870ffc02583fa817f17e441140bd9bf613146f840b180161a62015c02b0021029e0f0821101f23eea04fc1bf0f8501462f185cd09a2063a015c0510ac600aa030c00f0315012e02583f107f20fdc030404b80e60a8415380a705360fc41fc83f7013e012c6dd81fe80970124058956305420a9c05f8091012a021c12581fb272e02f48bd84b90a5214e433484750096006402485cd0d120aec95c40bf83f61e8cab185b505420a9c0868a2b0122025412580bd0a5214e4baa85b281630f4c0fd409f812a0fc403982a1054e029c1fc83f70fce0244043801900920f0c34c89512e4203b401f80b1013604a411b815f017e13445d6866b06b2027a05fcba715e20c2461440bd8fca5594b84403b8a4e14ac01d40bb821a5e1c2c9403f807e191204dd22b0be2085c04d40b187a202c41078217219d02c68e3820b224d027e35181b32215026e37e922a812f1f8c43587e08107007402c808308020e8434c81fc811b007402c8815080901ce40a805880cf039c8054065813e0ac202dd563068607ea02ac05b0c2500ce0198632807f00fc107820b222d00fe8668217236d00be21681fc80270d646e3400b8026002c017803f0406375a01fd0b1002700fc005802f0026377487f8dd700aa37540f88dd080ab00bc00580131bba43fc6eb800f001a04640324013807e004c005802f0f2e015427584e31bae374c2c48dd080ab002c017879700e6375c0338055007e004c005802f074e033c6d58dd30ea63742039c055021a002c017800f009216946e886910d3a04846ed92271ba9015601f8013001600bc6de80551bae13ac6e894f521fe1a746e78ddd1bb63754bd288ea80ab00bc0058dbd00aa019e1208be280cb39441304055801600bc007800d0232159c0678dd504da37446e980731476377413a891c807f002c017800f001a0a7c01f8dd71bb615340c48be302325c6ca5a80670f0e3b3c33b97791b7a12fc6ee83632c8500fe14f800b005e00342758ddb0312019c5f14033a6c6049a005c2a70092003c0059627080a00c40198055007e4a4c0b386331eea037a01fc00f2c4e0a9c02481670c663dd4996830b03f61e3c058803e80ab003c153800b080a00640d58ea9021d00ce00782a70016101401896271d520124006957509564c6cb23941b00ca026c0b3818d085a12cc3198c5316b614cc5d78ef480173aa400c8049001e00343f38813001600ccaba8119019e506c009875d2d2e53f41b186b500aa373470a891b0b7e0d6491c40558092006402a86bf011a36e46fa87531bfd02360348769109a36c40bd8dc280ab2d445a78f5d009a2d22019c00b10261f9c754801900920ca42cd805500662d445a78b3f025e3d741f0900280ab00640248bf117e602fc5f340338fce3aa409e83288017006400589832d2e0b14018814b05ea0e4c10d8813001e1f9c75487150652166c0618323054e0124017800d00aa01a4348808d027a2d445a38797017a145c5a4869f019600ccbfa408d937226d45f994e317d21da448191d702f220bc35686ab0bee12f202fc8dd05a1002e00987150fce3aa4153805f058a50740058055836a0792005c049054e003c38a801300be05f41c8941d058a)))) (q (q (ReplayFast.packedGroup 6 0x2e9c04782850321010e00780490096563400c807307861f9c02182130dfe085488281912062122c04781291851010e0078049009656340988895001201ccbb1848b0086437c86d902d064a04a45fe8c2928a6023c05d4043842e414c0948be68077003c024804b016e006403983c30fce04e4005805103220a1437b823521d24eec0cf9150806f00bc007804b016203a401b80b3009e032a01bc0270086003c02583fb005e009c0588049112a04c4c0180cf0d0200ec02d8085001600da01dc04b004e003c1fd825d0162600c340867f019e00bc0248131112a03a4005803701ca164a01bc5a50126017405b84b9057500be013804b001e00ec026802f00ce00c4026402f809a009c007804b0076002401787a5006e07bc1f79344806f009c007804b00761e940178009268a0124013800f0162012c01d81ff0bca17742ea802f009a04c444a83ef072e0e440f381f9032a29ec01b80d50131019e5ed83fa809b009c00780b1009600ec00480e9009a044c01787a52c7d0136013804d005601cc02fc00b1031015e303932c809b006401d804d00e6015c0058049004e003c058804b00120fbc9a282010b9a36ec09c8a770359015e058803b0096003c024812b00e60f0c3f3805f0016015c0c8405f804e00ec007804d07de00249a2820080af0a140678dbb027206dc87486e121d50136007804b016200ec01383fb300619fc340805f009204ac026800f0092012c02b849701ce2bfa02bc04b0092003c02b80e70b56085410b90dc80af01243488b08809b003c058804b0076009c1fd98030bba1754024812b0296013410b821521ba027c0d38139216a197402b8ef280bf0124098889501d203dca43811d022a293403a404d809a06bc530404da3c606cc874403b82ce0134013800f009602c407480b303864c349a093430baa07fc050868301ba02e435c803a80af0c2c1c8892e809b009c021c00f009605fc1fd40278086003c025815307f6009c1cd839f0162062c0b7818b01d20e142e993408087009c058804b001e03a4299402782a601cc025800f0162062c02483c30032015c013808501262774021805d02cd010e0c58f6d267e5ca40998183009a465482c9151241203342fc844500863a7c411404d840e1c148268b112285010e8ca905922a2018c11880250c3e01b47e59324804f015c025800f016200640a983fb031601241e18043087202fc013815923e63de48d7900b01ce06e4167800104f620cc41c883f10c205240a1804d026a2774044906b00c60084092806d00320b3c025800f02a60fec03987e7052e20641d08b3302162cb2013c00f0092012c058818b02a6010c05f843900ae00641fd80730786009c10391a31fc201a40dc82cf000209ec41c88610292050c0268135013a01243f38b33166a166423d849311b62374ad8891f167628ec1cb854d03d901366b284dd166613444ee4027801e012402580b10316054c02180bf0872015c00c83fb078604f48f18feb059e017c000883910c2052401384d102b5009e21c80490096003c0c5805f000220cc99c8019059e46544ee808909ba4164031804d004e0d64079405f832e06fc99d9214804f00841b187e724361c2c3eb89472d1e23941329151034e00044199349107e05dc0a6802700da0b2c0689317170d013610d823924361f5c36c404380ae012c00780b10032054c1fd836300e6062c02487e7267e013403b805f027a46547f59209059e005c0338b7316f213444ee808909da416424c80630042010c419883f00da08e40f9921b0e162d7c3eb941d16fa2d4c3b787c480cf062c99f9209002e46542258447242a277499d81c7011213b40cb915120b2126401180630462019a02fc04b001e062c99f80490fce017c1038f4b23463d1c7f080690372005c167827b0146112c223843f089247244ee933b038e02242769143209a1264011804110664d2441f8177058201c406282cb0e12253429040a380320d8c1e180a280ef012c007801906c601241e1815923e6402c07381b9059e09ec03b80a380022de459888390742260c44f8b7d16be0c345b9859909a2045a03bc18b267e49c400b91af0896111c94089dd2676071c04484ed22d641ac24c802300c6019e02084b700d9013602b800f0096054c1fd836300e602c402480a3009a01a4103806702b101a68d180e71fc1017e93882072381013640980570096003c058801902a60fec1b1807300921f9c2ff8069009a12fc39884e300ee2dec5c5966308f6017c48f40778b32003c3f3854d01ae16f43a8887c809b03a404c89dd099a02bc5be8b7b00ee01340658b768147204c36f804b001e062c99f801900921f9c09e91e3232a3fac90485ff00d2166405192152be64cec38c81c713ba065c90d9151098619b41e640a3837e112c5ff878311d22df202bc04b001e02c400c815307f601cc0248161045e204c051805702be1a44034c01900d22e1205fc4e909e2196499d40578096003c058801902a60fec0c580e90092085410481591fb6039c0dc80bf087213a400091ab106a23142c291a90c2e05ac06585590cb2015a05fc00f267e46a405f91ad0e6246ac223848b16e502fe3488a1a81470064025800f045e204c0c5804907863db404280a32e5202fc10a8209209246b4588913c817f012c00780bf02b9028e024804b001e) (q (ReplayFast.packedGroup 6 0x47cc0009289045a002c00e928101de315c0d881a5037a06ec885916b201648dc00d85d30085007600791f3004645ac00e900b005206640154029801e0074805801100ea41ac8f98001251208b40058c57004f1bcc033401d801e01d4835801123e60004944822d0016068c62b86f1251a002400e80488047003c008800b26aa15d42ea81ff031500460078001251247cc074807520d60044885818b02321bcc378927b251a024c004900b035e008c013916b04ae49941e78129018e2e8a013c00f004600448858001251247cc08c86f324f6024c8058015035e03bc00583650872198a011c00f0022442c000811901de4a248f986f324f60b6493886030126402c00a81af00ea41ac010818b0016009c8b5827103ce0d94011843901b610a4b8e8200804f003c885801503a248dc07384310081004600791f3002245ac01281a3034a402c7b69280804b003c03a906b004a47cc00092892d3221e441d80270de603bc99d800f24f607740ef923720160b6493880172d29009e007807520d6000494496992692221c8f9822d0526059c007805b004e0b240ec4027801e01648054011801e000494491f300ea41ac00584f5250203bc0088197037a06ec8059237012649ec039849f0012009cb9488ff1d0a0a0c0244027801e00b403a906b00163dec7be80ad01ea03c4094850705ba4992008c00f000213d4077928100ea41ac8f992890022009c8058165267e49c2013c00f0016024c0e2927b193e05ac22292708023003c00084f501de4a0494491f300ea41ac00588ff002205ac6559271093e059493d8093201500460078439000203bc940807520d647cc944822d001601740e18181201648dc6db801105f60c04b46829280232ffc32682f915ad0006007800b000245ac0088575001e4a040078011000245ac31891f300ea41ac00580290126037c00d927b00e65c6c1328705001249941e780268053003c008800122d64eec03a906b235e018c8f9822101d2402c01081bd0052099493280c7079e04a40358843107e218444382930e064a340048ba3038648dc07381428053003c8f98011001600048b593bb235e402c03a8099007a03a483586d9054601149388029022200243eb9265018e00ea022c00f001647cc008800122d64eec8d7900b00ea026401e86310dae199c25f81bd20d6008403182211ef2101c00b844b008a20cc41a9339107e053c46281f700da1ecc10e81070b3a1e6c3b2403d801e06f403a906b0042018c110849909ba01b499f884124e220dc00b834c8023003c000916b2776062a000c00f000247cc00881a30332402c015cf6d22150046007800123e601d4835800b0056402c7b6818b019e08044968093296a097c93d807324ca00241e78129182a2e8c02e8c0b09a60042015c00f0002189c03a906b004a002c7bd8f7d007a026416c9271002e015402080e701c248dc85182c90316033c49680c900561b4c1da804f022100ae015815080ab003c00080750c4e41ac8f98225004a002c419883f115e4d840c580cf040224b4191825f24ca0f3c094838f00e21efc24c86d28003003c03a906b23e60894012928101fa21e44228069235e018c0368499034a187c65d818b2692221c41d887310fe002c045926500fa024c80580590e064a343eb8057051607d409d866700021b4c2e9805480af003c049900b23e64a040d2813700ad01f600791f3001649ec38282ce80d3003c940800f23e601f41e7806880fb003c33e807520d603f443b88b310c208940058b110e0624b4100928d04be0c8c004926502520e3c3df81470b72207a03ac08900e9008e0d18023044e1d8203ac07500e601de005804e80eb003c93d8087023201f494091f30de64a2400594f50d923c5c0c54073801e416c088406f801e4a240cb927b25024b9c226861d0bf61414324916b1272072441d8457246d01a6082926480cf024c93d405b801e076c0ec4059801e4a0408f8057a61a49c202ac00f0872112c20f9270809b00240078404803b129c1ea8d7304ee3242008c00f00923db404880e90a66062c049804d0012015c46c94f500220154214801d03b1015e007809101263db40748533009a013e0048820809b003c02480b7031603a482d82cf1a5e0444026892d04be1004ac683c91cf6304c040833f0a061592026c00f0182486c377812e80230024410800f012201247b6804d00220024049869d08c10136004882129ea25ca023c00f0241010e0ed8168807708a409483cf17a100de01f80588053139c20f401d9962002418d800f012204c4100810d03fe024c00483a5003a00ac3a485a51f1d0076004800f103a206ca7a94930b4a00a4090801d01d6073c1b9402f846a1cf4167402782523052004c01900e600dc0178027001e012c05880e900920214049800930061754340867d02d212e405b853300160b3c02380bc8013012c0588027005e003c0748337006e0fec0b3800f0092012cac6800900ae024c05b8085003201cc3f3831d058a00ecb2f8043009a4164094811917ce1344194404d803201cc02483c3001e1f9c027821120d604a4114804d00b6000c262849f03221c6407c405b908621840a384d10231013e00483c3001e442c81c90f1025208a4192838d116a21144318147009a130c001c06f000601c2026c01900e601241e187e71852) (ReplayFast.packedGroup 6 0xa4019805f005a4064073805324a100ce01287bf007e00c400a803d0066016423e847b015622fc01c4029807e00c43df80150051009606d96050f7e16942708024802f00fc01c8041004500360068016807f004401f40598b4a007a00dc0770035014e029801180220122029c01b00ee01542dc801b0fce5a5c00a94ab009d00a60248093016200a4960401980320462016c02d0231001e0038118803b007408c405180a20462023c33f023100a60148118804b009408c40458b920462021cfd5023100de13d8118806b1a9c08c40338d0e0462018c4cf023100be3858118802b005408c401f803e011a00cc6df00a5000600c8000805b1b7c197400b80160002009c013000100a636f8044804b1b7c021401f821a000200ac6df00290066086802c802f169402b85c2801f1694007400589c2170a000c049000a0002009c059075600a2008c35b0001002e018800b07524b6a007d31f0031003626c80188017043400f400180160002003c687006d00060588173000100161ad80048007003c006833701fe01e4003808700f602d4058800326824d842e985d50dba00ba001c4f90b6e00d4030800303f60d04008400f801a003c3f383b30011003e00384f901fe021c03d8533016a03ec19b931b004a1e1c06981fb021254bc2db80330fa2003c9a093270baa005c009400f8092018434c87251eb6003a019c0ff010e01243c380d303f600ca02cc3ab00c9015e2ae8018800b00149224055800a2362028c00501d9013e00280e2809b00140c2404b800a05b2022c0051a3d010e002887080830014081403f800a374201ec0051d0d00ee0028c0e807300147464037800a2daa015c005165d009e0028c16804700146084021800a2bb200dc0230036008409f814117ce159c5a24021803600846f8401b80460464024868b0092002c00d4023800a002c01086a1023200346eb802317c6026c2b38dd10cee09b426894ef123e23740138dd308f656ba013c0fb2f91008e002802100161a841204021800a11f4a628019004237540028ddb023217246e84021800a531400c905b08fa16e40058119001a02d420e80210046104c0248d6d050e261c906402382322fac4ac8e06804304646fa8a1717cd007608d8a4b0dc22972007c00f08e2006600c811880370d6c00d401980921b7c00c835b0d12006e34c8000803300146e7400f8056009c226803d001d005e08e952480270294054400980161a82002c037000a002400b803f021d002600d82a1001200dc0098019003a4ecc18e401d801600dc0a280048037002c01b8005003600fc0a24005800a0a9c00e8005806e02c40048049000a006c0bf803a803b002401b80130162006402482a10536059c38a803903d2024404a81ff258236ec38f80508037002400e4005800a006c01180208037006c3294005800a006c90f403f807e0e5c009400f801e08ca01ec00f014d00d600780348067003c019403b801e049a01cc00f0dc9001600780048063003c4a8402d801e386a015c00f125100a60078944804f003ca3c4025801e032a010c00f2221007e0078350802f003c0614013801e01240108013091a007c00b8009222218cc002933d0047084c0004017801e007c00b8166803f003c02580210092004c00f40218012003c024802106b2007a010c10117c20084024941b02321a2440195752636314c058818d2301008601882a1009900760078400803708540c34017801208f200ac0091035004608e946a800704b41a1868c8003003c000807520d6024404a900b24f60084001800f2da64a042269343261a4d040b3928b011a49c404181970382068400b92372d2a45ac41e861f1d89000e00780110002000c91b80912016442c00a807520d600840d99695106a219c41993492f7e058c94085cb039a45acb4c93252512092c8d74011803a003c0008003246e0244805910b002a025493d807520d600840d99695106620fc10d8011235e018c036806b093e04a4944825324c900460078001000648dc048900b2216005403a906b004206ccb4a88332692092c12292892d3245aa001c00f0002442c04a927b00ea41ac008802304360094013916b003646bc12582472512499424f9699025221e442280028037003c000809120160044012802722d6086c00d807520d6008404a927b00c600a4932825314824a22014c063002a0084094806b108220a441b817700820b1406d8316804f003c000807520d60244805809524f6002c0aa824526fa09448d79265251204a424f80392336025c9b484bb00fe2ea2012c00f0002004400d809524f60244805807520d6002c7bd8f7d033a06dc8b59281048a4df4128862d235e4a2401c83232336025c17397f70b460c7a011c00f2216004400ec01b0002002c154401b801e00040258d6d0221004600780010122402c00a807520d6008404a927b032e0a640f1806f039224b4940916b235e187c22693b926490006007800b23e6000494480110036065c00e916b0046442c0c58025201607ac00a8365087210a40ff4025801e000494491f3004e0462011c00f0036065c00e802522d5007608c800f00ea41ac00e900b003600448f98001251208b47bd8f7d0de203bc94681c703a2062c91b800903b2039c59796072a990076007801b0002074c07781188037003c008807520d6))) (q (ReplayFast.packedGroup 3 0xe200bc03f0036015c2ab8003002e01140114017807e006c2dc8046802b00fc023803a8017002c00d85a509e6164400d85b9000601540258017002a003c01d4015807e006c2dc80d9007a003e01f8059001e02ac00e400b8036169400f801b0b4a16c42dc80070006004ca3d87d1022a0544a9285e5166e006c2dc80070006004c3e8800a802701440264007800e00543df8051003616e400980550095001e00d803f000600a401880150f7e0154024802b0032001c0108037006a00bca348042802b000c3df8051004a005400d803f0b4a010423e947b0046011402b4025804a00a6007801a804b00fc01287bf0062) (q (ReplayFast.packedGroup 2 0x5c4400440038b72000c091804e8007006c000800d007e000c00080270b4a011401185570009000600d8003001600642dc8015002e001c009800f004616940004017807e006400b801b0b7216942c880d88033002c00d85b9000e000c00985a5007a003c01c800189e60002005c01b0016155c00b803d001e) (ReplayFast.packedGroup 0 0x22006c00180010fce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40945 : (runProg 6 (evenMask 217) (s40945,get4 s40945 0) p40945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 33] [40] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6333 := (m.poolC false [17, 53] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6335 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 53] [40] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h70 h72 h78 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 Z3277 62),Z6847,(R u1 Z3 1)⟩,⟨(R (R Z1093 u69 69) u86 86),(R (R Z4338 u86 86) u102 102),Z7665,(R (R Z1093 u69 69) u86 86)⟩,⟨(R Z1675 u80 80),Z5262,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z5637 u26 26) u90 90),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z346,Z3524,Z7189,Z346⟩,⟨Z1210,Z4520,Z7787,Z1210⟩,⟨(R u109 Z1930 109),Z5364,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z5767 u102 102),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3710,Z7452,(R Z617 u80 80)⟩,⟨Z1423,Z4940,Z1423,Z1423⟩,⟨Z2177,(R Z5460 u86 86),Z2177,Z2177⟩,⟨Z2857,Z6182,Z2857,Z2857⟩⟩,⟨⟨Z967,Z3886,Z7563,Z967⟩,⟨Z1587,(R Z5031 u102 102),Z1587,Z1587⟩,⟨(R u109 Z2316 109),(R Z5556 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3065,Z6597,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3316 u124 124) u126 126),Z6879,(R u1 Z89 1)⟩,⟨Z1151,Z4383,Z7685,Z1151⟩,⟨(R Z1781 u66 66),(R Z5282 u124 124),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u49 Z2587 49),Z5667,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3589,Z7257,(R u65 Z437 65)⟩,⟨(R u72 Z1244 72),(R Z4592 u102 102),Z7813,(R u72 Z1244 72)⟩,⟨Z2009,(R Z5387 u124 124),Z2009,Z2009⟩,⟨Z2790,(R Z5792 u102 102),Z2790,Z2790⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3760,Z7469,(R (R u78 Z720 78) u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z4960 u86 86),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2225 43),(R Z5490 u86 86),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2875,Z6334,Z2875,Z2875⟩⟩,⟨⟨Z994,Z4100,Z7592,Z994⟩,⟨Z1607,Z5197,Z1607,Z1607⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5580,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u109 Z3145 109),Z6698,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3385,Z7086,(R Z162 u8 8)⟩,⟨Z1168,(R (R Z4428 u26 26) u90 90),Z7746,Z1168⟩,⟨Z1843,(R Z5307 u124 124),Z1843,Z1843⟩,⟨Z2647,(R Z5706 u124 124),Z2647,Z2647⟩⟩,⟨⟨(R u43 Z519 43),Z3620,Z7408,(R u43 Z519 43)⟩,⟨(R Z1305 u90 90),Z4658,Z7839,(R Z1305 u90 90)⟩,⟨Z2050,(R Z5416 u124 124),Z2050,Z2050⟩,⟨Z2817,(R (R Z5829 u102 102) u124 124),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z796 16),Z3821,Z7496,(R u16 Z796 16)⟩,⟨Z1503,(R (R Z4981 u26 26) u90 90),Z1503,Z1503⟩,⟨Z2242,(R (R Z5512 u26 26) u90 90),Z2242,Z2242⟩,⟨Z2891,Z6422,Z2891,Z2891⟩⟩,⟨⟨Z1016,Z4220,Z7614,Z1016⟩,⟨Z1624,(R Z5215 u86 86),Z1624,Z1624⟩,⟨Z2482,(R (R (R Z5600 u26 26) u90 90) u102 102),Z2482,Z2482⟩,⟨Z3220,Z6785,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3472,Z7133,(R Z191 u66 66)⟩,⟨Z1190,(R (R Z4456 u26 26) u90 90),Z7768,Z1190⟩,⟨Z1876,(R (R Z5342 u26 26) u90 90),Z1876,Z1876⟩,⟨(R Z2678 u124 124),Z5742,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),Z3675,Z7426,(R u16 Z576 16)⟩,⟨Z1394,Z4720,Z1394,Z1394⟩,⟨(R u72 Z2084 72),(R (R (R Z5438 u26 26) u86 86) u90 90),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2841,(R Z5863 u124 124),Z2841,Z2841⟩⟩,⟨⟨Z906,Z3864,Z7527,Z906⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R Z5004 u102 102),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u107 Z2277 107),Z5531,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6477,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1032,Z4276,Z7647,Z1032⟩,⟨Z1643,(R (R Z5236 u26 26) u90 90),Z1643,Z1643⟩,⟨(R u113 Z2513 113),(R (R Z5618 u26 26) u90 90),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3261,Z6814,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3281,Z6851,(R u65 Z25 65)⟩,⟨Z1099,(R Z4354 u86 86),Z7669,Z1099⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5267,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z5642 u26 26) u90 90),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3546,Z7198,(R u72 (R u70 Z383 70) 72)⟩,⟨Z1219,Z4540,Z7791,Z1219⟩,⟨Z1949,Z5372,Z1949,Z1949⟩,⟨(R u62 Z2749 62),Z5773,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3716,Z7456,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1433,(R Z4944 u102 102),Z1433,Z1433⟩,⟨Z2201,(R Z5474 u86 86),Z2201,Z2201⟩,⟨Z2861,Z6296,Z2861,Z2861⟩⟩,⟨⟨Z979,(R Z4062 u86 86),Z7568,Z979⟩,⟨Z1591,Z5038,Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R (R Z5563 u102 102) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3073,Z6613,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3322,Z7068,(R u65 Z115 65)⟩,⟨Z1156,Z4396,Z7704,Z1156⟩,⟨(R u43 Z1792 43),(R (R Z5289 u102 102) u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2603 113),Z5676,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3596,Z7278,Z455⟩,⟨(R Z1249 u86 86),Z4606,Z7819,(R Z1249 u86 86)⟩,⟨Z2021,(R Z5396 u102 102),Z2021,Z2021⟩,⟨Z2797,Z5802,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z732 16),Z3764,Z7476,(R u16 Z732 16)⟩,⟨Z1469,(R (R Z4966 u26 26) u90 90),Z1469,Z1469⟩,⟨(R u107 Z2229 107),(R Z5495 u86 86),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2879,Z6350,Z2879,Z2879⟩⟩,⟨⟨Z998,(R Z4112 u124 124),Z7598,Z998⟩,⟨Z1611,Z5201,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5587 u26 26) u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3153 u126 126),Z6735,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3417,Z7098,(R Z166 u8 8)⟩,⟨Z1177,(R (R Z4436 u26 26) u90 90),Z7752,Z1177⟩,⟨Z1852,(R (R Z5324 u86 86) u124 124),Z1852,Z1852⟩,⟨Z2651,Z5713,Z2651,Z2651⟩⟩,⟨⟨(R u107 Z545 107),Z3639,Z7413,(R u107 Z545 107)⟩,⟨Z1362,Z4676,Z7844,Z1362⟩,⟨Z2055,(R Z5422 u86 86),Z2055,Z2055⟩,⟨Z2822,(R (R Z5836 u102 102) u124 124),Z2822,Z2822⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z3827,Z7503,(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1513,(R (R Z4985 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u43 Z2246 43),(R (R Z5516 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2924 113),Z6434,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1020,Z4235,Z7623,Z1020⟩,⟨(R u16 Z1628 16),(R Z5221 u86 86),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2486 u80 80),(R (R Z5604 u26 26) u90 90),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3236,Z6792,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z320,Z3491,Z7140,Z320⟩,⟨Z1195,(R (R Z4468 u26 26) u90 90),Z7774,Z1195⟩,⟨Z1882,(R (R Z5346 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u49 Z2682 49),Z5749,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z583 16),Z3683,Z7430,(R u16 Z583 16)⟩,⟨Z1407,(R (R Z4924 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u72 Z2094 72),(R Z5443 u86 86),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2845,Z5972,Z2845,Z2845⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z3874,Z7534,(R (R Z931 u86 86) u90 90)⟩,⟨Z1575,Z5011,Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R Z5539 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3005 43),Z6518,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1037,Z4300,Z7651,Z1037⟩,⟨Z1653,(R (R Z5240 u26 26) u90 90),Z1653,Z1653⟩,⟨(R u113 Z2517 113),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u62 Z3265 62),Z6824,(R u62 Z3265 62),(R u62 Z3265 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3298,Z6855,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1106,(R Z4366 u86 86),Z7674,Z1106⟩,⟨Z1731,Z5271,Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3551,Z7226,(R u72 (R u70 Z391 70) 72)⟩,⟨(R Z1225 u8 8),Z4563,Z7796,(R Z1225 u8 8)⟩,⟨(R Z1966 u6 6),Z5378,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u62 Z2754 62),Z5779,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u109 Z660 109),Z3722,Z7460,(R u109 Z660 109)⟩,⟨Z1445,(R Z4949 u124 124),Z1445,Z1445⟩,⟨Z2206,(R (R Z5478 u86 86) u124 124),Z2206,Z2206⟩,⟨Z2867,Z6304,Z2867,Z2867⟩⟩,⟨⟨Z985,(R (R Z4070 u26 26) u90 90),Z7572,Z985⟩,⟨Z1599,(R Z5044 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2327 109),Z5568,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3077,Z6649,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3339,Z7073,(R u65 Z125 65)⟩,⟨Z1160,Z4408,Z7732,Z1160⟩,⟨(R u107 Z1818 107),Z5294,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z5689,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3608,Z7292,(R Z481 u14 14)⟩,⟨(R Z1278 u26 26),(R Z4624 u102 102),Z7827,(R Z1278 u26 26)⟩,⟨Z2032,Z5404,Z2032,Z2032⟩,⟨Z2807,Z5807,Z2807,Z2807⟩⟩,⟨⟨(R Z772 u80 80),Z3774,Z7482,(R Z772 u80 80)⟩,⟨Z1477,Z4970,Z1477,Z1477⟩,⟨(R u107 Z2234 107),(R (R Z5500 u86 86) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2883,Z6384,Z2883,Z2883⟩⟩,⟨⟨Z1002,(R Z4196 u86 86),Z7602,Z1002⟩,⟨Z1615,(R Z5205 u124 124),Z1615,Z1615⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5591 u26 26) u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u62 Z3176 62),Z6743,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3439,Z7108,(R u72 Z174 72)⟩,⟨Z1181,(R (R Z4444 u26 26) u90 90),Z7758,Z1181⟩,⟨Z1859,(R Z5332 u102 102),Z1859,Z1859⟩,⟨Z2664,Z5720,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z554 107),Z3653,Z7418,(R u107 Z554 107)⟩,⟨Z1384,Z4692,Z7849,Z1384⟩,⟨Z2063,(R (R Z5428 u86 86) u124 124),Z2063,Z2063⟩,⟨Z2833,Z5843,Z2833,Z2833⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3831,Z7508,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1517,(R (R Z4990 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u43 Z2250 43),Z5521,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2946,Z6446,Z2946,Z2946⟩⟩,⟨⟨Z1024,(R Z4242 u124 124),Z7629,Z1024⟩,⟨Z1634,Z5225,Z1634,Z1634⟩,⟨(R u49 Z2505 49),(R (R (R Z5609 u26 26) u90 90) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3241,Z6801,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z3498,Z7153,(R Z325 u8 8)⟩,⟨Z1199,Z4480,Z7778,Z1199⟩,⟨Z1886,(R (R Z5351 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z5756,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z599,Z3689,Z7440,Z599⟩,⟨Z1411,(R Z4929 u102 102),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5448 u86 86),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2849,Z5992,Z2849,Z2849⟩⟩,⟨⟨Z936,Z3878,Z7541,Z936⟩,⟨Z1579,Z5020,Z1579,Z1579⟩,⟨(R u45 Z2308 45),Z5546,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3037 107),Z6556,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1042,(R Z4316 u86 86),Z7655,Z1042⟩,⟨Z1660,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1660,Z1660⟩,⟨(R u113 Z2521 113),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3269,Z6839,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3311 u124 124) u126 126),Z6873,(R u1 Z43 1)⟩,⟨(R Z1116 u6 6),Z4374,Z7680,(R Z1116 u6 6)⟩,⟨Z1755,Z5276,Z1755,Z1755⟩,⟨Z2574,Z5658,Z2574,Z2574⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3575,Z7237,(R (R u72 Z404 72) u80 80)⟩,⟨(R u72 Z1233 72),Z4576,Z7804,(R u72 Z1233 72)⟩,⟨Z1996,Z5383,Z1996,Z1996⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z5785,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3739,Z7465,(R u78 (R u70 Z705 70) 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z4955 u86 86),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2213 43),(R (R (R Z5485 u86 86) u102 102) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2871,Z6320,Z2871,Z2871⟩⟩,⟨⟨Z990,Z4080,Z7577,Z990⟩,⟨Z1603,Z5053,Z1603,Z1603⟩,⟨(R u45 Z2331 45),(R Z5574 u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z6693,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3355,Z7078,(R u65 Z130 65)⟩,⟨Z1164,(R (R Z4422 u26 26) u90 90),Z7739,Z1164⟩,⟨Z1837,(R Z5300 u124 124),Z1837,Z1837⟩,⟨Z2636,Z5698,Z2636,Z2636⟩⟩,⟨⟨(R u78 Z492 78),Z3614,Z7402,(R u78 Z492 78)⟩,⟨Z1299,(R Z4636 u102 102),Z7833,Z1299⟩,⟨Z2046,(R Z5409 u124 124),Z2046,Z2046⟩,⟨Z2811,(R Z5819 u102 102),Z2811,Z2811⟩⟩,⟨⟨Z776,Z3799,Z7488,Z776⟩,⟨Z1494,(R Z4976 u124 124),Z1494,Z1494⟩,⟨(R u107 Z2238 107),(R (R Z5507 u86 86) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2887,Z6410,Z2887,Z2887⟩⟩,⟨⟨Z1006,(R (R Z4203 u26 26) u90 90),Z7610,Z1006⟩,⟨Z1619,(R Z5210 u86 86),Z1619,Z1619⟩,⟨Z2435,(R (R (R Z5595 u26 26) u90 90) u124 124),Z2435,Z2435⟩,⟨(R u62 Z3182 62),Z6780,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3464,Z7114,(R u72 Z184 72)⟩,⟨Z1186,(R (R Z4448 u26 26) u90 90),Z7762,Z1186⟩,⟨Z1869,(R Z5337 u124 124),Z1869,Z1869⟩,⟨Z2673,(R Z5728 u102 102),Z2673,Z2673⟩⟩,⟨⟨Z559,Z3670,Z7422,Z559⟩,⟨Z1389,(R Z4700 u124 124),Z1389,Z1389⟩,⟨Z2080,(R (R (R Z5434 u26 26) u86 86) u90 90),Z2080,Z2080⟩,⟨Z2837,(R Z5854 u124 124),Z2837,Z2837⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3860,Z7522,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 Z1528 62),Z4998,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u107 Z2270 107),Z5525,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6460,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z1028,Z4260,Z7641,Z1028⟩,⟨Z1638,Z5230,Z1638,Z1638⟩,⟨(R u113 Z2509 113),(R (R Z5613 u26 26) u90 90),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3252,Z6806,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3505,Z7167,(R u72 Z334 72)⟩,⟨Z1203,Z4498,Z7782,Z1203⟩,⟨Z1890,(R Z5355 u102 102),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z5762 u102 102),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3694,Z7448,(R Z613 u80 80)⟩,⟨Z1419,(R Z4934 u124 124),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5455 u86 86),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z6118,Z2853,Z2853⟩⟩,⟨⟨Z958,Z3882,Z7558,Z958⟩,⟨Z1583,Z5024,Z1583,Z1583⟩,⟨(R u45 Z2312 45),Z5552,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3045 107),Z6585,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1083,(R Z4326 u86 86),Z7659,Z1083⟩,⟨Z1669,Z5257,Z1669,Z1669⟩,⟨(R u49 Z2525 49),(R (R Z5632 u26 26) u90 90),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3273,Z6843,Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u62 Z3278 62),Z6848,(R u1 Z8 1)⟩,⟨(R Z1094 u69 69),(R (R Z4340 u86 86) u102 102),Z7666,(R Z1094 u69 69)⟩,⟨(R Z1676 u80 80),Z5263,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2532 49),(R (R Z5638 u26 26) u90 90),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u69 69),Z3528,Z7190,(R Z352 u69 69)⟩,⟨Z1212,(R Z4524 u102 102),Z7788,Z1212⟩,⟨(R (R Z1939 u69 69) u102 102),Z5367,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2734,Z5769,Z2734,Z2734⟩⟩,⟨⟨Z618,Z3712,Z7453,Z618⟩,⟨Z1430,Z4941,Z1430,Z1430⟩,⟨Z2178,(R (R Z5461 u86 86) u124 124),Z2178,Z2178⟩,⟨Z2858,Z6205,Z2858,Z2858⟩⟩,⟨⟨Z968,Z4056,Z7565,Z968⟩,⟨Z1588,(R Z5032 u102 102),Z1588,Z1588⟩,⟨(R u109 Z2317 109),Z5558,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,Z6598,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,Z6880,(R u1 Z91 1)⟩,⟨Z1152,Z4384,Z7687,Z1152⟩,⟨(R (R Z1782 u66 66) u102 102),Z5284,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u49 Z2588 49),Z5671,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3591,Z7261,(R u65 Z440 65)⟩,⟨Z1245,Z4596,Z7814,Z1245⟩,⟨Z2017,Z5389,Z2017,Z2017⟩,⟨Z2791,(R (R Z5793 u102 102) u124 124),Z2791,Z2791⟩⟩,⟨⟨Z724,Z3761,Z7470,Z724⟩,⟨Z1466,(R Z4962 u86 86),Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R (R Z5491 u86 86) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2876,Z6335,Z2876,Z2876⟩⟩,⟨⟨Z995,Z4104,Z7593,Z995⟩,⟨Z1608,Z5198,Z1608,Z1608⟩,⟨(R u109 Z2356 109),(R Z5581 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3147 109),Z6700,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3386,Z7091,(R Z163 u8 8)⟩,⟨Z1172,(R (R Z4430 u26 26) u90 90),Z7747,Z1172⟩,⟨Z1847,Z5309,Z1847,Z1847⟩,⟨Z2648,Z5708,Z2648,Z2648⟩⟩,⟨⟨(R u43 Z522 43),Z3632,Z7410,(R u43 Z522 43)⟩,⟨Z1306,Z4660,Z7841,Z1306⟩,⟨Z2051,(R (R (R Z5418 u26 26) u86 86) u90 90),Z2051,Z2051⟩,⟨Z2818,(R Z5831 u102 102),Z2818,Z2818⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z3823,Z7497,(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1506,(R (R Z4982 u26 26) u90 90),Z1506,Z1506⟩,⟨(R u43 Z2243 43),(R (R (R Z5513 u26 26) u90 90) u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2892,Z6426,Z2892,Z2892⟩⟩,⟨⟨Z1017,(R Z4224 u102 102),Z7617,Z1017⟩,⟨Z1625,(R Z5216 u86 86),Z1625,Z1625⟩,⟨(R Z2483 u80 80),(R (R Z5601 u26 26) u90 90),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3232,Z6788,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3473,Z7135,(R u1 Z206 1)⟩,⟨Z1191,(R (R (R Z4458 u26 26) u90 90) u124 124),Z7769,Z1191⟩,⟨Z1877,(R (R Z5343 u26 26) u90 90),Z1877,Z1877⟩,⟨(R Z2679 u124 124),(R Z5744 u124 124),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u16 Z577 16),Z3677,Z7427,(R u16 Z577 16)⟩,⟨Z1395,(R Z4726 u124 124),Z1395,Z1395⟩,⟨(R u72 Z2085 72),(R (R (R Z5439 u26 26) u86 86) u90 90),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2842,Z5865,Z2842,Z2842⟩⟩,⟨⟨(R Z907 u26 26),Z3866,Z7530,(R Z907 u26 26)⟩,⟨Z1572,Z5006,Z1572,Z1572⟩,⟨(R Z2294 u124 124),Z5532,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z6478,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1033,Z4280,Z7648,Z1033⟩,⟨(R u16 Z1645 16),(R (R Z5237 u26 26) u90 90),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2514 113),(R (R Z5619 u26 26) u90 90),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3262,Z6819,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3282,Z6852,(R u65 Z27 65)⟩,⟨Z1100,(R Z4356 u86 86),Z7671,Z1100⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5268,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z5643 u26 26) u90 90),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3547,Z7215,(R u72 Z385 72)⟩,⟨(R Z1222 u8 8),Z4552,Z7792,(R Z1222 u8 8)⟩,⟨Z1955,Z5375,Z1955,Z1955⟩,⟨Z2750,Z5774,Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3718,Z7457,(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1434 u26 26),Z4945,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2202,(R Z5475 u86 86),Z2202,Z2202⟩,⟨Z2864,Z6298,Z2864,Z2864⟩⟩,⟨⟨Z982,(R Z4064 u86 86),Z7569,Z982⟩,⟨Z1592,(R Z5039 u124 124),Z1592,Z1592⟩,⟨(R u109 Z2324 109),(R Z5565 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3074,Z6614,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,Z7069,(R u65 Z116 65)⟩,⟨Z1157,Z4400,Z7708,Z1157⟩,⟨(R u43 Z1793 43),(R Z5291 u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2604 113),Z5679,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3598,Z7279,Z459⟩,⟨Z1254,Z4608,Z7821,Z1254⟩,⟨Z2022,Z5399,Z2022,Z2022⟩,⟨Z2801,Z5803,Z2801,Z2801⟩⟩,⟨⟨Z750,Z3765,Z7479,Z750⟩,⟨Z1471,Z4967,Z1471,Z1471⟩,⟨(R u107 Z2230 107),(R (R Z5496 u86 86) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2880,Z6356,Z2880,Z2880⟩⟩,⟨⟨Z999,Z4118,Z7599,Z999⟩,⟨Z1612,Z5202,Z1612,Z1612⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5588 u26 26) u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u62 Z3169 62),Z6736,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3432,Z7102,(R Z167 u8 8)⟩,⟨Z1178,(R (R (R Z4438 u26 26) u90 90) u102 102),Z7753,Z1178⟩,⟨Z1853,(R (R Z5327 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2652,(R Z5714 u124 124),Z2652,Z2652⟩⟩,⟨⟨(R u107 Z547 107),Z3641,Z7414,(R u107 Z547 107)⟩,⟨Z1369,Z4678,Z7845,Z1369⟩,⟨Z2057,(R Z5424 u86 86),Z2057,Z2057⟩,⟨Z2823,Z5839,Z2823,Z2823⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3828,Z7504,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1514,(R (R Z4986 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u43 Z2247 43),(R (R Z5517 u26 26) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2928 113),Z6435,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1021,Z4236,Z7624,Z1021⟩,⟨(R u16 Z1631 16),(R (R Z5222 u26 26) u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2490 49),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z6794,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3493,Z7141,(R Z321 u8 8)⟩,⟨Z1196,Z4470,Z7775,Z1196⟩,⟨Z1883,(R (R Z5347 u26 26) u90 90),Z1883,Z1883⟩,⟨(R u49 Z2688 49),(R Z5751 u124 124),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z589,Z3684,Z7431,Z589⟩,⟨Z1408,Z4926,Z1408,Z1408⟩,⟨(R u72 Z2095 72),(R Z5445 u86 86),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2846,Z5978,Z2846,Z2846⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z3875,Z7535,(R (R Z932 u66 66) u86 86)⟩,⟨Z1576,(R Z5013 u102 102),Z1576,Z1576⟩,⟨(R u45 Z2301 45),Z5542,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3007 43),Z6545,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z1038,(R Z4304 u124 124),Z7652,Z1038⟩,⟨Z1655,(R (R Z5241 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u113 Z2518 113),(R (R Z5624 u26 26) u90 90),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u62 Z3266 62),Z6825,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3299,Z6859,(R u1 Z37 1)⟩,⟨Z1108,(R Z4368 u86 86),Z7675,Z1108⟩,⟨Z1742,Z5272,Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R (R Z5649 u26 26) u90 90),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3553,Z7229,(R u72 (R u70 Z392 70) 72)⟩,⟨(R Z1226 u8 8),Z4568,Z7799,(R Z1226 u8 8)⟩,⟨(R Z1967 u6 6),(R Z5379 u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z5780 u124 124),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u109 Z663 109),Z3733,Z7462,(R u109 Z663 109)⟩,⟨Z1447,(R Z4952 u86 86),Z1447,Z1447⟩,⟨(R u43 Z2210 43),(R (R Z5481 u86 86) u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2868,Z6312,Z2868,Z2868⟩⟩,⟨⟨Z986,(R (R Z4071 u26 26) u90 90),Z7573,Z986⟩,⟨Z1600,Z5046,Z1600,Z1600⟩,⟨(R u109 Z2328 109),(R Z5569 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3078,Z6673,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,Z7074,(R u65 Z126 65)⟩,⟨Z1161,(R Z4412 u124 124),Z7733,Z1161⟩,⟨(R u107 Z1819 107),(R Z5295 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z5693,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3610,Z7398,(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1279 u26 26),(R Z4626 u102 102),Z7828,(R Z1279 u26 26)⟩,⟨Z2038,(R Z5405 u124 124),Z2038,Z2038⟩,⟨Z2808,(R Z5808 u124 124),Z2808,Z2808⟩⟩,⟨⟨(R Z773 u80 80),Z3793,Z7483,(R Z773 u80 80)⟩,⟨Z1483,(R Z4971 u102 102),Z1483,Z1483⟩,⟨(R u107 Z2235 107),(R Z5502 u86 86),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2884,Z6402,Z2884,Z2884⟩⟩,⟨⟨Z1003,Z4200,Z7603,Z1003⟩,⟨Z1616,Z5207,Z1616,Z1616⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5592 u26 26) u90 90),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u62 Z3179 62),Z6755,(R u62 Z3179 62),(R u62 Z3179 62)⟩⟩⟩,⟨⟨⟨Z175,Z3460,Z7109,Z175⟩,⟨Z1183,(R (R Z4445 u26 26) u90 90),Z7759,Z1183⟩,⟨Z1862,Z5333,Z1862,Z1862⟩,⟨Z2666,Z5721,Z2666,Z2666⟩⟩,⟨⟨(R u107 Z556 107),Z3654,Z7419,(R u107 Z556 107)⟩,⟨Z1385,Z4696,Z7850,Z1385⟩,⟨Z2066,(R (R (R Z5431 u26 26) u86 86) u90 90),Z2066,Z2066⟩,⟨Z2834,(R Z5844 u124 124),Z2834,Z2834⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3854,Z7511,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1518,Z4993,Z1518,Z1518⟩,⟨(R u43 Z2251 43),Z5522,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u62 Z2947 62),Z6454,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z1025,(R Z4244 u124 124),Z7630,Z1025⟩,⟨(R u16 Z1635 16),Z5226,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2506 113),(R (R Z5610 u26 26) u90 90),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3242,Z6802,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3500,Z7158,(R u72 Z331 72)⟩,⟨Z1200,(R Z4484 u102 102),Z7779,Z1200⟩,⟨Z1887,Z5352,Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z5758 u124 124),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z605,Z3690,Z7444,Z605⟩,⟨Z1412,Z4931,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5450 u86 86),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,Z6012,Z2850,Z2850⟩⟩,⟨⟨Z941,Z3879,Z7545,Z941⟩,⟨Z1580,(R Z5021 u102 102),Z1580,Z1580⟩,⟨(R u45 Z2309 45),Z5547,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),Z6562,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1044,(R (R (R Z4318 u26 26) u86 86) u90 90),Z7656,Z1044⟩,⟨Z1662,(R (R Z5246 u26 26) u90 90),Z1662,Z1662⟩,⟨Z2522,(R (R (R Z5628 u26 26) u90 90) u102 102),Z2522,Z2522⟩,⟨Z3270,Z6840,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3312 u124 124) u126 126),Z6874,(R u1 Z44 1)⟩,⟨Z1148,Z4376,Z7682,Z1148⟩,⟨Z1771,(R Z5277 u102 102),Z1771,Z1771⟩,⟨Z2575,Z5659,Z2575,Z2575⟩⟩,⟨⟨Z406,Z3578,Z7249,Z406⟩,⟨(R u72 Z1235 72),(R Z4580 u124 124),Z7808,(R u72 Z1235 72)⟩,⟨Z2002,Z5384,Z2002,Z2002⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z5787 u124 124),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3756,Z7466,(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z4957 u86 86),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2216 43),(R (R Z5487 u86 86) u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2872,Z6326,Z2872,Z2872⟩⟩,⟨⟨Z991,Z4084,Z7584,Z991⟩,⟨Z1604,(R Z5055 u124 124),Z1604,Z1604⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5576,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z6694,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨Z139,Z3357,Z7079,Z139⟩,⟨Z1165,(R (R Z4423 u26 26) u90 90),Z7740,Z1165⟩,⟨Z1838,Z5302,Z1838,Z1838⟩,⟨Z2642,(R Z5699 u124 124),Z2642,Z2642⟩⟩,⟨⟨(R u78 Z498 78),Z3615,Z7405,(R u78 Z498 78)⟩,⟨(R Z1301 u90 90),(R (R Z4640 u102 102) u124 124),Z7834,(R Z1301 u90 90)⟩,⟨Z2047,Z5411,Z2047,Z2047⟩,⟨Z2812,(R Z5822 u102 102),Z2812,Z2812⟩⟩,⟨⟨(R u16 Z783 16),Z3800,Z7489,(R u16 Z783 16)⟩,⟨Z1496,Z4978,Z1496,Z1496⟩,⟨(R u107 Z2239 107),(R (R Z5509 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2888,Z6414,Z2888,Z2888⟩⟩,⟨⟨Z1007,(R (R Z4204 u26 26) u90 90),Z7611,Z1007⟩,⟨Z1620,(R Z5211 u86 86),Z1620,Z1620⟩,⟨(R u16 Z2455 16),(R (R Z5597 u26 26) u90 90),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u62 Z3183 62),Z6781,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3465,Z7115,(R u72 Z185 72)⟩,⟨Z1187,(R (R Z4450 u26 26) u90 90),Z7763,Z1187⟩,⟨Z1870,Z5339,Z1870,Z1870⟩,⟨(R Z2675 u124 124),Z5738,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z565,Z3671,Z7423,Z565⟩,⟨Z1390,Z4708,Z1390,Z1390⟩,⟨Z2081,(R (R (R (R Z5435 u26 26) u86 86) u90 90) u102 102),Z2081,Z2081⟩,⟨Z2838,Z5856,Z2838,Z2838⟩⟩,⟨⟨Z883,Z3861,Z7523,Z883⟩,⟨(R u62 Z1534 62),(R Z4999 u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u107 Z2272 107),Z5526,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z6464,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1029,(R (R Z4262 u26 26) u90 90),Z7643,Z1029⟩,⟨(R u16 Z1639 16),Z5231,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2510 113),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3255,Z6809,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3506,Z7168,(R u72 Z335 72)⟩,⟨Z1205,Z4500,Z7783,Z1205⟩,⟨(R u45 Z1892 45),Z5358,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R Z5763 u102 102),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3696,Z7449,(R Z614 u80 80)⟩,⟨Z1420,Z4936,Z1420,Z1420⟩,⟨Z2155,(R (R Z5456 u86 86) u102 102),Z2155,Z2155⟩,⟨Z2854,Z6122,Z2854,Z2854⟩⟩,⟨⟨Z959,Z3883,Z7559,Z959⟩,⟨Z1584,(R Z5026 u124 124),Z1584,Z1584⟩,⟨(R u109 Z2313 109),Z5553,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z6586,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R Z4328 u86 86),Z7662,(R (R Z1089 u69 69) u86 86)⟩,⟨(R Z1672 u80 80),Z5259,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z5633 u26 26) u90 90),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3274,Z6844,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u62 Z3279 62),Z6849,(R u1 Z9 1)⟩,⟨Z1096,(R Z4342 u86 86),Z7667,Z1096⟩,⟨(R Z1677 u80 80),Z5264,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z5639 u26 26) u90 90),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3540,Z7193,(R u72 (R u70 Z380 70) 72)⟩,⟨Z1214,Z4532,Z7789,Z1214⟩,⟨Z1944,Z5368,Z1944,Z1944⟩,⟨(R u62 Z2742 62),Z5770,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u45 Z634 45),Z3713,Z7454,(R u45 Z634 45)⟩,⟨Z1431,Z4942,Z1431,Z1431⟩,⟨Z2179,(R Z5463 u86 86),Z2179,Z2179⟩,⟨Z2859,Z6218,Z2859,Z2859⟩⟩,⟨⟨Z970,Z4058,Z7566,Z970⟩,⟨Z1589,(R (R Z5033 u102 102) u124 124),Z1589,Z1589⟩,⟨(R u109 Z2319 109),(R Z5561 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3070,Z6599,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,Z6883,(R u1 Z100 1)⟩,⟨Z1154,Z4388,Z7691,Z1154⟩,⟨Z1784,(R Z5287 u102 102),Z1784,Z1784⟩,⟨(R u49 Z2591 49),Z5673,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3593,Z7268,(R u65 Z446 65)⟩,⟨(R u72 Z1246 72),Z4600,Z7815,(R u72 Z1246 72)⟩,⟨Z2018,(R Z5392 u102 102),Z2018,Z2018⟩,⟨Z2795,Z5797,Z2795,Z2795⟩⟩,⟨⟨(R u16 Z726 16),Z3762,Z7474,(R u16 Z726 16)⟩,⟨Z1467,(R (R Z4963 u86 86) u124 124),Z1467,Z1467⟩,⟨(R u107 Z2227 107),(R Z5493 u86 86),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2877,Z6336,Z2877,Z2877⟩⟩,⟨⟨Z996,Z4108,Z7596,Z996⟩,⟨Z1609,Z5199,Z1609,Z1609⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5583,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3150 109),Z6712,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3388,Z7095,(R Z164 u8 8)⟩,⟨Z1175,(R (R Z4432 u26 26) u90 90),Z7749,Z1175⟩,⟨Z1849,(R Z5311 u124 124),Z1849,Z1849⟩,⟨Z2649,Z5710,Z2649,Z2649⟩⟩,⟨⟨(R u43 Z531 43),Z3633,Z7411,(R u43 Z531 43)⟩,⟨Z1360,(R Z4664 u124 124),Z7842,Z1360⟩,⟨Z2052,(R Z5419 u86 86),Z2052,Z2052⟩,⟨Z2820,(R (R Z5832 u102 102) u124 124),Z2820,Z2820⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z3825,Z7500,(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1507,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1507,Z1507⟩,⟨(R u43 Z2244 43),(R (R Z5514 u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2902 49),Z6430,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1018,Z4232,Z7618,Z1018⟩,⟨Z1626,(R Z5218 u86 86),Z1626,Z1626⟩,⟨(R Z2484 u80 80),(R (R Z5602 u26 26) u90 90),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3234,Z6789,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3488,Z7137,(R u1 Z207 1)⟩,⟨Z1192,(R (R (R Z4460 u26 26) u90 90) u124 124),Z7772,Z1192⟩,⟨Z1879,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1879,Z1879⟩,⟨(R Z2680 u124 124),Z5746,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z579,Z3680,Z7428,Z579⟩,⟨Z1397,(R Z4728 u124 124),Z1397,Z1397⟩,⟨Z2092,(R (R (R (R Z5440 u26 26) u86 86) u90 90) u124 124),Z2092,Z2092⟩,⟨Z2843,(R Z5867 u124 124),Z2843,Z2843⟩⟩,⟨⟨(R Z908 u26 26),Z3868,Z7531,(R Z908 u26 26)⟩,⟨Z1573,Z5007,Z1573,Z1573⟩,⟨(R u45 Z2297 45),Z5536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,Z6480,Z2999,Z2999⟩⟩,⟨⟨Z1035,Z4296,Z7649,Z1035⟩,⟨Z1647,(R (R Z5238 u26 26) u90 90),Z1647,Z1647⟩,⟨(R u113 Z2515 113),(R (R Z5620 u26 26) u90 90),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3263,Z6820,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3283,Z6853,(R u65 Z31 65)⟩,⟨Z1102,(R (R Z4358 u86 86) u124 124),Z7672,Z1102⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5269 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3548,Z7219,(R u72 Z386 72)⟩,⟨Z1223,Z4556,Z7793,Z1223⟩,⟨Z1964,Z5376,Z1964,Z1964⟩,⟨(R u62 Z2751 62),(R Z5776 u124 124),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3719,Z7458,(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1439 u26 26),Z4946,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2203,(R Z5476 u86 86),Z2203,Z2203⟩,⟨Z2865,Z6300,Z2865,Z2865⟩⟩,⟨⟨Z983,Z4068,Z7570,Z983⟩,⟨Z1593,Z5042,Z1593,Z1593⟩,⟨(R u109 Z2325 109),Z5566,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3075,Z6616,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,Z7070,(R u65 Z117 65)⟩,⟨Z1158,Z4404,Z7726,Z1158⟩,⟨Z1807,Z5292,Z1807,Z1807⟩,⟨(R u113 Z2605 113),(R Z5682 u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z463,Z3601,Z7288,Z463⟩,⟨Z1267,(R Z4612 u124 124),Z7823,Z1267⟩,⟨Z2023,Z5402,Z2023,Z2023⟩,⟨Z2804,(R Z5804 u124 124),Z2804,Z2804⟩⟩,⟨⟨Z764,Z3767,Z7480,Z764⟩,⟨Z1472,Z4968,Z1472,Z1472⟩,⟨(R u107 Z2232 107),(R Z5498 u86 86),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2881,Z6364,Z2881,Z2881⟩⟩,⟨⟨Z1000,Z4120,Z7600,Z1000⟩,⟨Z1613,Z5203,Z1613,Z1613⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5589 u26 26) u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u62 Z3171 62),Z6738,(R u62 Z3171 62),(R u62 Z3171 62)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3434,Z7103,(R u72 Z172 72)⟩,⟨Z1179,(R (R (R Z4440 u26 26) u90 90) u102 102),Z7755,Z1179⟩,⟨Z1856,Z5330,Z1856,Z1856⟩,⟨Z2653,Z5716,Z2653,Z2653⟩⟩,⟨⟨(R u107 Z548 107),Z3651,Z7415,(R u107 Z548 107)⟩,⟨Z1371,Z4680,Z7846,Z1371⟩,⟨Z2060,(R Z5426 u86 86),Z2060,Z2060⟩,⟨Z2828,(R Z5840 u124 124),Z2828,Z2828⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3829,Z7506,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1515,(R (R Z4987 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u43 Z2248 43),(R (R (R Z5518 u26 26) u90 90) u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2934 113),Z6438,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1022,Z4238,Z7626,Z1022⟩,⟨Z1632,Z5223,Z1632,Z1632⟩,⟨(R u49 Z2495 49),(R (R Z5607 u26 26) u90 90),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3238,Z6796,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3495,Z7142,(R Z323 u8 8)⟩,⟨Z1197,Z4472,Z7776,Z1197⟩,⟨Z1884,(R (R Z5348 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R Z5753 u102 102),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z593,Z3686,Z7432,Z593⟩,⟨Z1409,Z4927,Z1409,Z1409⟩,⟨(R Z2096 u102 102),(R (R Z5446 u86 86) u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2847,Z5982,Z2847,Z2847⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z3876,Z7536,(R (R Z933 u66 66) u90 90)⟩,⟨Z1577,Z5016,Z1577,Z1577⟩,⟨(R u45 Z2306 45),Z5544,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3009 43),Z6552,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1040,Z4312,Z7653,Z1040⟩,⟨Z1656,(R (R Z5242 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u113 Z2519 113),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u62 Z3267 62),Z6827,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3300,Z6861,(R u1 Z38 1)⟩,⟨Z1110,(R (R Z4370 u26 26) u90 90),Z7678,Z1110⟩,⟨Z1744,Z5273,Z1744,Z1744⟩,⟨(R u113 Z2557 113),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3555,Z7230,(R u72 (R u70 Z395 70) 72)⟩,⟨(R Z1227 u8 8),Z4570,Z7801,(R Z1227 u8 8)⟩,⟨(R Z1968 u6 6),Z5381,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R (R Z2782 u86 86) u126 126),Z5782,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3735,Z7463,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1456,(R (R (R Z4953 u26 26) u86 86) u90 90),Z1456,Z1456⟩,⟨(R u43 Z2211 43),(R (R Z5483 u86 86) u102 102),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2869,Z6314,Z2869,Z2869⟩⟩,⟨⟨Z988,(R (R Z4072 u26 26) u90 90),Z7574,Z988⟩,⟨Z1601,(R Z5048 u124 124),Z1601,Z1601⟩,⟨Z2329,Z5572,Z2329,Z2329⟩,⟨Z3105,Z6677,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,Z7076,(R u65 Z127 65)⟩,⟨Z1162,Z4420,Z7736,Z1162⟩,⟨(R u107 Z1828 107),Z5297,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),Z5694,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3611,Z7399,(R u78 Z486 78)⟩,⟨Z1292,(R Z4628 u102 102),Z7829,Z1292⟩,⟨Z2043,Z5407,Z2043,Z2043⟩,⟨Z2809,Z5810,Z2809,Z2809⟩⟩,⟨⟨(R Z774 u80 80),Z3794,Z7484,(R Z774 u80 80)⟩,⟨Z1490,Z4972,Z1490,Z1490⟩,⟨(R u107 Z2236 107),(R (R Z5503 u86 86) u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2885,Z6404,Z2885,Z2885⟩⟩,⟨⟨Z1004,(R (R Z4201 u26 26) u90 90),Z7604,Z1004⟩,⟨Z1617,(R Z5208 u86 86),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5593 u26 26) u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u62 Z3180 62),Z6760,(R u62 Z3180 62),(R u62 Z3180 62)⟩⟩⟩,⟨⟨⟨Z176,Z3462,Z7110,Z176⟩,⟨Z1184,(R (R Z4446 u26 26) u90 90),Z7760,Z1184⟩,⟨Z1863,Z5335,Z1863,Z1863⟩,⟨Z2667,Z5724,Z2667,Z2667⟩⟩,⟨⟨(R u107 Z557 107),Z3656,Z7420,(R u107 Z557 107)⟩,⟨Z1387,(R Z4698 u124 124),Z7851,Z1387⟩,⟨(R Z2072 u8 8),(R (R (R Z5432 u26 26) u86 86) u90 90),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2835,(R Z5847 u124 124),Z2835,Z2835⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3858,Z7514,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1519,(R Z4994 u102 102),Z1519,Z1519⟩,⟨(R u43 Z2252 43),Z5523,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u62 Z2957 62),Z6456,(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z1026,Z4250,Z7632,Z1026⟩,⟨Z1636,Z5228,Z1636,Z1636⟩,⟨(R u113 Z2507 113),(R (R Z5611 u26 26) u90 90),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3244,Z6803,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3501,Z7163,(R u72 Z332 72)⟩,⟨Z1201,Z4492,Z7780,Z1201⟩,⟨Z1888,Z5353,Z1888,Z1888⟩,⟨(R u113 Z2713 113),Z5760,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z611,Z3691,Z7445,Z611⟩,⟨Z1413,Z4932,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5451 u86 86) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2851,Z6025,Z2851,Z2851⟩⟩,⟨⟨Z945,Z3880,Z7552,Z945⟩,⟨Z1581,Z5022,Z1581,Z1581⟩,⟨(R u45 Z2310 45),(R Z5548 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3042 107),Z6572,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1065,(R (R (R Z4320 u26 26) u86 86) u90 90),Z7657,Z1065⟩,⟨Z1664,Z5247,Z1664,Z1664⟩,⟨(R u49 Z2523 49),(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3271,Z6841,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3313 u124 124) u126 126),Z6875,(R u1 Z45 1)⟩,⟨Z1149,Z4378,Z7683,Z1149⟩,⟨(R (R Z1779 u66 66) u102 102),Z5279,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u49 Z2576 49),(R Z5664 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3579,Z7253,(R u1 Z414 1)⟩,⟨Z1236,Z4586,Z7810,Z1236⟩,⟨Z2003,Z5385,Z2003,Z2003⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z5789 u102 102),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3758,Z7467,(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z4958 u86 86) u102 102),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),(R Z5488 u86 86),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,Z6332,Z2873,Z2873⟩⟩,⟨⟨Z992,Z4088,Z7588,Z992⟩,⟨Z1605,Z5194,Z1605,Z1605⟩,⟨(R u45 Z2334 45),Z5577,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3121 45),Z6695,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z7080,Z141⟩,⟨Z1166,(R (R Z4424 u26 26) u90 90),Z7741,Z1166⟩,⟨Z1840,(R Z5304 u124 124),Z1840,Z1840⟩,⟨Z2645,Z5701,Z2645,Z2645⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3617,Z7406,(R (R Z509 u66 66) u90 90)⟩,⟨(R Z1302 u90 90),(R Z4648 u102 102),Z7837,(R Z1302 u90 90)⟩,⟨Z2048,(R Z5412 u124 124),Z2048,Z2048⟩,⟨Z2815,(R (R Z5825 u102 102) u124 124),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z784 16),Z3818,Z7492,(R u16 Z784 16)⟩,⟨Z1500,(R (R Z4979 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u107 Z2240 107),(R (R Z5510 u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2889,Z6416,Z2889,Z2889⟩⟩,⟨⟨Z1008,Z4210,Z7612,Z1008⟩,⟨Z1622,(R Z5213 u86 86),Z1622,Z1622⟩,⟨Z2456,(R (R Z5598 u26 26) u90 90),Z2456,Z2456⟩,⟨(R u62 Z3184 62),Z6783,(R u62 Z3184 62),(R u62 Z3184 62)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3467,Z7116,(R u72 Z186 72)⟩,⟨Z1188,(R (R Z4452 u26 26) u90 90),Z7764,Z1188⟩,⟨Z1873,(R (R Z5340 u26 26) u90 90),Z1873,Z1873⟩,⟨(R Z2676 u124 124),Z5739,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z3672,Z7424,(R u16 Z566 16)⟩,⟨Z1391,(R Z4710 u124 124),Z1391,Z1391⟩,⟨(R u72 Z2082 72),(R (R (R Z5436 u26 26) u86 86) u90 90),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2839,(R Z5857 u124 124),Z2839,Z2839⟩⟩,⟨⟨(R Z904 u26 26),Z3862,Z7525,(R Z904 u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5001,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),Z5527,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z6474,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1030,(R (R Z4264 u26 26) u90 90),Z7644,Z1030⟩,⟨(R u16 Z1641 16),(R Z5232 u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2511 113),(R (R Z5616 u26 26) u90 90),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3258,Z6810,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),Z3517,Z7169,(R u72 Z336 72)⟩,⟨Z1206,Z4512,Z7784,Z1206⟩,⟨(R u45 Z1898 45),(R Z5360 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),(R Z5764 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z615,Z3707,Z7450,Z615⟩,⟨Z1421,Z4938,Z1421,Z1421⟩,⟨Z2175,(R Z5457 u86 86),Z2175,Z2175⟩,⟨Z2855,Z6133,Z2855,Z2855⟩⟩,⟨⟨Z960,Z3884,Z7560,Z960⟩,⟨Z1585,Z5028,Z1585,Z1585⟩,⟨(R u109 Z2314 109),Z5554,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3059,Z6588,Z3059,Z3059⟩⟩,⟨⟨(R Z1090 u86 86),(R Z4334 u86 86),Z7663,(R Z1090 u86 86)⟩,⟨Z1673,(R Z5260 u102 102),Z1673,Z1673⟩,⟨(R u49 Z2528 49),(R (R Z5634 u26 26) u90 90),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u62 Z3275 62),Z6845,(R u62 Z3275 62),(R u62 Z3275 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u62 Z3280 62),Z6850,(R u1 Z18 1)⟩,⟨Z1097,(R Z4350 u86 86),Z7668,Z1097⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5265 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3545,Z7194,(R u72 (R u70 Z382 70) 72)⟩,⟨Z1216,Z4536,Z7790,Z1216⟩,⟨Z1946,Z5369,Z1946,Z1946⟩,⟨(R u62 Z2748 62),(R Z5771 u124 124),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u45 Z637 45),Z3715,Z7455,(R u45 Z637 45)⟩,⟨Z1432,Z4943,Z1432,Z1432⟩,⟨Z2197,(R (R Z5473 u86 86) u102 102),Z2197,Z2197⟩,⟨Z2860,Z6220,Z2860,Z2860⟩⟩,⟨⟨Z971,Z4060,Z7567,Z971⟩,⟨Z1590,(R Z5035 u102 102),Z1590,Z1590⟩,⟨(R u109 Z2322 109),(R Z5562 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3071,Z6600,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3319,Z7041,(R u1 Z104 1)⟩,⟨Z1155,(R Z4392 u102 102),Z7701,Z1155⟩,⟨(R u43 Z1789 43),(R Z5288 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),Z5674,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3595,Z7270,(R u65 Z449 65)⟩,⟨(R u72 Z1247 72),Z4604,Z7817,(R u72 Z1247 72)⟩,⟨Z2020,(R Z5393 u102 102),Z2020,Z2020⟩,⟨Z2796,Z5798,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z730 16),Z3763,Z7475,(R u16 Z730 16)⟩,⟨Z1468,(R Z4965 u86 86),Z1468,Z1468⟩,⟨(R u107 Z2228 107),(R Z5494 u86 86),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,Z6338,Z2878,Z2878⟩⟩,⟨⟨Z997,(R Z4110 u124 124),Z7597,Z997⟩,⟨Z1610,(R Z5200 u102 102),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5585 u124 124),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3151 109),Z6733,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z165,Z3412,Z7097,Z165⟩,⟨Z1176,(R (R Z4434 u26 26) u90 90),Z7750,Z1176⟩,⟨Z1850,(R (R (R Z5314 u26 26) u86 86) u90 90),Z1850,Z1850⟩,⟨Z2650,Z5712,Z2650,Z2650⟩⟩,⟨⟨(R u107 Z542 107),Z3635,Z7412,(R u107 Z542 107)⟩,⟨Z1361,Z4675,Z7843,Z1361⟩,⟨Z2054,(R Z5420 u86 86),Z2054,Z2054⟩,⟨Z2821,(R Z5834 u102 102),Z2821,Z2821⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z3826,Z7502,(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1510,(R (R Z4984 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u43 Z2245 43),(R (R Z5515 u26 26) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2921 113),Z6433,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1019,Z4233,Z7619,Z1019⟩,⟨Z1627,(R (R Z5219 u86 86) u124 124),Z1627,Z1627⟩,⟨(R Z2485 u80 80),(R (R Z5603 u26 26) u90 90),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3235,Z6790,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z300,Z3489,Z7138,Z300⟩,⟨Z1193,(R (R Z4466 u26 26) u90 90),Z7773,Z1193⟩,⟨Z1880,(R (R Z5345 u26 26) u90 90),Z1880,Z1880⟩,⟨Z2681,(R Z5747 u124 124),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z582 16),Z3682,Z7429,(R u16 Z582 16)⟩,⟨Z1401,(R Z4922 u86 86),Z1401,Z1401⟩,⟨(R u72 Z2093 72),(R (R (R Z5442 u26 26) u86 86) u90 90),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2844,(R Z5870 u124 124),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z3873,Z7533,(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1574,(R Z5009 u124 124),Z1574,Z1574⟩,⟨(R u45 Z2299 45),Z5537,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3002 43),Z6486,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z1036,Z4298,Z7650,Z1036⟩,⟨Z1652,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1652,Z1652⟩,⟨(R u113 Z2516 113),(R (R Z5621 u26 26) u90 90),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3264,Z6821,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3284,Z6854,(R u65 Z32 65)⟩,⟨Z1104,(R (R Z4360 u86 86) u124 124),Z7673,Z1104⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5270,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z5646 u26 26) u90 90),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3550,Z7223,(R u72 Z389 72)⟩,⟨(R Z1224 u8 8),(R Z4560 u102 102),Z7795,(R Z1224 u8 8)⟩,⟨(R Z1965 u6 6),Z5377,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u62 Z2752 62),Z5778,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u109 Z657 109),Z3721,Z7459,(R u109 Z657 109)⟩,⟨Z1444,Z4948,Z1444,Z1444⟩,⟨Z2204,(R Z5477 u86 86),Z2204,Z2204⟩,⟨Z2866,Z6302,Z2866,Z2866⟩⟩,⟨⟨Z984,(R (R Z4069 u26 26) u90 90),Z7571,Z984⟩,⟨Z1596,Z5043,Z1596,Z1596⟩,⟨(R u109 Z2326 109),Z5567,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3076,Z6625,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3337,Z7072,(R u65 Z118 65)⟩,⟨Z1159,Z4406,Z7729,Z1159⟩,⟨(R u107 Z1815 107),Z5293,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R Z5686 u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z474,Z3606,Z7289,Z474⟩,⟨(R Z1275 u26 26),Z4620,Z7825,(R Z1275 u26 26)⟩,⟨Z2025,Z5403,Z2025,Z2025⟩,⟨Z2806,Z5806,Z2806,Z2806⟩⟩,⟨⟨Z767,Z3773,Z7481,Z767⟩,⟨Z1473,Z4969,Z1473,Z1473⟩,⟨(R u107 Z2233 107),(R Z5499 u86 86),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2882,Z6366,Z2882,Z2882⟩⟩,⟨⟨Z1001,(R Z4194 u86 86),Z7601,Z1001⟩,⟨Z1614,Z5204,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u62 Z3173 62),Z6739,(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3437,Z7107,(R u72 Z173 72)⟩,⟨Z1180,(R (R Z4442 u26 26) u90 90),Z7757,Z1180⟩,⟨Z1858,Z5331,Z1858,Z1858⟩,⟨Z2654,Z5718,Z2654,Z2654⟩⟩,⟨⟨(R u107 Z551 107),Z3652,Z7417,(R u107 Z551 107)⟩,⟨Z1383,(R Z4684 u124 124),Z7848,Z1383⟩,⟨Z2061,(R Z5427 u86 86),Z2061,Z2061⟩,⟨Z2831,Z5842,Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3830,Z7507,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1516,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1516,Z1516⟩,⟨(R u43 Z2249 43),(R (R Z5520 u26 26) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2937 113),Z6442,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1023,Z4240,Z7628,Z1023⟩,⟨(R u16 Z1633 16),Z5224,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2496 49),(R (R Z5608 u26 26) u90 90),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3239,Z6797,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3496,Z7144,(R Z324 u8 8)⟩,⟨Z1198,Z4476,Z7777,Z1198⟩,⟨Z1885,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1885,Z1885⟩,⟨(R u49 Z2700 49),Z5755,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z594,Z3688,Z7433,Z594⟩,⟨Z1410,Z4928,Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5447 u86 86),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2848,Z5984,Z2848,Z2848⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z3877,Z7538,(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1578,(R Z5018 u124 124),Z1578,Z1578⟩,⟨(R u45 Z2307 45),Z5545,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),Z6554,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1041,(R Z4314 u86 86),Z7654,Z1041⟩,⟨Z1658,(R (R Z5243 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u113 Z2520 113),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u62 Z3268 62),Z6828,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3310,Z6869,(R u1 Z39 1)⟩,⟨Z1113,(R (R Z4372 u26 26) u90 90),Z7679,Z1113⟩,⟨Z1754,(R Z5274 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z5653,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z398 72),Z3572,Z7234,(R u72 Z398 72)⟩,⟨Z1232,Z4572,Z7803,Z1232⟩,⟨(R Z1969 u6 6),(R Z5382 u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z5783 u124 124),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u78 Z703 78),Z3737,Z7464,(R u78 Z703 78)⟩,⟨(R Z1460 u90 90),(R Z4954 u86 86),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2212 43),(R (R Z5484 u86 86) u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,Z6316,Z2870,Z2870⟩⟩,⟨⟨Z989,Z4076,Z7576,Z989⟩,⟨Z1602,(R Z5051 u124 124),Z1602,Z1602⟩,⟨(R u45 Z2330 45),Z5573,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z6681,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,Z7077,(R u65 Z128 65)⟩,⟨Z1163,(R (R Z4421 u26 26) u90 90),Z7737,Z1163⟩,⟨Z1833,Z5299,Z1833,Z1833⟩,⟨Z2628,Z5697,Z2628,Z2628⟩⟩,⟨⟨Z489,Z3613,Z7401,Z489⟩,⟨Z1296,(R Z4632 u102 102),Z7832,Z1296⟩,⟨Z2044,Z5408,Z2044,Z2044⟩,⟨Z2810,(R Z5818 u102 102),Z2810,Z2810⟩⟩,⟨⟨(R Z775 u80 80),Z3795,Z7485,(R Z775 u80 80)⟩,⟨Z1493,Z4973,Z1493,Z1493⟩,⟨(R u107 Z2237 107),(R Z5505 u86 86),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2886,Z6406,Z2886,Z2886⟩⟩,⟨⟨Z1005,(R (R Z4202 u26 26) u90 90),Z7608,Z1005⟩,⟨Z1618,(R (R (R Z5209 u26 26) u86 86) u90 90),Z1618,Z1618⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5594 u26 26) u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u62 Z3181 62),Z6779,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨Z177,Z3463,Z7113,Z177⟩,⟨Z1185,(R (R Z4447 u26 26) u90 90),Z7761,Z1185⟩,⟨Z1866,Z5336,Z1866,Z1866⟩,⟨Z2670,(R Z5727 u102 102),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z558 107),Z3658,Z7421,(R u107 Z558 107)⟩,⟨Z1388,(R Z4699 u124 124),Z7852,Z1388⟩,⟨(R Z2074 u8 8),(R (R (R Z5433 u26 26) u86 86) u90 90),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2836,(R Z5851 u124 124),Z2836,Z2836⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3859,Z7521,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 Z1523 62),Z4997,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2269 107),(R Z5524 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 Z2958 62),Z6458,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z1027,Z4252,Z7639,Z1027⟩,⟨(R u16 Z1637 16),Z5229,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2508 113),(R (R Z5612 u26 26) u90 90),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3246,Z6805,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3503,Z7165,(R u72 Z333 72)⟩,⟨Z1202,Z4496,Z7781,Z1202⟩,⟨Z1889,Z5354,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z5761 u102 102),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3692,Z7447,(R Z612 u80 80)⟩,⟨Z1418,Z4933,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5453 u86 86),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,Z6110,Z2852,Z2852⟩⟩,⟨⟨Z957,Z3881,Z7557,Z957⟩,⟨Z1582,Z5023,Z1582,Z1582⟩,⟨(R u45 Z2311 45),Z5550,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3044 107),Z6577,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1068,(R Z4322 u86 86),Z7658,Z1068⟩,⟨Z1666,Z5253,Z1666,Z1666⟩,⟨(R u49 Z2524 49),(R (R (R Z5631 u26 26) u90 90) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3272,Z6842,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3314 u126 126),Z6877,Z88⟩,⟨Z1150,Z4380,Z7684,Z1150⟩,⟨(R (R Z1780 u66 66) u102 102),Z5281,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u49 Z2579 49),Z5665,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3585,Z7256,(R u65 Z434 65)⟩,⟨(R u72 Z1237 72),Z4588,Z7811,(R u72 Z1237 72)⟩,⟨Z2006,Z5386,Z2006,Z2006⟩,⟨Z2787,(R Z5791 u102 102),Z2787,Z2787⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3759,Z7468,(R u78 (R u70 Z717 70) 78)⟩,⟨(R Z1464 u124 124),(R Z4959 u86 86),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2224 43),(R Z5489 u86 86),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2874,Z6333,Z2874,Z2874⟩⟩,⟨⟨Z993,(R Z4092 u102 102),Z7589,Z993⟩,⟨Z1606,(R (R Z5195 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5578 u124 124),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u109 Z3143 109),Z6697,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z161,Z3382,Z7083,Z161⟩,⟨Z1167,(R (R Z4426 u26 26) u90 90),Z7744,Z1167⟩,⟨Z1841,Z5306,Z1841,Z1841⟩,⟨Z2646,Z5704,Z2646,Z2646⟩⟩,⟨⟨Z512,Z3619,Z7407,Z512⟩,⟨(R Z1304 u90 90),Z4652,Z7838,(R Z1304 u90 90)⟩,⟨Z2049,Z5414,Z2049,Z2049⟩,⟨Z2816,(R Z5828 u102 102),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z787 16),Z3820,Z7493,(R u16 Z787 16)⟩,⟨Z1501,(R (R Z4980 u26 26) u90 90),Z1501,Z1501⟩,⟨(R u107 Z2241 107),(R (R Z5511 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2890,Z6418,Z2890,Z2890⟩⟩,⟨⟨Z1009,Z4216,Z7613,Z1009⟩,⟨Z1623,(R (R Z5214 u86 86) u102 102),Z1623,Z1623⟩,⟨Z2478,(R (R Z5599 u26 26) u90 90),Z2478,Z2478⟩,⟨Z3211,Z6784,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z187,Z3471,Z7128,Z187⟩,⟨Z1189,(R (R Z4454 u26 26) u90 90),Z7765,Z1189⟩,⟨Z1875,(R (R Z5341 u26 26) u90 90),Z1875,Z1875⟩,⟨Z2677,(R Z5740 u124 124),Z2677,Z2677⟩⟩,⟨⟨(R u16 Z570 16),Z3674,Z7425,(R u16 Z570 16)⟩,⟨Z1393,(R Z4712 u124 124),Z1393,Z1393⟩,⟨Z2083,(R (R (R Z5437 u26 26) u86 86) u90 90),Z2083,Z2083⟩,⟨Z2840,Z5859,Z2840,Z2840⟩⟩,⟨⟨(R Z905 u26 26),Z3863,Z7526,(R Z905 u26 26)⟩,⟨(R u78 Z1548 78),Z5003,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2275 107),(R Z5529 u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6476,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z1031,Z4274,Z7645,Z1031⟩,⟨(R u16 Z1642 16),(R (R Z5235 u26 26) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2512 113),(R (R (R Z5617 u26 26) u90 90) u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3260,Z6813,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z343,Z3519,Z7172,Z343⟩,⟨Z1208,Z4516,Z7786,Z1208⟩,⟨Z1913,Z5362,Z1913,Z1913⟩,⟨(R u113 Z2725 113),(R (R Z5765 u102 102) u124 124),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3708,Z7451,(R Z616 u80 80)⟩,⟨Z1422,(R (R Z4939 u26 26) u90 90),Z1422,Z1422⟩,⟨Z2176,(R Z5459 u86 86),Z2176,Z2176⟩,⟨Z2856,Z6134,Z2856,Z2856⟩⟩,⟨⟨Z962,Z3885,Z7561,Z962⟩,⟨Z1586,(R Z5029 u102 102),Z1586,Z1586⟩,⟨(R u109 Z2315 109),Z5555,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3063,Z6594,Z3063,Z3063⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R Z4336 u86 86),Z7664,(R (R Z1091 u69 69) u86 86)⟩,⟨(R Z1674 u80 80),Z5261,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2529 49),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u62 Z3276 62),Z6846,(R u62 Z3276 62),(R u62 Z3276 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40945 ok40945)
