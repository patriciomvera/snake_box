import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s24358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113262784528448) (lf 9003074071839315427408) (lf 57349)) (node (lf 15503646887) (lf 918844280247222316) (lf 15503646887) (lf 15503646887)) (node (lf 53331750412305) (lf 1062977069569114216) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 9002803822876323872788) (lf 16443662515) (lf 16443662515))) (node (node (lf 110511187370119) (lf 756683906530738192) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583339) (lf 1080987063388209216) (lf 16040583339) (lf 16040583339)) (node (lf 991329) (lf 8707655911099364409352) (lf 991329) (lf 991329)) (node (lf 9445881521099197104318) (lf 1098976176351641650) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 26939175837705) (lf 83567179038744) (lf 26939175837705) (lf 26939175837705)) (node (lf 1116994424628641944) (lf 1004400582834143244) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7315693605) (lf 828752500785184780) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 1153025969217847332) (lf 3195205) (lf 3195205))) (node (node (lf 828750302635278472) (lf 927828389891932190) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 128106595147913) (lf 1062965521542905892) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 9003056020057410568204) (lf 16846250155) (lf 16846250155)) (node (lf 1144021517400522768) (lf 8707664940288851722288) (lf 1144021517400522768) (lf 1144021517400522768)))) (node (node (node (lf 1597587) (lf 954875284275494988) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 1008922871206674476) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178595533) (lf 6272523563778688778248) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130791) (lf 9002947938064399990804) (lf 16712130791) (lf 16712130791))) (node (node (lf 1006739467) (lf 8855256889685120040976) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672337) (lf 9150666034429723279432) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728715) (lf 8707800026287440527368) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 1099008062188847212) (lf 3195139) (lf 3195139))) (node (node (lf 97317584773261) (lf 1008889885857677336) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819292319) (lf 950349691261059092) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 9002758782482003574796) (lf 7047274535) (lf 7047274535)) (node (lf 3375457) (lf 6494019617145101828134) (lf 3375457) (lf 3375457))) (node (node (lf 87971266199692) (lf 8265069173412979130398) (lf 87971266199692) (lf 87971266199692)) (node (lf 13893197963) (lf 950367284923760682) (lf 13893197963) (lf 13893197963)) (node (lf 13503584177088541540430) (lf 828752500919402510) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 1116999920173121560) (lf 1153035865627951152) (lf 1116999920173121560) (lf 1116999920173121560)))) (node (node (node (lf 13221568645) (lf 1080987068958376032) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 8855355989767643299894) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132505178546321) (lf 6051198663690790535176) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303956185273) (lf 1071946882005975076) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9887797105876965343236) (lf 7600977371862391160848) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3422855189) (lf 9150593983432754987092) (lf 3422855189) (lf 3422855189)) (node (lf 141302345375905) (lf 8781289767206029213708) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490065) (lf 8560054952304818077732) (lf 3490065) (lf 3490065))) (node (node (lf 12013756563) (lf 9150539907251877609496) (lf 12013756563) (lf 12013756563)) (node (lf 46734412161093) (lf 116009886548010) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205487820872) (lf 7674638245168773726220) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342703) (lf 6567833617236861780010) (lf 3342703) (lf 3342703))) (node (node (lf 123705863954585) (lf 954855485616783400) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724033677) (lf 1044957720908464176) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946257) (lf 1153049057485979662) (lf 62129856946257) (lf 62129856946257)) (node (lf 1080953531370700830) (lf 8707800049377184710706) (lf 1080953531370700830) (lf 1080953531370700830)))) (node (node (node (lf 13355835527) (lf 7526956208386795044880) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 1117002666804314176) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098995421161226388) (lf 6272631650169745866760) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056437) (lf 1098971778305130538) (lf 2056437) (lf 2056437))) (node (node (lf 10671497359) (lf 711652308303462424) (lf 10671497359) (lf 10671497359)) (node (lf 105015642841239) (lf 116010825875464) (lf 105015642841239) (lf 105015642841239)) (node (lf 1892547) (lf 765699906978791436) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 7010564478907416199204) (lf 3359031) (lf 3359031))) (node (node (lf 10268893319) (lf 9371702681051725103134) (lf 10268893319) (lf 10268893319)) (node (lf 8412670172895966150788) (lf 17181597856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052579048063144) (lf 1062950676525318156) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473791) (lf 140749837778986) (lf 3473791) (lf 3473791))) (node (node (lf 3020234789) (lf 8855337967672552390696) (lf 3020234789) (lf 3020234789)) (node (lf 131405666967695) (lf 127557510299752) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191877809) (lf 6493992585651732906004) (lf 132507191877809) (lf 132507191877809)) (node (lf 136350381572140) (lf 1099008063799459948) (lf 136350381572140) (lf 136350381572140))))) (node (node (node (node (lf 1138821) (lf 123158389325888) (lf 1153055660864077932) (lf 1138821)) (node (lf 22542605918217) (lf 1080973869248479276) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388905489) (lf 1099008065611399276) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 8707664924895688933396) (lf 2007157) (lf 2007157))) (node (node (lf 110511187370117) (lf 8264898028930557345808) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583311) (lf 1144046255204073536) (lf 16040583311) (lf 16040583311)) (node (lf 991257) (lf 8707664918298619166728) (lf 991257) (lf 991257)) (node (lf 17249067249) (lf 127555698163816) (lf 17249067249) (lf 17249067249))) (node (node (lf 10035389090457605734408) (lf 1080947480969183256) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1414197357364723738) (lf 1004407179904008204) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 15906709733) (lf 8560027917512914272268) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 8707800041680603316260) (lf 3391821) (lf 3391821))) (node (node (lf 1269907) (lf 1116979577060065310) (lf 1269907) (lf 1269907)) (node (lf 128107132035209) (lf 1099000915631702052) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722466349) (lf 1153051256375050252) (lf 62129722466349) (lf 62129722466349)) (node (lf 819744752580083736) (lf 1044936280431722544) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 1409359877) (lf 1144026466477916236) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 1080987063388209196) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858284177) (lf 7231754255613330292744) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114783975) (lf 1153051256911921172) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403029131) (lf 918813493921579024) (lf 10403029131) (lf 10403029131)) (node (lf 11879653521) (lf 8265096220299510841420) (lf 11879653521) (lf 11879653521)) (node (lf 1663131) (lf 8781695088973470040072) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 6272640672762163413028) (lf 3211529) (lf 3211529))) (node (node (lf 114910844559497) (lf 7527172385566955733016) (lf 114910844559497) (lf 114910844559497)) (node (lf 139650796011678) (lf 1004399483859370004) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638257863) (lf 828755799320117260) (lf 15638257863) (lf 15638257863)) (node (lf 3162467) (lf 6567833615037838524454) (lf 3162467) (lf 3162467))) (node (node (lf 1288063580369010702) (lf 8265096195010743402526) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 59928820162629) (lf 1062965521945559082) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 6494019603950962294798) (lf 16175194343) (lf 16175194343)) (node (lf 107212987269150) (lf 8781713125362212110384) (lf 107212987269150) (lf 107212987269150)))) (node (node (node (lf 11074183301) (lf 1117024659922944112) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8855392018564662329398) (lf 1400875) (lf 1400875)) (node (lf 8855378520966094717072) (lf 9002677715489687502856) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153058410315186360) (lf 792724804620124198) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13758472331) (lf 8265069165716397735952) (lf 13758472331) (lf 13758472331)) (node (lf 169328146415636) (lf 9372062998708729348180) (lf 169328146415636) (lf 169328146415636)) (node (lf 1153045214564843680) (lf 6051198665889813790732) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408159) (lf 1153014974101405732) (lf 3408159) (lf 3408159))) (node (node (lf 5704425491) (lf 9150666008041444212760) (lf 5704425491) (lf 5704425491)) (node (lf 117111747322053) (lf 116010423418930) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789404873) (lf 9002803818478277361676) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506545) (lf 7674638261661448142890) (lf 3506545) (lf 3506545))) (node (node (lf 15100813457) (lf 1144006672784916520) (lf 15100813457) (lf 15100813457)) (node (lf 1062963875027697804) (lf 140751649767472) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129722695761) (lf 765699907515662356) (lf 62129722695761) (lf 62129722695761)) (node (lf 1144003926154002462) (lf 936853188446388286) (lf 1144003926154002462) (lf 1144003926154002462)))) (node (node (node (lf 13745036271623) (lf 9150269686876188377104) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879669903) (lf 1080976068271767616) (lf 11879669903) (lf 11879669903)) (node (lf 1827015) (lf 8707601867903835865096) (lf 1827015) (lf 1827015)) (node (lf 2105581) (lf 855780696961564720) (lf 2105581) (lf 2105581))) (node (node (lf 113810124955787) (lf 7822131139562495524888) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651925142) (lf 140751649439752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 855771899526365196) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 855785095276511268) (lf 3522871) (lf 3522871))) (node (node (lf 10671546503) (lf 927828389891768350) (lf 10671546503) (lf 10671546503)) (node (lf 15503843527) (lf 1004396186398179364) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052578913616040) (lf 8707718963693170966540) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 878285499884830736) (lf 1153029268155433002) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 1026913085091496068) (lf 8855446054063609479208) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125297806) (lf 134155385372788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347121) (lf 8560027921910960783380) (lf 141303419347121) (lf 141303419347121)) (node (lf 1008906383028650038) (lf 8707800055974254477374) (lf 1008906383028650038) (lf 1008906383028650038))))) (node (node (node (node (lf 1138823) (lf 136352529055808) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 1008918473160097836) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192777) (lf 140753462091886) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905641320661) (lf 1062950677062189076) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 110512261243017) (lf 927820693310373904) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731336846) (lf 8265060189303468556360) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1007691) (lf 1044936277747367944) (lf 1007691) (lf 1007691)) (node (lf 141304358904033) (lf 1044939577892864062) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 97316511015049) (lf 7822239225953552613400) (lf 97316511015049) (lf 97316511015049)) (node (lf 8523358271) (lf 1062972117002059788) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 1153011673955860492) (lf 16443613413) (lf 16443613413)) (node (lf 3457359) (lf 8781695104366632828964) (lf 3457359) (lf 3457359))) (node (node (lf 1319067) (lf 8265042151815214858270) (lf 1319067) (lf 1319067)) (node (lf 1044949476249747592) (lf 1004399485067329574) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726093) (lf 1153002877996924942) (lf 15906726093) (lf 15906726093)) (node (lf 918823944382414872) (lf 140749837828144) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 2483134469) (lf 1008922877850550356) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 1144050653250650156) (lf 101716168319113) (lf 101716168319113)) (node (lf 123709085556937) (lf 8781280757807751200776) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 792723705108496420) (lf 2039929) (lf 2039929))) (node (node (lf 11476787339) (lf 1080943082922835984) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 9371954907919625748556) (lf 1466419) (lf 1466419)) (node (lf 6510321741) (lf 1153055654153191432) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 9002758795676143108132) (lf 3195149) (lf 3195149))) (node (node (lf 7674638247921714299016) (lf 7822338305145354944536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 175926223028272) (lf 950367283447365652) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781927) (lf 8560054939110678544396) (lf 16577781927) (lf 16577781927)) (node (lf 3211625) (lf 1044936279760633894) (lf 3211625) (lf 3211625))) (node (node (lf 8191210140627843104918) (lf 8855446048566051340318) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100344827939109294114947140) (lf 140752455024682) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485263) (lf 7231916388498450808846) (lf 140203773485263) (lf 140203773485263)) (node (lf 107212987432990) (lf 1153055656837546032) (lf 107212987432990) (lf 107212987432990)))) (node (node (node (lf 1006706695) (lf 1144050655733727352) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 9150666024534118629430) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 765699906710355976) (lf 1745107) (lf 1745107)) (node (lf 2089211) (lf 1098969579281874982) (lf 2089211) (lf 2089211))) (node (node (lf 918813498284261508) (lf 9150539902853831098384) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015777091763) (lf 116009215262728) (lf 105015777091763) (lf 105015777091763)) (node (lf 106994141370981130044981282) (lf 828743704692031500) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 7231916400593078714404) (lf 3178789) (lf 3178789))) (node (node (lf 14295408787) (lf 756691603112132638) (lf 14295408787) (lf 14295408787)) (node (lf 117111478853765) (lf 122608298491966) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789388489) (lf 7231925394598193938444) (lf 132506789388489) (lf 132506789388489)) (node (lf 3449251) (lf 9002803834970951778346) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 900812289283194920) (lf 319523) (lf 319523)) (node (lf 1504262754050629706) (lf 950363986925699122) (lf 1504262754050629706) (lf 1504262754050629706)) (node (lf 13577312605488242360368) (lf 855771900063236116) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 107213658521640) (lf 1062957276547874884) (lf 107213658521640) (lf 107213658521640)))) (node (node (node (lf 40134926082057) (lf 711647910256951312) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468647) (lf 1008919572671742016) (lf 16040468647) (lf 16040468647)) (node (lf 1630359) (lf 6494019600652427411464) (lf 1630359) (lf 1630359)) (node (lf 210015244730478) (lf 1062946279820984368) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 7600770206283894702214) (lf 756688303235072024) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107875993) (lf 116009215295500) (lf 101717107875993) (lf 101717107875993)) (node (lf 8929278100447367282850) (lf 1062937482385784844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 1071957877390688292) (lf 3375425) (lf 3375425))) (node (node (lf 101715631349911) (lf 1116979577059901470) (lf 101715631349911) (lf 101715631349911)) (node (lf 57729796874309) (lf 1004400584444756004) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 8707745985290935238668) (lf 7449960491) (lf 7449960491)) (node (lf 107212047908880) (lf 8781713122063677227050) (lf 107212047908880) (lf 107212047908880))) (node (node (lf 10846928731713944436742) (lf 927841584031383596) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535523156041) (lf 140752455188542) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789224625) (lf 6494019607249497178132) (lf 132506789224625) (lf 132506789224625)) (node (lf 1116992774085738550) (lf 1153052359242137662) (lf 1116992774085738550) (lf 1116992774085738550))))) (node (node (node (node (lf 1204363) (lf 1008916280780783688) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 954876376337989676) (lf 57727649128457) (lf 57727649128457)) (node (lf 101553901283135817486237712) (lf 5460866824533992112136) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443547861) (lf 9002866873271107174420) (lf 16443547861) (lf 16443547861))) (node (node (lf 7379454317793297612932) (lf 1116971880478507024) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055115281) (lf 9150512912042392404040) (lf 26941055115281) (lf 26941055115281)) (node (lf 1827027) (lf 7674728314962298044424) (lf 1827027) (lf 1827027)) (node (lf 141303956250849) (lf 1062957274937262148) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 114910844559503) (lf 900803493190172696) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228309023) (lf 140752454778892) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 828753600296828940) (lf 16443547813) (lf 16443547813)) (node (lf 3342673) (lf 9003074047650059616292) (lf 3342673) (lf 3342673))) (node (node (lf 10805747853) (lf 7822338308443889827870) (lf 10805747853) (lf 10805747853)) (node (lf 13893214411) (lf 140752454991910) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 855771899660582926) (lf 1957999) (lf 1957999)) (node (lf 1008895936929988632) (lf 8707746005082144538672) (lf 1008895936929988632) (lf 1008895936929988632)))) (node (node (node (lf 4630814725) (lf 1117009268907638868) (lf 4630814725) (lf 4630814725)) (node (lf 128105521225897) (lf 1080963973643763766) (lf 128105521225897) (lf 128105521225897)) (node (lf 123709085556881) (lf 6493893499862860808200) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456441) (lf 882795697656070180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7453250302387237781643) (lf 7822320286348798918672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100067571941522) (lf 9371900865823608832078) (lf 100067571941522) (lf 100067571941522)) (node (lf 2089183) (lf 6124958620587021942796) (lf 2089183) (lf 2089183)) (node (lf 3293455) (lf 828755800930730020) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 8855364980474223640600) (lf 1204243) (lf 1204243)) (node (lf 1614019) (lf 116009483894820) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 1153014972490792972) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195245) (lf 8707800042780114944038) (lf 3195245) (lf 3195245))) (node (node (lf 10805829785) (lf 9372026940224896368670) (lf 10805829785) (lf 10805829785)) (node (lf 114912724082829) (lf 950367285326413872) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718415) (lf 140749837549582) (lf 17114718415) (lf 17114718415)) (node (lf 954852741804097566) (lf 140749837844530) (lf 954852741804097566) (lf 954852741804097566)))) (node (node (node (lf 10134560903) (lf 684626311150501904) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 927851479636181056) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 936836692550746120) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816747) (lf 101166479573034) (lf 17114816747) (lf 17114816747))) (node (node (lf 87420906365067) (lf 9372026932528314974224) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015777091751) (lf 1004393985495842824) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876163) (lf 8707529812508821061644) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 8781442902787499622436) (lf 3309863) (lf 3309863))) (node (node (lf 14295408773) (lf 7822176178857304195102) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172896167502018) (lf 129756533358700) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803241) (lf 855785093665898508) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359103) (lf 1153019372550635562) (lf 3359103) (lf 3359103))) (node (node (lf 1368227) (lf 1080956277062369320) (lf 1368227) (lf 1368227)) (node (lf 114912858300615) (lf 140751649783858) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107185) (lf 1098966279941685268) (lf 132507192107185) (lf 132507192107185)) (node (lf 112155286667299) (lf 1098992670636671056) (lf 112155286667299) (lf 112155286667299)))) (node (node (node (lf 79791760605869320014209030) (lf 8855148803294062952464) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819194023) (lf 1008922871206674496) (lf 12819194023) (lf 12819194023)) (node (lf 696393) (lf 1153014972222357512) (lf 696393) (lf 696393)) (node (lf 141304358985975) (lf 101167016443954) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 44531361898509) (lf 7822176175558769311768) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717040758936) (lf 950352989259120652) (lf 101717040758936) (lf 101717040758936)) (node (lf 7047258181) (lf 6125057699778824273932) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 8560145024297365651492) (lf 3506497) (lf 3506497))) (node (node (lf 101715631349897) (lf 9150404802561591132190) (lf 101715631349897) (lf 101715631349897)) (node (lf 128106595147973) (lf 1004407181514620964) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 8560226075896518934540) (lf 15906726059) (lf 15906726059)) (node (lf 1080971122617221136) (lf 1153055656434892842) (lf 1080971122617221136) (lf 1080971122617221136))) (node (node (lf 10847144912192639614982) (lf 1144014369366392876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750412361) (lf 140751649931332) (lf 53331750412361) (lf 53331750412361)) (node (lf 8892402629997261095088) (lf 828759098391920660) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 109964249595968) (lf 9003074065242245660740) (lf 109964249595968) (lf 109964249595968)))))) (node (node (node (node (node (lf 90119) (lf 116559171977280) (lf 1153055658985029712) (lf 90119)) (node (lf 8486322021408760414342) (lf 927851479636181036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434513) (lf 1062977070374420584) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 1153018271562596372) (lf 16577880243) (lf 16577880243))) (node (node (lf 110512261111943) (lf 7527028265980833103888) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419471) (lf 1117015860944044096) (lf 16040419471) (lf 16040419471)) (node (lf 794649) (lf 8781442887394336833544) (lf 794649) (lf 794649)) (node (lf 9445881518900173848766) (lf 140749435043890) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 44531361882121) (lf 918817891967926296) (lf 44531361882121) (lf 44531361882121)) (node (lf 136351858360472) (lf 116010825908236) (lf 136351858360472) (lf 136351858360472)) (node (lf 7852564549) (lf 7010501415318493364236) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 8707745998485074772004) (lf 3227973) (lf 3227973))) (node (node (lf 828750302635262088) (lf 954849988058808350) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 128107132035269) (lf 1062972118612672548) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 1153049057351761932) (lf 15772246187) (lf 15772246187)) (node (lf 734173610880778264) (lf 9002812845468741419056) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 7158066364012550996100) (lf 1008918479804039244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222823) (lf 1080980466318344236) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912858316945) (lf 6493884492663606050824) (lf 114912858316945) (lf 114912858316945)) (node (lf 16712130743) (lf 1153035863748902932) (lf 16712130743) (lf 16712130743))) (node (node (lf 2885787659) (lf 9150404794865009737744) (lf 2885787659) (lf 2885787659)) (node (lf 35737416572945) (lf 9372062992111659581512) (lf 35737416572945) (lf 35737416572945)) (node (lf 2056403) (lf 8781587002582412951560) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 140753327358060) (lf 3252619) (lf 3252619))) (node (node (lf 114910844559501) (lf 1080947480969347096) (lf 114910844559501) (lf 114910844559501)) (node (lf 17114325175) (lf 1004392886789505044) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 1153012773467504652) (lf 7449927719) (lf 7449927719)) (node (lf 3490145) (lf 828755801064947750) (lf 3490145) (lf 3490145))) (node (node (lf 1302559) (lf 8855364983772758523934) (lf 1302559) (lf 1302559)) (node (lf 15772246155) (lf 950373881993625642) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735787) (lf 7010501416418004992014) (lf 140203907735787) (lf 140203907735787)) (node (lf 1144003925751349272) (lf 8707908134668730171440) (lf 1144003925751349272) (lf 1144003925751349272)))) (node (node (node (lf 10000375941) (lf 1117015865977405536) (lf 10000375941) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 7822347328837284118582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132506252353681) (lf 6567707497755597504520) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153058410315284712) (lf 1098968479770247204) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 81000834017446539126980612) (lf 8265060158517142978576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852154917) (lf 9371954912317672259668) (lf 7852154917) (lf 7852154917)) (node (lf 140752589668560) (lf 9002650696090946486284) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522833) (lf 8707628904894762926116) (lf 3522833) (lf 3522833))) (node (node (lf 7748434236364146507923) (lf 9371900836136794882072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681079912863791333380) (lf 122606956314666) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 8560081960708442816524) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375473) (lf 828759099868315690) (lf 3375473) (lf 3375473))) (node (node (lf 123705863954577) (lf 1008898681950535720) (lf 123705863954577) (lf 123705863954577)) (node (lf 130305886822541) (lf 1062965522348212272) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946225) (lf 1153051256509267982) (lf 62129856946225) (lf 62129856946225)) (node (lf 1080971123556745246) (lf 9003074055346641010738) (lf 1080971123556745246) (lf 1080971123556745246)))) (node (node (node (lf 11208417415) (lf 7600743184681767469072) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 1144024264971190336) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728711) (lf 6567779555349635563528) (lf 1728711) (lf 1728711)) (node (lf 2056429) (lf 140748898172970) (lf 2056429) (lf 2056429))) (node (node (lf 113810124972175) (lf 7379409281792660979736) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322675) (lf 950373879711924232) (lf 135802505322675) (lf 135802505322675)) (node (lf 1892515) (lf 792721504743063564) (lf 1892515) (lf 1892515)) (node (lf 3408183) (lf 8560090981101837107236) (lf 3408183) (lf 3408183))) (node (node (lf 12282175639) (lf 819741997224263710) (lf 12282175639) (lf 12282175639)) (node (lf 13893181639) (lf 17181696160) (lf 13893181639) (lf 13893181639)) (node (lf 8855486620552901755048) (lf 1071957875780075532) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506559) (lf 8707718980185845383210) (lf 3506559) (lf 3506559))) (node (node (lf 88255274378863047984037892) (lf 7822338313941447966760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405532717255) (lf 129756533555308) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419347177) (lf 828752501322055700) (lf 141303419347177) (lf 141303419347177)) (node (lf 139648916504620) (lf 140753327554668) (lf 139648916504620) (lf 139648916504620))))) (node (node (node (node (lf 1204357) (lf 131952334995520) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 1117002666804314156) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192781) (lf 1099008066416705644) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131123) (lf 1153019371074240532) (lf 8121131123) (lf 8121131123))) (node (node (lf 92919001391241) (lf 8855193839290336739344) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780697633505422) (lf 1144050653250650176) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 761931) (lf 9002812823478508863496) (lf 761931) (lf 761931)) (node (lf 17249067233) (lf 129754721419372) (lf 17249067233) (lf 17249067233))) (node (node (lf 79724190736521) (lf 1116976278525018136) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 950367282910494732) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 8707601870102859120652) (lf 16443580645) (lf 16443580645)) (node (lf 3490125) (lf 8781587017975575740452) (lf 3490125) (lf 3490125))) (node (node (lf 1269899) (lf 1144001175226941470) (lf 1269899) (lf 1269899)) (node (lf 1044949476249747652) (lf 140751649669156) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429734148749317144652) (lf 9003083041655174840332) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 89620398735384) (lf 1062950678941237296) (lf 89620398735384) (lf 89620398735384)))) (node (node (node (lf 2483101701) (lf 1144026468625399884) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222821) (lf 1144037459110920236) (lf 101716705222821) (lf 101716705222821)) (node (lf 132506252353743) (lf 7674476113383164837896) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783927) (lf 1153055654958497812) (lf 17114783927) (lf 17114783927))) (node (node (lf 11476770955) (lf 927820693310537744) (lf 11476770955) (lf 11476770955)) (node (lf 16174686377) (lf 9150539935839179931724) (lf 16174686377) (lf 16174686377)) (node (lf 2056347) (lf 8781713103371979554824) (lf 2056347) (lf 2056347)) (node (lf 3293449) (lf 6567788577942053109796) (lf 3293449) (lf 3293449))) (node (node (lf 114910844690577) (lf 7600959361861928157208) (lf 114910844690577) (lf 114910844690577)) (node (lf 175926223028272) (lf 116010825973780) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257831) (lf 7010528436916257636364) (lf 15638257831) (lf 15638257831)) (node (lf 3195235) (lf 828759099599880230) (lf 3195235) (lf 3195235))) (node (node (lf 157234323775502) (lf 8855392005370522796062) (lf 157234323775502) (lf 157234323775502)) (node (lf 44535388872717) (lf 1062972119015325738) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735759) (lf 828755799454334990) (lf 140203907735759) (lf 140203907735759)) (node (lf 819744752982736926) (lf 9003074054247129382960) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 13221666949) (lf 1117024662070427760) (lf 13221666949) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 9371900852629469298742) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8855446076609906966672) (lf 1153002877594271752) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1153058410180968632) (lf 801732003874881574) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 9731940485) (lf 8855364976076177129488) (lf 9731940485) (lf 9731940485)) (node (lf 169332575715364) (lf 9150666047623862812768) (lf 169332575715364) (lf 169332575715364)) (node (lf 1153045214564843680) (lf 6124985642184786214924) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473695) (lf 6567833613938326896676) (lf 3473695) (lf 3473695))) (node (node (lf 5704458261) (lf 9372026936926361485336) (lf 5704458261) (lf 5704458261)) (node (lf 125907840344261) (lf 122607493185586) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915945) (lf 1153018271025725452) (lf 136904835915945) (lf 136904835915945)) (node (lf 3252619) (lf 8560081977201117233194) (lf 3252619) (lf 3252619))) (node (node (lf 123705863905425) (lf 819747495453573160) (lf 123705863905425) (lf 123705863905425)) (node (lf 1062962225558880396) (lf 140752455073840) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722695729) (lf 792721505279934484) (lf 62129722695729) (lf 62129722695729)) (node (lf 1144021518340046878) (lf 1062953978012991550) (lf 1144021518340046878) (lf 1144021518340046878)))) (node (node (node (lf 22541666230281) (lf 9371630615761105649680) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040468651) (lf 1117004865827602496) (lf 16040468651) (lf 16040468651)) (node (lf 2023647) (lf 9002749773083725561864) (lf 2023647) (lf 2023647)) (node (lf 2007277) (lf 882802294725836848) (lf 2007277) (lf 2007277))) (node (node (lf 10671480967) (lf 8855148807692109463576) (lf 10671480967) (lf 10671480967)) (node (lf 9076626847213796245654) (lf 140752454746120) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990851) (lf 882793497290637324) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 936849888569327652) (lf 3359035) (lf 3359035))) (node (node (lf 12282224791) (lf 954849988058644510) (lf 12282224791) (lf 12282224791)) (node (lf 15503777927) (lf 950356289404665892) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 9002866868873060663308) (lf 1925227) (lf 1925227)) (node (lf 878288798419763216) (lf 8707800044979138199594) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 1026913085091496068) (lf 9371954888128416448552) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125265038) (lf 17181597880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 8707601874500905631764) (lf 132507057660081) (lf 132507057660081)) (node (lf 1008913531129298998) (lf 8781587032269226901566) (lf 1008913531129298998) (lf 1008913531129298998))))) (node (node (node (node (lf 1204359) (lf 139651063988288) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 1080976068271767596) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750363153) (lf 140753864646772) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662549) (lf 1098979474081218580) (lf 16443662549) (lf 16443662549))) (node (node (lf 6198790635083801870468) (lf 954842291477250064) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176328683662) (lf 8855355999663247949896) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 614427) (lf 1062950676256882696) (lf 614427) (lf 614427)) (node (lf 17249018097) (lf 1062953976402378814) (lf 17249018097) (lf 17249018097))) (node (node (lf 114908697059465) (lf 8264961083723387158552) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738356211743) (lf 1098994316951322636) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676933) (lf 6272640659568023879692) (lf 15906676933) (lf 15906676933)) (node (lf 3539279) (lf 9003056033251550101540) (lf 3539279) (lf 3539279))) (node (node (lf 10403094669) (lf 8855337962174994251806) (lf 10403094669) (lf 10403094669)) (node (lf 1044949476249731208) (lf 1044957720237375526) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175177957) (lf 738678309348737038) (lf 16175177957) (lf 16175177957)) (node (lf 918841536568459288) (lf 8707718983484380266544) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 4630618117) (lf 1080980469741125716) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160357) (lf 900819985864589366) (lf 128105521160357) (lf 128105521160357)) (node (lf 132505178579145) (lf 9002641686692668473352) (lf 132505178579145) (lf 132505178579145)) (node (lf 206716307144808) (lf 801730904363253796) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 13624270987) (lf 1116971880478670864) (lf 13624270987) (lf 13624270987)) (node (lf 450611) (lf 9372026965513663807564) (lf 450611) (lf 450611)) (node (lf 6241820749) (lf 5460875833932270125068) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 1153012775078117412) (lf 3244301) (lf 3244301))) (node (node (lf 7674638256168252850316) (lf 8855355973274968883224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 175926223028272) (lf 1062965520469164052) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 8707628891700623392780) (lf 15503777959) (lf 15503777959)) (node (lf 3309929) (lf 1062950678270148646) (lf 3309929) (lf 3309929))) (node (node (lf 8191210140627843104910) (lf 9150593953745941037086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 100344827939109294114947084) (lf 950357389721616432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 7674638246268285353998) (lf 17114718443) (lf 17114718443)) (node (lf 900809546275553310) (lf 855785096216035378) (lf 900809546275553310) (lf 900809546275553310)))) (node (node (node (lf 2617319431) (lf 1144050657881211000) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 9372026953419035902006) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728707) (lf 792721504474628104) (lf 1728707) (lf 1728707)) (node (lf 2056435) (lf 140748629737510) (lf 2056435) (lf 2056435))) (node (node (lf 1171471) (lf 9371900831738748370960) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 122606285029384) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 7010429357724455305228) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 7674638258362913259556) (lf 3162407) (lf 3162407))) (node (node (lf 10268876933) (lf 7379454321087469649950) (lf 10268876933) (lf 10268876933)) (node (lf 125908377247941) (lf 116011631378500) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899561) (lf 8560090967907697573900) (lf 136904835899561) (lf 136904835899561)) (node (lf 3187075) (lf 1153018273038991402) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 927833887450071080) (lf 352291) (lf 352291)) (node (lf 1504246261309063182) (lf 950367285460631602) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 13577312604388730732592) (lf 1044923084413141012) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 1008898686447255592) (lf 140750643200068) (lf 1008898686447255592) (lf 1008898686447255592)))) (node (node (node (lf 79791760533807327459983364) (lf 7600770206279531741200) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819243151) (lf 1080977167783411776) (lf 12819243151) (lf 12819243151)) (node (lf 2023575) (lf 828755799051681800) (lf 2023575) (lf 2023575)) (node (lf 210015244730430) (lf 1071953479075741744) (lf 210015244730430) (lf 210015244730430))) (node (node (lf 1187857) (lf 756688304577249304) (lf 1187857) (lf 1187857)) (node (lf 136901614297257) (lf 122606285062156) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876069) (lf 1071944681640542220) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 1098979475154960420) (lf 3408193) (lf 3408193))) (node (node (lf 101715094462601) (lf 1144001175226777630) (lf 101715094462601) (lf 101715094462601)) (node (lf 44535120437257) (lf 116010826104868) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 8781532961585907662860) (lf 16040960235) (lf 16040960235)) (node (lf 900827137522073616) (lf 9003074050948594499626) (lf 900827137522073616) (lf 900827137522073616))) (node (node (lf 10847144912192706764834) (lf 954863182198259756) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 53331750412365) (lf 950373883738456132) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419117745) (lf 8707628896098669903892) (lf 141303419117745) (lf 141303419117745)) (node (lf 1144014371850010678) (lf 1153055657777070142) (lf 1144014371850010678) (lf 1144014371850010678))))) (node (node (node (node (lf 1335435) (lf 1080973874818842696) (lf 1335435) (lf 1335435)) (node (lf 97318121824421) (lf 1008919572671741996) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901350691461298487312) (lf 720652915320127496) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1117027414004498644) (lf 1153025968144105492) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7379454317793767399558) (lf 1143993478645383184) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62125695672361) (lf 9371873840927309676616) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827019) (lf 8707745983091911983112) (lf 1827019) (lf 1827019)) (node (lf 1157564758855909600) (lf 140751448309840) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 88520417976457) (lf 918817891968090136) (lf 88520417976457) (lf 88520417976457)) (node (lf 8523341879) (lf 950349690858405902) (lf 8523341879) (lf 8523341879)) (node (lf 15369543845) (lf 8560036924712169029644) (lf 15369543845) (lf 15369543845)) (node (lf 3391835) (lf 1153051257985663012) (lf 3391835) (lf 3391835))) (node (node (lf 1319061) (lf 8265060166213724373022) (lf 1319061) (lf 1319061)) (node (lf 15772262603) (lf 950356289807319082) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574799) (lf 1062937482520002574) (lf 69826572574799) (lf 69826572574799)) (node (lf 1008913529116033048) (lf 8781532981377116962864) (lf 1008913529116033048) (lf 1008913529116033048)))) (node (node (node (lf 9463472261) (lf 1144030864524427348) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289417) (lf 1144014369366474806) (lf 128104984289417) (lf 128104984289417)) (node (lf 132505178579089) (lf 7674485120582419595272) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303956283625) (lf 936838893184614436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1155085) (lf 8265042144118633463824) (lf 1155085) (lf 1155085)) (node (lf 133053122240674) (lf 8855446074954330406990) (lf 133053122240674) (lf 133053122240674)) (node (lf 1826975) (lf 6493893502061884063756) (lf 1826975) (lf 1826975)) (node (lf 3326223) (lf 7010528450110397169700) (lf 3326223) (lf 3326223))) (node (node (lf 3422724115) (lf 9371873814539030609944) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 122606553661476) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 6567833600744187363340) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244397) (lf 1153035864956862502) (lf 3244397) (lf 3244397))) (node (node (lf 10805829777) (lf 9372062969021915398174) (lf 10805829777) (lf 10805829777)) (node (lf 130305886871749) (lf 1004410480854859824) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762366017742) (lf 8707745986390446866446) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 954870333990141982) (lf 9002866889763781591090) (lf 954870333990141982) (lf 954870333990141982)))) (node (node (node (lf 11208302727) (lf 6715299469142098378768) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 954873077803057216) (lf 59926403964941) (lf 59926403964941)) (node (lf 134154714497220) (lf 1044923083607834632) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249034485) (lf 882798996190953514) (lf 17249034485) (lf 17249034485))) (node (node (lf 9731956875) (lf 9372062961325334003728) (lf 9731956875) (lf 9731956875)) (node (lf 105015777091735) (lf 950352988990685192) (lf 105015777091735) (lf 105015777091735)) (node (lf 1876131) (lf 1153002877862707212) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 9002803831672416895012) (lf 3326247) (lf 3326247))) (node (node (lf 954846693886673028) (lf 8264898036627138740254) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7822338331541218279556) (lf 129757338665068) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789159081) (lf 882806691430170636) (lf 132506789159081) (lf 132506789159081)) (node (lf 3383707) (lf 882806693443436586) (lf 3383707) (lf 3383707))) (node (node (lf 1400995) (lf 1116985074618204200) (lf 1400995) (lf 1400995)) (node (lf 131405666967755) (lf 140752455090226) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419363561) (lf 140748226986004) (lf 141303419363561) (lf 141303419363561)) (node (lf 112161125400620) (lf 140751448506448) (lf 112161125400620) (lf 112161125400620)))) (node (node (node (lf 79791760605869320014209028) (lf 9150296708473952649232) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11476983951) (lf 1080980466318344256) (lf 11476983951) (lf 11476983951)) (node (lf 991317) (lf 6567833598545164107784) (lf 991317) (lf 991317)) (node (lf 140204578889919) (lf 855781796473192498) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 26939175854089) (lf 9150341748868272947224) (lf 26939175854089) (lf 26939175854089)) (node (lf 136351858475176) (lf 1004396184787566604) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258149) (lf 6272631652368769122316) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 8707718976887310499876) (lf 3522881) (lf 3522881))) (node (node (lf 720660063086346376) (lf 9371765731446508404766) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 110514274869385) (lf 950367284521107492) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 8707800028486463782924) (lf 16846282987) (lf 16846282987)) (node (lf 1116982327450206224) (lf 828760199782613040) (lf 1116982327450206224) (lf 1116982327450206224))) (node (node (lf 12282306727) (lf 116553870213164) (lf 12282306727) (lf 12282306727)) (node (lf 62127843434569) (lf 1062965524495695952) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445818464106941382832) (lf 7674638249566820237332) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 112161125400640) (lf 1153051260133146692) (lf 112161125400640) (lf 112161125400640)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116561319460928) (lf 1153051262549065832) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 954873077803057196) (lf 1384489) (lf 1384489)) (node (lf 53331750395977) (lf 140753059438696) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 828760197903564820) (lf 16846315699) (lf 16846315699))) (node (node (lf 84122371432581) (lf 7600815242275805528080) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819161231) (lf 1144037459110920256) (lf 12819161231) (lf 12819161231)) (node (lf 991305) (lf 1153018270757289992) (lf 991305) (lf 991305)) (node (lf 9408965512754617893054) (lf 104465953980478) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 44533509398537) (lf 927825091356885016) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228276267) (lf 122607895674892) (lf 4228276267) (lf 4228276267)) (node (lf 7852564517) (lf 7231862344203410636812) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 1153029267752779812) (lf 3293509) (lf 3293509))) (node (node (lf 253979) (lf 1008893184392560670) (lf 253979) (lf 253979)) (node (lf 114912455598217) (lf 1071972720797663268) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 8781713105571002810380) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 878288798956634136) (lf 1153019372953288752) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 1089541) (lf 1080976073842098252) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 1117009263874179116) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085573321) (lf 6567671468958578475016) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783987) (lf 1153049057888632852) (lf 17114783987) (lf 17114783987))) (node (node (lf 2885804043) (lf 9371765723749927010320) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446953) (lf 8265069198701746569292) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728667) (lf 9002947931467330224136) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 140753461575790) (lf 3326211) (lf 3326211))) (node (node (lf 97317584773257) (lf 1116976278525181976) (lf 97317584773257) (lf 97317584773257)) (node (lf 140200551833759) (lf 950352989795991572) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040927463) (lf 6494019602851450667020) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 8707628905994274553894) (lf 3514795) (lf 3514795))) (node (node (lf 157232243359758) (lf 9150512888952648220702) (lf 157232243359758) (lf 157232243359758)) (node (lf 8634004080183119200394) (lf 1004417077522071594) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 8707601871202370748430) (lf 16175194347) (lf 16175194347)) (node (lf 1144021517937393688) (lf 9003056039848619868208) (lf 1144021517937393688) (lf 1144021517937393688)))) (node (node (node (lf 11074117765) (lf 1144037461594194016) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123400) (lf 8855364996966898057270) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8855446076609906966728) (lf 7674512142180183867400) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1153058410315284664) (lf 140748495519780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9887797121270128132100) (lf 8855355968876922372112) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852154901) (lf 9150666041026793046100) (lf 7852154901) (lf 7852154901)) (node (lf 123709957996704) (lf 1152999579327774732) (lf 123709957996704) (lf 123709957996704)) (node (lf 3408153) (lf 8781415881189735350308) (lf 3408153) (lf 3408153))) (node (node (lf 1677893651) (lf 9150593950447406153752) (lf 1677893651) (lf 1677893651)) (node (lf 97926681115941660810297348) (lf 116010289201200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 8707655913298387664908) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457393) (lf 7010555475006696325162) (lf 3457393) (lf 3457393))) (node (node (lf 10805780625) (lf 1080956277062205480) (lf 10805780625) (lf 10805780625)) (node (lf 1062963875027697860) (lf 1098994319367241776) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856913489) (lf 738678309751390228) (lf 62129856913489) (lf 62129856913489)) (node (lf 1116982328389730334) (lf 1153051258925187122) (lf 1116982328389730334) (lf 1116982328389730334)))) (node (node (node (lf 13356032135) (lf 7822104113566684741648) (lf 13356032135) (lf 13356032135)) (node (lf 11879669927) (lf 954875276826345536) (lf 11879669927) (lf 11879669927)) (node (lf 2023635) (lf 7010501413119470108680) (lf 2023635) (lf 2023635)) (node (lf 17248985325) (lf 801737501433020464) (lf 17248985325) (lf 17248985325))) (node (node (lf 13892722831) (lf 7526983234382605828120) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 1004417075240370184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 801728703997820940) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 8707664933691781955620) (lf 3424567) (lf 3424567))) (node (node (lf 10671546515) (lf 900806791724892190) (lf 10671546515) (lf 10671546515)) (node (lf 15503794375) (lf 1004393987374891044) (lf 15503794375) (lf 15503794375)) (node (lf 9150634525732254580904) (lf 1098979473544347660) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539327) (lf 1153025969620500522) (lf 3539327) (lf 3539327))) (node (node (lf 92370051022980) (lf 8855364989270316662824) (lf 92370051022980) (lf 92370051022980)) (node (lf 8781650092566125297862) (lf 129757338861676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856689) (lf 7010501419716539875348) (lf 132507057856689) (lf 132507057856689)) (node (lf 139651063988268) (lf 140753461772398) (lf 139651063988268) (lf 139651063988268))))) (node (node (node (node (lf 1335429) (lf 131954482479168) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 1144024264971190316) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395921) (lf 140753327775852) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121131093) (lf 855785094202769428) (lf 8121131093) (lf 8121131093))) (node (node (lf 110511187435657) (lf 900799095143497744) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176731369638) (lf 7600977402648716738632) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1007709) (lf 855785093397463048) (lf 1007709) (lf 1007709)) (node (lf 141304358969585) (lf 134152767930484) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 97316511015053) (lf 1143997876691894296) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362592311) (lf 950373879980359692) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 8781388846397831544844) (lf 15638241477) (lf 15638241477)) (node (lf 3539277) (lf 1153035864822644772) (lf 3539277) (lf 3539277))) (node (node (lf 10671579283) (lf 7600959365160463040542) (lf 10671579283) (lf 10671579283)) (node (lf 936859236700815496) (lf 140752454975524) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429734148749317144620) (lf 1153052355886694412) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 107212584779800) (lf 1071957878195994672) (lf 107212584779800) (lf 107212584779800)))) (node (node (node (lf 4630585349) (lf 1144027568137027662) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 1117024657037197356) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085573265) (lf 8559919828922833928200) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577781943) (lf 747687708834709540) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624254603) (lf 954842291477413904) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 9371900864724097204300) (lf 16174686353) (lf 16174686353)) (node (lf 1126021966727823514) (lf 9003074032256896827400) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217))) (node (node (lf 6493974569610265067656) (lf 7822320290746845429784) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 175926223028272) (lf 122607895740436) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 7231889365801174908940) (lf 16040911047) (lf 16040911047)) (node (lf 3309923) (lf 8707655927592038826022) (lf 3309923) (lf 3309923))) (node (node (lf 1288063580369010702) (lf 9150539910550412492830) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 59928820162573) (lf 1098994318964588586) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114734831) (lf 1153014972625010702) (lf 17114734831) (lf 17114734831)) (node (lf 878301993499017246) (lf 1153051258790969392) (lf 878301993499017246) (lf 878301993499017246)))) (node (node (node (lf 13221798021) (lf 1144046257687216240) (lf 13221798021) (lf 13221798021)) (node (lf 15771984011) (lf 8855446061760190873654) (lf 15771984011) (lf 15771984011)) (node (lf 8855446076609906933904) (lf 738678308946083848) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056315) (lf 101166211137574) (lf 2056315) (lf 2056315))) (node (node (lf 13758505101) (lf 8265096187314162008080) (lf 13758505101) (lf 13758505101)) (node (lf 1499191) (lf 9372026976508780085344) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 6272559594774731063308) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 828759099465662500) (lf 3490079) (lf 3490079))) (node (node (lf 10268876947) (lf 9372062965723380514840) (lf 10268876947) (lf 10268876947)) (node (lf 112713432342661) (lf 14161477792) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608430249) (lf 828760197366693900) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375481) (lf 8707655929791062081578) (lf 3375481) (lf 3375481))) (node (node (lf 1008894837821472912) (lf 8264961092519480180776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1062963875027648652) (lf 116010826219570) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 111225344864161882050265136) (lf 801728704534691860) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 92369915838504) (lf 1098982775032021054) (lf 92369915838504) (lf 92369915838504)))) (node (node (node (lf 40133852274697) (lf 6198817656675055681552) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819243175) (lf 1144026463994478656) (lf 12819243175) (lf 12819243175)) (node (lf 1826967) (lf 1153011673687425032) (lf 1826967) (lf 1826967)) (node (lf 140754267570412) (lf 936845490254381104) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 113810124955783) (lf 9150296712871999160344) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653869361651826838) (lf 950340894631034892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 936836692819181580) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 1044936279626416164) (lf 3391803) (lf 3391803))) (node (node (lf 1253401) (lf 1008893184392396830) (lf 1253401) (lf 1253401)) (node (lf 8486430125394151096454) (lf 1004399484933111844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 1153025967607234572) (lf 7449976939) (lf 7449976939)) (node (lf 878301992559493136) (lf 8707908131370195288106) (lf 878301992559493136) (lf 878301992559493136))) (node (node (lf 125355399856260) (lf 900819985864507436) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781650092016033906830) (lf 1062972120357503038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314385) (lf 1153011674492731412) (lf 141303419314385) (lf 141303419314385)) (node (lf 1080963977066709046) (lf 9002947961154144174142) (lf 1080963977066709046) (lf 1080963977066709046))))) (node (node (node (node (lf 1335431) (lf 918844288233209928) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 1117004865827602476) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843385361) (lf 140753864745076) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712114405) (lf 140749837598740) (lf 16712114405) (lf 16712114405))) (node (node (lf 7379382255801213173892) (lf 1008885487811002384) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450033) (lf 8265069196502723313736) (lf 1450033) (lf 1450033)) (node (lf 1007643) (lf 140749837500424) (lf 1007643) (lf 1007643)) (node (lf 17249018081) (lf 1071961175657136190) (lf 17249018081) (lf 17249018081))) (node (node (lf 97317584773263) (lf 8855256894083166552088) (lf 97317584773263) (lf 97317584773263)) (node (lf 69823350956087) (lf 1099000914021089292) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906676901) (lf 6494001588452941152268) (lf 15906676901) (lf 15906676901)) (node (lf 3211601) (lf 1153049058962374692) (lf 3211601) (lf 3211601))) (node (node (lf 1269909) (lf 9150485867354883948574) (lf 1269909) (lf 1269909)) (node (lf 1663051) (lf 1062972118746890278) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 792721504877281294) (lf 16175177933) (lf 16175177933)) (node (lf 927831143637172248) (lf 1153025970023153712) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 2483200005) (lf 1080980471888609364) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 954863182198341686) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724066449) (lf 1152998479547695112) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956300009) (lf 101166076919844) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11476885643) (lf 1143993478645547024) (lf 11476885643) (lf 11476885643)) (node (lf 942131) (lf 9372062994310682837068) (lf 942131) (lf 942131)) (node (lf 1843423) (lf 720654015100207116) (lf 1843423) (lf 1843423)) (node (lf 3211535) (lf 6494019616045590200356) (lf 3211535) (lf 3211535))) (node (node (lf 7674638256168252850312) (lf 9150503878454858579992) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 21475369008) (lf 140751649538068) (lf 21475369008) (lf 21475369008)) (node (lf 9076870068535266164902) (lf 8781415867995595816972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342697) (lf 140749837746214) (lf 3342697) (lf 3342697))) (node (node (lf 8191210140627843072142) (lf 9371954882630858309662) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912724082885) (lf 116010826203184) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452495) (lf 8707655914397899292686) (lf 140203773452495) (lf 140203773452495)) (node (lf 900827138461597726) (lf 1062950679075455026) (lf 900827138461597726) (lf 900827138461597726)))) (node (node (node (lf 2617368583) (lf 5829855753602429288464) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416811) (lf 9372062982216054931510) (lf 59926672416811) (lf 59926672416811)) (node (lf 1990867) (lf 101165808287752) (lf 1990867) (lf 1990867)) (node (lf 2056427) (lf 792727003643379754) (lf 2056427) (lf 2056427))) (node (node (lf 43432789811215) (lf 8855446040869469945872) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107957911) (lf 950349690455752712) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925349) (lf 7231790286609372577804) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 8560081973902582349860) (lf 3211559) (lf 3211559))) (node (node (lf 14295441557) (lf 7527028273677414498334) (lf 14295441557) (lf 14295441557)) (node (lf 117111747289221) (lf 116012436684880) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474212521) (lf 8707664920497642422284) (lf 128108474212521) (lf 128108474212521)) (node (lf 3219847) (lf 828760199379959850) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 954855485616947240) (lf 417827) (lf 417827)) (node (lf 12322920481182758551566) (lf 1062965522482430002) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507192107241) (lf 1062937482922655764) (lf 132507192107241) (lf 132507192107241)) (node (lf 1008913530189774888) (lf 1044949475108126800) (lf 1008913530189774888) (lf 1008913530189774888)))) (node (node (node (lf 79791760605864921497911300) (lf 7822131135164449013776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583345) (lf 1117005965339246656) (lf 16040583345) (lf 16040583345)) (node (lf 1108007568218308758) (lf 7674611221371986198536) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1720444884832075838) (lf 1098975076840013872) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 9346855575561) (lf 7379454317788934766616) (lf 9346855575561) (lf 9346855575561)) (node (lf 136901614297241) (lf 950349690724188172) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315726437) (lf 1098966279404814348) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 140749837729828) (lf 3440961) (lf 3440961))) (node (node (lf 101715631349909) (lf 819741997895434270) (lf 101715631349909) (lf 101715631349909)) (node (lf 57729259970569) (lf 122607895871524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 9002893890470824935436) (lf 16846266603) (lf 16846266603)) (node (lf 918841536031588368) (lf 1153051258388316202) (lf 918841536031588368) (lf 918841536031588368))) (node (node (lf 10847144904496058220550) (lf 1008906378532012076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843434573) (lf 1062965523690389572) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014928) (lf 1153014973027663892) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 1144021519950659638) (lf 8707800059272789360708) (lf 1144021519950659638) (lf 1144021519950659638))))) (node (node (node (node (lf 1597579) (lf 1117002671837872200) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 1117005965339246636) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858317001) (lf 6051162634893771505672) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130803) (lf 8707745989688981749780) (lf 16712130803) (lf 16712130803))) (node (node (lf 7379454317793767399556) (lf 819734301314039824) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416605713) (lf 9371900862525073948744) (lf 35737416605713) (lf 35737416605713)) (node (lf 2056415) (lf 1153029265873731592) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 1062977066146562152) (lf 3162371) (lf 3162371))) (node (node (lf 97316510998665) (lf 927825091357048856) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341855) (lf 116009215361044) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 8707610877302113878028) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 1153052357497307172) (lf 3490139) (lf 3490139))) (node (node (lf 1319053) (lf 9150503881753393463326) (lf 1319053) (lf 1319053)) (node (lf 13758980235) (lf 950357389318963242) (lf 13758980235) (lf 13758980235)) (node (lf 13503521126143666995278) (lf 140748226936846) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 1080971123154092056) (lf 1153029268558086192) (lf 1080971123154092056) (lf 1080971123154092056)))) (node (node (node (lf 10000343173) (lf 1144030866671910996) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160329) (lf 8855337975369133785142) (lf 128105521160329) (lf 128105521160329)) (node (lf 132506252353737) (lf 8707502788712033533960) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303956283577) (lf 1044925284241702948) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 42332338626571) (lf 8855337954478412857360) (lf 42332338626571) (lf 42332338626571)) (node (lf 1089971177395601554) (lf 9372062995410194464846) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843297) (lf 7231763265011608305676) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 7231889378995314442276) (lf 3375377) (lf 3375377))) (node (node (lf 12013707411) (lf 8265096191712208519192) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 116009618112550) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 828759097855049740) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162479) (lf 1153051258119880742) (lf 3162479) (lf 3162479))) (node (node (lf 15100813471) (lf 819747494782402600) (lf 15100813471) (lf 15100813471)) (node (lf 112713566560397) (lf 950373882396278832) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 8707800029585975410702) (lf 1974385) (lf 1974385)) (node (lf 1008895937332641822) (lf 1153025970157371442) (lf 1008895937332641822) (lf 1008895937332641822)))) (node (node (node (lf 13355786375) (lf 684626312492679184) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 1008916274136809536) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112082825364) (lf 1062937482117349384) (lf 117112082825364) (lf 117112082825364)) (node (lf 17249034477) (lf 1044928582776586282) (lf 17249034477) (lf 17249034477))) (node (node (lf 87420906365063) (lf 6198817661073102192664) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802505339063) (lf 950356287525617672) (lf 135802505339063) (lf 135802505339063)) (node (lf 1925351) (lf 738678309214519308) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 1153018272636338212) (lf 3162411) (lf 3162411))) (node (node (lf 10268893331) (lf 8855193846986918133790) (lf 10268893331) (lf 10268893331)) (node (lf 8412634141899923931268) (lf 130856044986478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835670185) (lf 936849886958714892) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408255) (lf 1044936280029069354) (lf 3408255) (lf 3408255))) (node (node (lf 1466531) (lf 1144006672785080360) (lf 1466531) (lf 1466531)) (node (lf 114912858300559) (lf 116011631575108) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074417) (lf 6125057704176870785044) (lf 132507192074417) (lf 132507192074417)) (node (lf 116559171977260) (lf 1062977067757174888) (lf 116559171977260) (lf 116559171977260)))) (node (node (node (lf 84122371432583) (lf 9371657637358869921808) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040419495) (lf 1117009263874179136) (lf 16040419495) (lf 16040419495)) (node (lf 696345) (lf 828759097586614280) (lf 696345) (lf 696345)) (node (lf 9445881521099734106334) (lf 1044932980823097394) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 44531361898505) (lf 9371702677753190219800) (lf 44531361898505) (lf 44531361898505)) (node (lf 136351858475160) (lf 950356287794053132) (lf 136351858475160) (lf 136351858475160)) (node (lf 7852630117) (lf 6493992581253686394892) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 8781505953182282924068) (lf 3547567) (lf 3547567))) (node (node (lf 828750302635278484) (lf 900806791725056030) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 128107132035271) (lf 1044951123033391140) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 8781587004781436207116) (lf 16040943819) (lf 16040943819)) (node (lf 1116999919636250640) (lf 7231925414389403238448) (lf 1116999919636250640) (lf 1116999919636250640))) (node (node (lf 15503532199) (lf 123151745286188) (lf 15503532199) (lf 15503532199)) (node (lf 44535523123217) (lf 1062972121565462608) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 8560081965106489327636) (lf 1990771) (lf 1990771)) (node (lf 112163272884288) (lf 1153049061915164752) (lf 112163272884288) (lf 112163272884288)))))) (node (node (node (node (node (lf 1106053) (lf 123156241842240) (lf 1153055660595642472) (lf 1106053)) (node (lf 26940786663461) (lf 1008916274136809516) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843418185) (lf 1071986467847127148) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056519836713138) (lf 7010564470111323176980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 92919001325701) (lf 7822176171160722800656) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040386703) (lf 1117024657037197376) (lf 16040386703) (lf 16040386703)) (node (lf 598041) (lf 7674647250169005228040) (lf 598041) (lf 598041)) (node (lf 17249067257) (lf 107764488863812) (lf 17249067257) (lf 17249067257))) (node (node (lf 10035389090457605750796) (lf 954846689523761176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1414197357364789274) (lf 950363984375562252) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 6778560549) (lf 7674584201973245181964) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 8560226089090658467876) (lf 3342661) (lf 3342661))) (node (node (lf 1302683) (lf 1080950779504230430) (lf 1302683) (lf 1302683)) (node (lf 128106595131529) (lf 1098994318561935396) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 9003074034455920082956) (lf 1941613) (lf 1941613)) (node (lf 89620398571544) (lf 936849889374634032) (lf 89620398571544) (lf 89620398571544)))) (node (node (node (lf 872488965) (lf 1117004870861127756) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 1144030862041055276) (lf 128105521160359) (lf 128105521160359)) (node (lf 132505178595529) (lf 828739306377019400) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577880247) (lf 9003074038853966594068) (lf 16577880247) (lf 16577880247))) (node (node (lf 9597722763) (lf 900799095143661584) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 8855365009061525962828) (lf 62126769446929) (lf 62126769446929)) (node (lf 2056395) (lf 1153035862943596552) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 140753864228980) (lf 3178761) (lf 3178761))) (node (node (lf 114909770817673) (lf 1143997876692058136) (lf 114909770817673) (lf 114909770817673)) (node (lf 17114325151) (lf 950356288330924052) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 6567806579146423091212) (lf 16577798375) (lf 16577798375)) (node (lf 3539297) (lf 1153014974235623462) (lf 3539297) (lf 3539297))) (node (node (lf 157234323775514) (lf 9371873817837565493278) (lf 157234323775514) (lf 157234323775514)) (node (lf 1679437) (lf 1044951123436044330) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 1153011674090078222) (lf 140203907735783) (lf 140203907735783)) (node (lf 89620801224734) (lf 1153049059767681072) (lf 89620801224734) (lf 89620801224734)))) (node (node (node (lf 13221601413) (lf 1144037463741677664) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034107016) (lf 9371873831031705026614) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8265082710607389065360) (lf 8707529810309797806088) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1121531563521933496) (lf 765703206855852070) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9731940491) (lf 9371864802941729341456) (lf 9731940491) (lf 9731940491)) (node (lf 7852040213) (lf 9372026969911710318676) (lf 7852040213) (lf 7852040213)) (node (lf 140752589668512) (lf 720657313635139596) (lf 140752589668512) (lf 140752589668512)) (node (lf 3359007) (lf 9002776810074652622884) (lf 3359007) (lf 3359007))) (node (node (lf 46730922074131) (lf 9371954879332323426328) (lf 46730922074131) (lf 46730922074131)) (node (lf 97926681115943859833552900) (lf 122607358967856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803303) (lf 8781442889593360089100) (lf 136905372803303) (lf 136905372803303)) (node (lf 3482023) (lf 7231916403891613597738) (lf 3482023) (lf 3482023))) (node (node (lf 15100813465) (lf 1116985074618040360) (lf 15100813465) (lf 15100813465)) (node (lf 936861435992506508) (lf 1099000916437008432) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856913457) (lf 747685509006147604) (lf 62129856913457) (lf 62129856913457)) (node (lf 1116999920575774750) (lf 1153055656971763762) (lf 1116999920575774750) (lf 1116999920575774750)))) (node (node (node (lf 1122313) (lf 8855121781696298680336) (lf 1122313) (lf 1122313)) (node (lf 12819243179) (lf 1008918473160097856) (lf 12819243179) (lf 12819243179)) (node (lf 1728663) (lf 7674584199774221926408) (lf 1728663) (lf 1728663)) (node (lf 2105589) (lf 101166882226224) (lf 2105589) (lf 2105589))) (node (node (lf 10671480971) (lf 7600770210677578252312) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925158) (lf 1044957718224109576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 101165808320524) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 1153019372147982372) (lf 3506487) (lf 3506487))) (node (node (lf 12282159251) (lf 918821190502809630) (lf 12282159251) (lf 12282159251)) (node (lf 13490512007) (lf 950352990869733412) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579047833768) (lf 140749837533196) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 734170311808974864) (lf 8707746001783609655338) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 125355601207458) (lf 9371900844932887904296) (lf 125355601207458) (lf 125355601207458)) (node (lf 8191291231262545068174) (lf 134154580066420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347153) (lf 7231862348601457147924) (lf 141303419347153) (lf 141303419347153)) (node (lf 900827140072210486) (lf 140753864425588) (lf 900827140072210486) (lf 900827140072210486))))) (node (node (node (node (lf 1597573) (lf 136350381572160) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 927853678659469356) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843418129) (lf 140753327874156) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712114419) (lf 936849887495585812) (lf 16712114419) (lf 16712114419))) (node (node (lf 110512261177481) (lf 918813493921415184) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071953479747289230) (lf 7822338331533634011208) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 761883) (lf 936849886690279432) (lf 761883) (lf 761883)) (node (lf 141304358969569) (lf 17181376672) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 114908697059469) (lf 819738699360550936) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362592287) (lf 1062965519932293132) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 9002749775282748817420) (lf 15638241445) (lf 15638241445)) (node (lf 3359055) (lf 8707908128071660404772) (lf 3359055) (lf 3359055))) (node (node (lf 10671579275) (lf 7822320294045380313118) (lf 10671579275) (lf 10671579275)) (node (lf 1044945627757707400) (lf 950352991003951142) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177963) (lf 1153055654421626892) (lf 16175177963) (lf 16175177963)) (node (lf 900827138058944536) (lf 1098979475960266800) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 1409392645) (lf 1008922875703066708) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289445) (lf 1144046255204073516) (lf 128104984289445) (lf 128104984289445)) (node (lf 132505178595473) (lf 8707493781512778776584) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372063017957968363702) (lf 765702107344224292) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10403045515) (lf 1008885487811166224) (lf 10403045515) (lf 10403045515)) (node (lf 131953274978448) (lf 8855446073854818779212) (lf 131953274978448) (lf 131953274978448)) (node (lf 6510321749) (lf 1153051256106614792) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 8707610890496253411364) (lf 3178765) (lf 3178765))) (node (node (lf 7674566190327676371080) (lf 9371846792941266337816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 21475369022) (lf 950363984912433172) (lf 21475369022) (lf 21475369022)) (node (lf 16040911015) (lf 7674611223571009454092) (lf 16040911015) (lf 16040911015)) (node (lf 3178857) (lf 1153018272770555942) (lf 3178857) (lf 3178857))) (node (node (lf 8191075032088930599054) (lf 9371900839435329765406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 59928551661581) (lf 140751649718314) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 828759097989267470) (lf 16175194319) (lf 16175194319)) (node (lf 89620801388574) (lf 1153052358302613552) (lf 89620801388574) (lf 89620801388574)))) (node (node (node (lf 7231862348606289805445) (lf 1144046259834699888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128654337392778) (lf 9371954895824997842998) (lf 128654337392778) (lf 128654337392778)) (node (lf 8855446076609772716176) (lf 747685508200841224) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1040507) (lf 1062940782262845478) (lf 1040507) (lf 1040507))) (node (node (lf 13758472325) (lf 8855391997673941401616) (lf 13758472325) (lf 13758472325)) (node (lf 170428463505458) (lf 9372063014101892137072) (lf 170428463505458) (lf 170428463505458)) (node (lf 876647) (lf 6493920523659648335884) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 7010555471708161441828) (lf 3522847) (lf 3522847))) (node (node (lf 117108257235091) (lf 756691601769955358) (lf 117108257235091) (lf 117108257235091)) (node (lf 125908377215173) (lf 116011228725310) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803301) (lf 7010564465713276665868) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424633) (lf 8781442906086034505770) (lf 3424633) (lf 3424633))) (node (node (lf 303139) (lf 9371765736944066543656) (lf 303139) (lf 303139)) (node (lf 61028331806735) (lf 122607895986226) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488510795824) (lf 101165808386068) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 107213658357800) (lf 140750240546878) (lf 107213658357800) (lf 107213658357800)))) (node (node (node (lf 40134926016521) (lf 711647908914774032) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879637135) (lf 954876376337989696) (lf 11879637135) (lf 11879637135)) (node (lf 2023623) (lf 7674593206973476683784) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 1044931881311469616) (lf 2089087) (lf 2089087))) (node (node (lf 13892837519) (lf 9371657641756916432920) (lf 13892837519) (lf 13892837519)) (node (lf 9076653868811560468630) (lf 1004384090159480844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1597603) (lf 1044923083876270092) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 1062950678135930916) (lf 3350935) (lf 3350935))) (node (node (lf 153933305774088) (lf 1080950779504066590) (lf 153933305774088) (lf 153933305774088)) (node (lf 1646665) (lf 950357388916310052) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 7674728317161321299980) (lf 7315742763) (lf 7315742763)) (node (lf 89619861864464) (lf 1153049059365027882) (lf 89619861864464) (lf 89619861864464))) (node (node (lf 1368103) (lf 918834384642424876) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 140751649882174) (lf 1712209) (lf 1712209)) (node (lf 141303419314353) (lf 1153012774004375572) (lf 141303419314353) (lf 141303419314353)) (node (lf 1080971125167358006) (lf 1153051259730493502) (lf 1080971125167358006) (lf 1080971125167358006))))) (node (node (node (node (lf 1597575) (lf 954873085252239432) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 1144026463994478636) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192721) (lf 5239505895649074839560) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114389) (lf 7674701299961603538964) (lf 16712114389) (lf 16712114389))) (node (node (lf 7379454313395251101828) (lf 1080943082922672144) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416605737) (lf 8855365006862502707272) (lf 35737416605737) (lf 35737416605737)) (node (lf 1558312547454107674) (lf 1153025967338799112) (lf 1558312547454107674) (lf 1558312547454107674)) (node (lf 17248952545) (lf 140750240350270) (lf 17248952545) (lf 17248952545))) (node (node (lf 114909770817679) (lf 9150404799263056248856) (lf 114909770817679) (lf 114909770817679)) (node (lf 69823350956063) (lf 140751649472524) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443547845) (lf 6567788564747913576460) (lf 16443547845) (lf 16443547845)) (node (lf 3244369) (lf 8781713118765142343716) (lf 3244369) (lf 3244369))) (node (node (lf 1269901) (lf 9371846796239801221150) (lf 1269901) (lf 1269901)) (node (lf 5302231115) (lf 140751649685542) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218402152652) (lf 101165808336910) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 954870333587488792) (lf 7674728336952530599984) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 4630683653) (lf 1117009266760155220) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222793) (lf 1008906378532094006) (lf 101716705222793) (lf 101716705222793)) (node (lf 132506252353741) (lf 720654014831771656) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303956299961) (lf 855774099891798052) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 13624500363) (lf 7527172381168909221904) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 9150539936938691559502) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827023) (lf 6051171644292049518604) (lf 1827023) (lf 1827023)) (node (lf 3244303) (lf 6567806592340562624548) (lf 3244303) (lf 3244303))) (node (node (lf 7674638256168252833928) (lf 9371864807339775852568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 565315) (lf 140752454844436) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 9002776796880513089548) (lf 1908841) (lf 1908841)) (node (lf 3178861) (lf 8707745999584586399782) (lf 3178861) (lf 3178861))) (node (node (lf 8191210140077751713934) (lf 9150666011339979096094) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130306155323595) (lf 122607895969840) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114718439) (lf 1153018271159943182) (lf 17114718439) (lf 17114718439)) (node (lf 927848736225869854) (lf 1098979476094484530) (lf 927848736225869854) (lf 927848736225869854)))) (node (node (node (lf 9597689991) (lf 6198790635077291409424) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 918844280247222336) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 855771899257929736) (lf 1728659) (lf 1728659)) (node (lf 17114816755) (lf 801734202898137130) (lf 17114816755) (lf 17114816755))) (node (node (lf 9961593089371192508422) (lf 9371954874934276915216) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 135802102669491) (lf 1004392885984198664) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 8559955859918876213260) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 8707655926492527198244) (lf 3227943) (lf 3227943))) (node (node (lf 117108257235077) (lf 7600815249972386922526) (lf 117108257235077) (lf 117108257235077)) (node (lf 125908377182341) (lf 127557510103144) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803273) (lf 1153019370537369612) (lf 136905372803273) (lf 136905372803273)) (node (lf 3416479) (lf 8707664936990316838954) (lf 3416479) (lf 3416479))) (node (node (lf 1351843) (lf 1008898681950699560) (lf 1351843) (lf 1351843)) (node (lf 1504262754050629646) (lf 1062972119552196658) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 132507192107217) (lf 1071944682177413140) (lf 132507192107217) (lf 132507192107217)) (node (lf 107214597963820) (lf 1062963873617641552) (lf 107214597963820) (lf 107214597963820)))) (node (node (node (lf 79791760605869319544422404) (lf 8264852992934283558928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468623) (lf 1144027563506122816) (lf 16040468623) (lf 16040468623)) (node (lf 794709) (lf 8707628889501600137224) (lf 794709) (lf 794709)) (node (lf 210015244632126) (lf 140749300826160) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 26939175854093) (lf 7527028270378879615000) (lf 26939175854093) (lf 26939175854093)) (node (lf 136901614182553) (lf 1004392886252634124) (lf 136901614182553) (lf 136901614182553)) (node (lf 7852597349) (lf 140748226920460) (lf 7852597349) (lf 7852597349)) (node (lf 3473729) (lf 7674701308757696561188) (lf 3473729) (lf 3473729))) (node (node (lf 101715094446217) (lf 8855256897381701435422) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729796874249) (lf 950363985986175012) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1153029266142167052) (lf 15906726091) (lf 15906726091)) (node (lf 1008913528579162128) (lf 1153052357899960362) (lf 1008913528579162128) (lf 1008913528579162128))) (node (node (lf 88859811120682653817520134) (lf 1116992771199516716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523155985) (lf 1098994320709419076) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818464107210014896) (lf 6567833605142233874452) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 109962102112320) (lf 8781713136357328388164) (lf 109962102112320) (lf 109962102112320))))) (node (node (node (node (lf 1335443) (lf 1144024269602144328) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 1144027563506122796) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085573325) (lf 6124949611188743929864) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114800375) (lf 8707800032884510294036) (lf 17114800375) (lf 17114800375))) (node (node (lf 1138699) (lf 7822239221555506102288) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 8855446071655795523656) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826971) (lf 8560226073697495678984) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 140753058922600) (lf 3187075) (lf 3187075))) (node (node (lf 114908697043081) (lf 954846689523925016) (lf 114908697043081) (lf 114908697043081)) (node (lf 69823216672799) (lf 122606285127700) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449944167) (lf 8781397853597086302220) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 1153055656032239652) (lf 3318163) (lf 3318163))) (node (node (lf 1220749) (lf 9371864810638310735902) (lf 1220749) (lf 1220749)) (node (lf 15772278987) (lf 116010826154026) (lf 15772278987) (lf 15772278987)) (node (lf 13503584177088541573198) (lf 6493992582353198022670) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 1116982327987077144) (lf 8707800048277673082928) (lf 1116982327987077144) (lf 1116982327987077144)))) (node (node (node (lf 11074084997) (lf 1080987066810892384) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 7822338321638029361206) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 123709085524113) (lf 1152999579059339272) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905641238713) (lf 1062939682751217700) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 42334217707533) (lf 9371846788543219826704) (lf 42334217707533) (lf 42334217707533)) (node (lf 133052920774802) (lf 8855446078252865290324) (lf 133052920774802) (lf 133052920774802)) (node (lf 193520556802128) (lf 8707502790911056789516) (lf 193520556802128) (lf 193520556802128)) (node (lf 3457297) (lf 7674611236765148987428) (lf 3457297) (lf 3457297))) (node (node (lf 12013723795) (lf 8855392002071987912728) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 122606687879206) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 7231916387398939181068) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244399) (lf 1153055656166457382) (lf 3244399) (lf 3244399))) (node (node (lf 88521357598865) (lf 92363272060968) (lf 88521357598865) (lf 88521357598865)) (node (lf 130305886871693) (lf 1044951123838697520) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 8781587005880947834894) (lf 62129856946281) (lf 62129856946281)) (node (lf 1008913529518686238) (lf 8707746006181656166450) (lf 1008913529518686238) (lf 1008913529518686238)))) (node (node (node (lf 10134610055) (lf 7379382255796850196496) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 1080973869248479296) (lf 59926672416805) (lf 59926672416805)) (node (lf 134154714497172) (lf 140748226887688) (lf 134154714497172) (lf 134154714497172)) (node (lf 2105595) (lf 1062942981286101034) (lf 2105595) (lf 2105595))) (node (node (lf 9731956871) (lf 711652306961285144) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 1004399483054063624) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 747685508469276684) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 828760198977306660) (lf 3391797) (lf 3391797))) (node (node (lf 10671562903) (lf 9150341752166807830558) (lf 10671562903) (lf 10671562903)) (node (lf 8412670170696942895236) (lf 134155385176180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063176) (lf 1044936278015803404) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3441023) (lf 1062950678538584106) (lf 3441023) (lf 3441023))) (node (node (lf 1351717) (lf 7822320299542938452008) (lf 1351717) (lf 1351717)) (node (lf 131405666967751) (lf 122609506648144) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419363505) (lf 6272631656766815633428) (lf 141303419363505) (lf 141303419363505)) (node (lf 116561319460908) (lf 140753059119208) (lf 116561319460908) (lf 116561319460908)))) (node (node (node (lf 92919001325703) (lf 756683905188560912) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819193999) (lf 1144030862041055296) (lf 12819193999) (lf 12819193999)) (node (lf 794697) (lf 7674638242969750470664) (lf 794697) (lf 794697)) (node (lf 9445881521099733975230) (lf 1062947379332612146) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 44533509398543) (lf 819738698689380376) (lf 44533509398543) (lf 44533509398543)) (node (lf 1116994424628641944) (lf 950357387305697292) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7315693637) (lf 6567779557548658819084) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 9002866882067200196644) (lf 3178821) (lf 3178821))) (node (node (lf 828746454143238280) (lf 918821190502973470) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 114912455614601) (lf 1044957720103157796) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 8707908114877520871436) (lf 16040943787) (lf 16040943787)) (node (lf 1144003925214478352) (lf 8560090987698906873904) (lf 1144003925214478352) (lf 1144003925214478352))) (node (node (lf 127005875314855) (lf 136347495432236) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192783) (lf 140752455336016) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 8707655917696434176020) (lf 7852679219) (lf 7852679219)) (node (lf 113260637044800) (lf 8781713142954398154832) (lf 113260637044800) (lf 113260637044800)))))))
set_option maxRecDepth 524288 in
private def p24358 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18542784ca18e4a1b3264fc695098d323e19786c7190f1d6c3784c7f874612b263ac4b5098931be1a4845c8da701d4299c6d30ea61a9a298c5330a6211d2622c62b0cfd1f6e0ec85330fb530ee344868298571394274904295cb14242cb4ae383b62b8a2c0c64105f5000e0018c87018a319c160858095c702ac12740038006323a382c1dd20b51b76052824a877f077430082bc86f31c7c38241f1a0fa1b420f1c3bf0959073e1118202833305d4181400383e2031463381cf20420b341698c6f0332000c64f84fb0a42082c0f190650da1000e81082d705aa000c0ee8ae315ca08e436e8ca50c02416431f850b027a186c1bc845c8dbb031463382c70b0331140cd8c58833303140cc8c6687870ef425641f1818a319c0ee81f118ea095c1e18c2a83e303146338ae315ca41740f88c2b04c632842bc8663016a12b20f8c0ab032e16041274065866e11641a2400398fe03146338003040e31bc10282d303ba085464f852b0406018c032801315c62b9415e860308e9000e00182d32041000e63f80c518ce073c00187530da21b740f8819903c507c60628c670a0a07c465246dd83ba0314633825d04a2097c6158c75194207ce055906883e30314633850120e9066601a803103323112001cc6f18fe408436e86d3018a319c0e782cd03e607c42678523000601546518c3b20aa092c8275055818a319c128904f850631d2810c1dd05720314633813d188a077415d8601058e32920f9c0c518ce073c16682d318de081c0f9437986f211d42948564a01f142c2b14c998baa158a3edc06504051ac63aa86b08fb3143c838469d8d3a0012350c6a1000916062c084ac8e971d2c39d472b8cc602a21e1c19d18b10d8619c83c306c11b5e19b850308b20d1a34fc1d7201d0eee1dd84ac83d7075c28781ea8bff14542fdc1d703d5018603084748aef0ce41b042b580ca11d20f2c1d7008a07920f3c1d703cd031606285ff18fe075c0f381e50a2a0114650904f0bf503160628c8e83db075c82a40c5840a41ec2ff8c7f03ae08741198c6f193e1484062851903da002c0128045009a30ac64c82b518ea094c3ed42b583ae14640f6800b20b2321c0248c45008a30ac02680090bfe31fc12785791942098436b40c5994a0ad40628c86856b08cc64f84f7043a31bc290820520f6075c15a82b3058a311402481ed0a2a146c6508c99066e15dc63a856f03e6134436a87550e5515de808804903ae093c05585770fb10316828907920f60b341198c9f194a13dc10e8c6f0a4208142ff8c7f03ae31d40f986d30d3e1abc39b80c503da145465082550b964082062c5ff18fe0094022804d1856326412980a320ee0312828c1d720a141f63a986d2a0f7075464381d320f5413e1308c2a8bf732842ff8c7f03ae07a40f381e51932143c0228c9f18560f342e583af1426413c2fd82870bf1414e0eb851903cd1f6e82983af20e91b5e64c8c2b19420f341d787da8d471a8c36b47d983ae07b428d8c990a2a32842ff8c7f18560f341d787d9209d15de2ff8c7f03ae002405581ed185614541308ca08aeb15d42bb84aca0f731d483cc1d720f2135426b82bf0032093a83cc1d703da002400582bf09ca093a83bc3af194219a465345ff8bfe323a83ac66b194141ce28c906f83ae41ba838c1d703d941be02281eca0db0ce4026851b06b941ae19c804d0a360d7a834c579049d419e0e881f2a0cb1a7c36981f2a0c7075c28781e6a0c31d4c36e41999856066462c46b38d66417e3a587028bff08ac0eb81e91932417c0f38049188a0114615802500160cdc0eb84d709e6143c28a8519193e328465283af08b20d1c37f87030d3e1a8c36987290d6617fc63a80a304b603122ffc26b04d209946518c3b18de15b428f805503a213440fc85ff059a0af4643505f8456415e0eb81e483d3075c026851b03d11f6e3ed82c1191e319c82b81ed03ce31fc119821d0bf6327a82ec583016e093a82dc13d20b3180415f5057991e08ac0f381e509aa002412750558a32180415f800b03d91f6614a85370fb607b428a8ca10506172c2fc8a128bf731bc29b8295041e14843ec87db001600940228c2b209e414c63a82831946171c50985f90cd217ea829c0a320a61a7c36981f3059a0acc15c8c86a0a71abc062505185720aec00584d703d9413e6158295187604c407b888ea09b074c02a81f4a0971af4824c75b0d8d411e289866ca08b0774821c189057d31ae029852103e914f64e3853d14151d3e0ee903b004604f40d046f586661d3c3a886f4989312d421f84c48ad3238c475853911d9037606e90408acf15a426985669883310462482c118d5310616282c3188141060c381ae961312dc819437986f211d2583cb07161211d281fc18f004540f60eb851b03d915ee2be857b095940ee0c4818b004540e671c822b1cd540de66e822b19c519ee25c84750cf612b281ac4b706c60e6420e83e6a0670d8c1f5503186c612d421283e6a05f12d421884c2a05b0e641e2502b8c0a0afa814c2f50301409e0c2864f0352409633990238d9a1c943b140b5816a093a810c56f0b19407e28f85710b394076285855ea0370c34167c2b3059d4066048838ea02f0c4c0d3501582aa07140bd817d01160bea809c187036102a605480ad0959404627484d5201f01240f6500d827a0af2805c1cf03c5) (q (ReplayFast.packedGroup 6 0x428285dc4b921751b5e01b86d681bb12ec06e50418976410282cc1dd20b140ae0ee902a86b30ce41ac435f86720d7a303c4550c0d02d60ed80b48287115c0a1420383b2080a261c4b509851186228846088bb114422e43a5867a0e921adc33906b50d7619c835c87cf12dc1f344cb896a132a1b6c33b06d9093e0ed824e87d312dc1f443e5896e0f921f5c4b707d50fb625b83ec8d0b12e4342467d897219f2340c4b90d01319e0628c66857f077415f42bd83ba0af215cc1dd05710aee0ee82baa01b0774806502982c640a20dac4bb0369404e25d9012835f12ec0d741b1897606c20d9c4bb036519fe25c867e8d0712e4341487f8ca221fa0f9c1db03e541760ed905ca223071406580c7221f008c83f910d82ba05ea572c4b515c9442e0e490748a9f191432589bf0c3a153a884c16b064206de25d81b6a13b12ec0b583212139441e0cd845ea20b0d9423a5103819a0682880c01302b5272687389c906b943fe1cc83c8a1fb1a4c2ab86428f9b12e419287cca1f7080429a504f89be15824a7c4510c32253a314c629209d43e624489fea1ef067c09b50f5819605640d050f38b1e1892878c0c70045063e25d818ea1df0e0423a474b88b22f12262c4b508621312381c74b0e051c2e392870aa16712d485950ed838205f2875c41f07891736321866d0a6e161c2e650e98df60cb2873c6550ca613c2872c5930b1e13c2871c15f037e02340bd50338b5e40ca84bc689212d28461f88a10a1c319441938fe8898f12d434b84c68eb31d6c3ac8672a14f1a4c85350df8c9e0c6c33950dd8c460bd432444c9896a070c2644c4589760c946225033897603bc819445b89760704263434f88b641a41a78596a1b714ec29f8a08a1b3187c32250d78a1213c2868c183216305ec0b182fa8dfb11c40bd46c38dfa1b0a387c75b0e1d225e15282a3112d429634b89c2a11b190c84690429fd312e47f4509b8dc21bc222fc45108bd41a622890a498df11446374fe98d1216b434047458e8e1d1261dc4730c8927262ca866c938b12b433690b10b2a0e924dfc6210a8e190a4dec4750c86155c1b6494f869e116a43fc4b90d0e187c33f445f8c2e117a363c5bf0b8a3fa204ec9bd21a22724315809d096a41a44df81bd0392253c43f830f20ca1b1c3ad86f10666426c15389c5064630ea86ac31d2049434e1cc84aca1a326fc173c64f21990b96172847305cd409681281a6a19f14e42e85069a0d2253c4df9093861e424a834c09d096a41a44de50cd86224212865c6cd034d43266438330a18f02340c050c3810a01f401140d98976061c0d780dd01b2044c83f817a8dc70c1c37186ed8eae1bb285ec03b01a11b863ad86e0a02f0acc7d949c78b661896312862909e126f64de89bf138e02740de8ca5129d270e25a843d0985027604e89c2938f02744e184b5098e42f44a789bd137e1a2c80b409d813a12044e350bd937a02744df90bd0602430c4e4830d064e3a12861c9bd215f0c5485746fb8dfa1bea85ec4bb02be404c18589bf21021d6c3ac90c3217943163b087118e8e1c42861c30b2183193c33950bf8de20cb285ec3271391132622184c8a1771a2c26349c1896a06f4834409d9382270c34a809ca147114485150b980da000a83bc45708a2056a834c16b0642404a04ec09d20d226fc4e089c3096a19142638623037a26f483b894ea16f10bc1f550b58c461912859c4370985153e2a784f12163163c32a866c8d9f1bf4367475188721312372c7510dc923c6310861d09e102764df88f1129e02744e490ad862e424e197818521131bc43ad9092a0ef027480bc9c9063f193c8329023063d23c680b81bd037223c44e147238e461c9437c8334991f323c0d35017937e42244a79077202e23c2844d08913821a544e15083862a420a643cc870eb123c624188f0938341a44e05089937e02744e490ad0616193c84483211379422604e89c92107420c84450ad897642b480950af8c9e4212856ce9702d60c544de508d88aa195c303409d813a26fa366c6cd211a0cc2855c45108bd0276343809ca14b0d2422d49c188ee2704241845121491f3e066842307320f1a3e6c16b21391d3e228845a813b027430f84b920d21f343e786430c8a194433f867d0a4a429c33685730a12165c27880cd08aa181c16882b905f2004c00c800b038a1d3a854c7250e45429e30f90978972194484b50a591e2428e0aa845e95cb072426345d58ae6175457250a1827a0ae284ec1bb20250276343909c8137026c003809ca13b187c84e894f213f194425c83270cfd410e2a79042993314942848c98a13b21fc30f84b90ca21a1c33f867d06164194363875b0de20cac84dc2a70b5a271284cc5b30b6e13c284bc5ad0cf94256346861f0972183c30a86510cfa168c2d384f0a1271b1c0d35091810a40ea06ec16901b9063e0c780d9035d1ba637e86e8a11f1c8c846c7250df1327e25a81c7193d422e3ad8758a1130c54339431f863e19ca843c20105dd41a683486171381421633990838eb21d6c840c6f1065d41fe0a9814d004541ee25a84c6a0d341a423b9077938641d625a8c9ea0d311f447881c708ee270a832c30f20b706140d3505582be05f2827c5250cf9410e30f84b90a8e13c432c85a30cf940860b1817ca02f0bd44de8ca586260cbc378875b0d8e061480b4ca38c1e) (ReplayFast.packedGroup 6 0x48ae77782c11f692a362058a8ca4530fd41fd8a90951b0ffc2088a8c952f0fcc2028a96a44f185c3a74387870e1434020835ea44b071c8b3522388e20e040bd52218a1214443214c6b8b3645bc6355103810a055c0bd50f582aa1174855851721ea068488180c706ba0234887817aa43f0104286838706b948762bc85150b2d436e0aa845c8a7b027486d853d1459486e01e80989cfb38cc725820b1cf94866086812307cd00e601a80390062335290bc41f098548562bf8ae2a08f1864823874ea4273b1c78c82551db548466878f1904c23b6a715c2c31c55483e76e8d1104c23c6a906cea304b6398a905d05d0afe482605a84aca40f09646ea5205845a415a901c2b312f13ade75b920304b2095c6aa52039dca096c67f4eb79eae3adc1318d269f6f3edc9018f8104a23b92901c25504b23b2a7dbcf571e82097c75b4e059f6e38141638edea40314540f351ff83b2075c12151fd8092013422e51fb89be157a248c49107a147e607791d4a3ef0fac1f48471095206da8fac4dd0abd40fe021804708b905a68f481b5036605a481f46258c4a1a0a8f9c0db01be008a8f8c045239547be1508e70938f19fc4e38680a3db135c15d51eb88e20e3a8bcc25f1d7532d6272861a8dd3437c3748cb4a1e3032c878512d831a44b2373c31922f206143738ca1035947a60b29012a3cf09741318dfea3cb1aac39951e3872e0f528e9d17923a6416a8f0c4a70d0144de0b4913698d7101c1cb8c6aa3bf03840d946e385660c643719178a3bb03840da51db8872132a8ecc4e50b2d475e0c491d5874a12b28e9cca10dcd44060039100a3a301248e7c51920e14736004801902b539ee1598e7a927b120423d848912790df61be84748a5314a42938474958316ec14749419282120c56051cb8a2a41c28e4c13d02b54036301900c8dd31ba43b24cb586360b3a61bccb5186e04046ca51c7882e12fa8e2c09105e246aa8e1c435019a04c28e0c35102b211728dfc09b186940b62ca902ca37b16541e251bb81de40d28dcc009012946de07783eca36b0cf4256502588e606da2aac64f204915362a6855509e146c62b984f08e371c6c1bc83428927035424983d4a35f1574324513981aa06920d3c185034d16d67ce84591c0516c62da85b109e127f6289835c93f746c41eb4901920227ec0aa89fc93ff0db423a49fd93fa46bc4fd9139215527ee4fd91af13fa41d423d89fea36703541e951b18e261b3c0d451af93fa071c48051ad8a2e0d6289fc5950b260d724fec901227e05544fe51ab82c606028d4c36307c927f689f89fd08be12044ff51a782c205ea8d2c4910765468e03f8161230946860e2808d030543ce2c990f2a32f054c8cb82f723261854239846508d618840c08ca321ce01fc83f903b18fd467e239817aa33b011c1ad519b85ee464c8ccc47302f9465e17b854ea32b03540d451938ab20bdc324519180960d7a8c7c35f0a260f222a7c6930a9d463607380eb004545062108399228140b6210902ca12b4254336472d8b5e1cb28c5c2f70116060a06ec15f031e037483f51898d0e19448c3c61f0cf9461617b817ea307146c2bb518188e606028bfc15f030144fe89f89fca0b70c6482d510f82c2443a8bec6670c8d45ee2cd83d68927124c0d2517986320b3a06cc15f01b145de2db85b3194545d62b98596a2e711bc1f65171864a06c287cc451095a11740d08047077a4552480d0f91202120c24489fd20ea27fa8b7c7110ec219da8b6c03d0341069e18e81a6a2d716e434d51698b5e0f92076c0ed2081459e21e8c74a2cb061c8b1c16b064206c28b0c16b2081457602581a0a20f129c1e550f9920243e48ae9106a2630614898515f8e221b2a8aec47d1201441e88389faa2b70e6c27851598642449a8abc19b2155455605480d0a2a71a2c8a8c6510c560c8c33f514f807a02528a5c0c9229505be0a5816ea29b0d8c1f3514b873a0f1a8a4c04106b5451e34c84c2a28b1a54261514381ca0fa209ac0e5026945062d783e8a27f11dc4fd513d8c9e19c289dc663095944e6333907aa26f05940115135864e21fa88fd11f071d44ce28b835ca263193c18c9024a25f13ec805512d82ca050a895c6510d0144a6286835ca24f07ec176503d809a40f2892c6510cfd448e328867ca2430e5c1e8511f88de191a85bc04b06b9410e0fd82e4a04f0edc2564c6b8b360f4244bc30b10fd1d6e31186468eaf0d8c1c54755807a010422e475380ba11d23a3c63b070e1d3a1a7c451069d03660df80d88e831a34821473d808a40f239cc31d204d1cd614b88968e5b12dc85b46dd83a21b720e7c1d9039d1c961088c6a83eb07440fa41f983a207e2125c1d304950d0e19b8342868b0cdc1a24347866e0d1a24bc725092d1b0639286c08d431d5435047018eaa1c02394c7550e711afe3a386be8d4b1d5c35247098eae1c2236fc7570dbd1bae3ad86ea8ddf1bbc3a0471f8dde1cd238cc6ef0e311c1e37787068d731c7c35c46ab8e3e1aaa268c75309a11a763a9869c8e3b1d4c39e44d18e52134238dc72d09a1125e38e84968d4b1c6c24b40058d4a001286ac64f030a435288ec52103ef07440fb511b80320afa88cc601027e0b5415e5117830e06e488ac15f036118a625c86288ea312d43a844c98d2e1322819c42720653fa63288fe8a2270bd481050a183ba))) (q (q (ReplayFast.packedGroup 6 0x40c41ca86a4a6271224242931312314c968499324a6530fd42cd8677264f1d843889120a64b4bf4244885d25124c8e24289188d87103c05f86c307654c8621284c2a63f103c98ec0d525354c6e2c183a4a633102408446c3820e1b0c3865317a07e44ca98ad15305f94c4e948842509864c463339156a61f08e4181530d8d621aa2985c62b06461a121d9c40f017e16241d9504ba096041a984c3f707a54c1e284855ea60b0e5c03d53038e4a014c36951e381aa06948af91e2a603186485552ffa3a628da97ed0930912248297dc61321314be6187831d15094bde84989d6a5eb14c410152f389c213ac31792be89d3076427452f189b213842af43a1867a0e8483f44db89b6138c2b052ef85823eea893d127029a07ec8ccc2ed05ca189c15f512782c6466489352ed91f201bc4325183809a460a2ebc5d70cf90e261c48566a5d701248e552e9827a0afa32ac655049d44ce855913308b94b9e2c482a1017e35128ecc4d723b14b9682e84aca5c715e41275129870644a2970c04902b5020e1b38083071d4b7e02b8092a5bb250c1a0892e82cf0b941768167057d48ae9158e1085c70b8c1708474a5b712e482e80ab095a196412740df81be0a3a96cc0ab01a14b5e28c85faa28710bc2d79142a5ab02c414852d3863a4302871c0dd21c54b460e291c521614b3e2428a5ea59b0f6c22552cb87d20fb41b1844ea223020488848bd880a22f2964c15525764b1e3aa817aa58b3a142608fc8a5871cd414e809c87a70e5c06a81a522be0f4a152c2a5053e0272647c29d066912566478495210946960c2830f21953e1e24691a4980f0c5c19990cb0de21d6624a875895830c44864928a8e933e1c2608f908d9b061418786cc8e171c2c3a445c7978630042e38c0689d3138c0ed84e915814b0612784d520e14afe19d845308e9475e00c845723ad47fe2c485cea21b136c271855f23fd053e0a7910ca57b09c41368684a577436c89990a2a57308cc1c1804ea56f363c1618d56a56b099c13282eca427119c0bd4f8da4263e3412f82511ee53e367d582591ea13d1e7a3826104a63d9a7a3cf9904b63d1a6d7cf871b5e0f3c7c651a182ba050a858c08d21624682959c4ab03414ac6156842f02694abe90081e70a3219b2956ccd91992097c66752ab83ba076417552a988ca115415f82eaa54f3f9c70a84591fa525ee187897aa54b0e441c6850d0aed4a8e02b803b012d4a860bd817d01220bea94fd0db02aa0e140bd48c9881e102c1fa88c8a53b1d74376830680f712cc352407980f2000403d529b8b3619dc862d0c523c5440e86d90a3220644ca94cc16301160bc40c047ad864618ac0b182f1224d1eae3d587ad004502060b0808102f50d7686d81552146145c0d0903f06b94a5e33390a2996b135465a529581ca4536214914ca5270a7c1965291884a31d2947c29d06592b662168c7492f70c34188897a84272b6410950f5838a43d2371c1850dc503760dd80dca4bf04a492f4a97951a2a5a914c3ff2451250649e8940a50f12e49435205807e48128b8c16b22e14a360e3907aa517193c18886728d9b1b340d443d187f20f42944c1c9189141560dc9054a50f114c19d861f08e9477e0dd818723bd302e241847d10612f5e5eb8b830586302a942c08b0ac510ee19c833d019a10ec1e350eb86720cf4875443f867a0cec21680e507cd023e19c833b09c2136421f838b071a023c2b05271886a49c2941c339067a03341e55281886a0f1a93fc22d0bf549f63d085390f1d11062209270a4f749e47af825f1e8549e612882591f15406619c833b0ab6406293bc4b908a60cec935c62b24d5465618e9194884310848dec339067a46f293ac651097249ce19e8453030e12b2938c339067602341c6526f9a7a358412a8d2897db08bc5f6526d88a60cec311926b82c611d25c9c16b05d92dfe6e682c31b891d5e3469186884f109c3ab4b65896e12d45b28b7f14360ff45034b7f8802104c5014b65896e12d444a889107f222321b0c0470a260d822d4c40914b916962d485a509e11c960e8872495cf12e425a86410d352b6656b85ef17322e341048aea95af2b645b28b7f04222b5a56ccb9315b2082c5734b938412085c5c9526983b6093c2738022a4cf07345b1526596762d1c1288b4297db143c02285fa97cb11b40ce817c97572cec5ad825f168d2c465bc8b0788d211ac2368bed160d2bee5d58afb04b22c425d5c25704c62eaa5b4caf716d2096c5c14bb19762095c58c4bb7976e09845f2526384c6303a929c50f24a549860cd817ea4a708d401f85fa845308a49294bed84c62fb292fc23b0be20aba92ec3af1401496e2f282aea4b3492c5a85255893a126c2d28584a49712e425d924b24aa0c6c92bc3191315495692584b9097625d418e8a3aa4a714ac02d82028427084c5c88adf04122db2109c213040e083456b421395b2084c5b25251879e407a927c05100e9493613e82eea4970c4425c84bb061a0c3c4bd5247897212ec923924992a20c744ee5247897212ec922c30f0622258291ec0532479490e02981f68ae31b4483e9066849715c412552418b8e147c2a1523f80aa48f629181f4a477029c0785239897e122c1e9523783ea48d62a192338e3e1b6a918c05701e11ace01983430d660302917c02b201548b60e58750952f2a5c54983f9154d) (ReplayFast.packedGroup 6 0x432e0c290caa207426c0e2915122054e8e1909116a74338541608fb8a73f376c1608e82a5370fd494d539d8572428409f817a8e6b075c39a85faa58f055c963539b8c020aea9ccc185063206b28a8c1c522a13116328868918894e5e27c872506864e5638086d4a72708dc0bc8092a5ab4b541275375830606040a9846708da05849ba5273897649ca6f3d35d17b116ae2d58d058ca21d5a01cc0391bce332401b8d049bcf00bc0198de69ddb3b34776820f1d59378e6f182c51de54e460c381b2a71f390c6e284591c714e3629889fea713412489c53878962103425f52dd8ca219b2951d2dd126d124e3158684870f10042498721070e4a8a0fac1bd202507560248dcb1cce0b1473a85190092372c09d81d5009a39ac0228ce3007e314c01281e7040a08cc10e8e6f1c920dd427c852100a607d405ec3370daa1b6438086a10d560d0c05e8074a557002c00491c7849e139415f5035804e13d41d7889786ea0d0a391c2a70e46471a0d4c185061e06a21aac48106aa4e1c9c4847f08ee40d4898938b146a296c0b1862305ea225a81aca63234e29fa55cc6510d0e16e48c34a9982c6188c55c4897a06a0e64143828905d90d569c38a9906aa225c23b830f20ca4124378928f2716286255cc2f52555225e1aa9387153211dc9c74555864621fa1aad15f1532225c9c38a9906aa4e3423b855527162ae22aac1850aa94e3e9c58a6ea71b0c741878a7686ab4e1c54c80f308ee0d52308c4330aae16542fa4355a2be0c74187831914fe0d5451d44938e1e4124249435585ea188c185816305da0ba486d90a3234e05541aa8611057e05fc00981fb012d4a8e25f848b03492ade824870f26f20c2c341859909252a669c38481156e11dc54c4ab7a70e457c240830f27112a6655b847f15312b660e18ad8a337042c95149bd937e26f24e2d1b51389465e8cb919aa2e745cc3415387834612f407981cc8b0b0e6c2c251b38692489a82dd08b25a5295682d8a549533469c54c515f81aa10049c3848f091606a48af91b2a717055422f538988ee11fc53e91a714c10e1e24784be834b03540d283d480830e1c020835f0a2e191a9c3c401097e4de439053858bda178c1e653838b5a1d5a9c0c5590c914dfe3108648910f221c03689de848b143c34f41fd83fa09121a9d1cf06a641c29bec33d06720f2a9aec45708aa0af29aad35526ba297a9aac41126a94dee5dc84aca6f341242a8c0d5035515262a88548a5b3011496c45498a9213c29bbc313066546d622991b4a6eb40ec2565373880229629b8cec91e36096c68845d78bce175a9b7c59508660f12522c417080229129b6c55b0715434e25b90d2a6d703548bd404f819e013a9b4c543068646a63808730883b0a848ff4399873210748d4536788fa296a9b0c47710094d7e23d8a7aa6bb10449ae49d588ee27523fbc4850fed4c76154931c98934d7c3ae47f7a6c2312491690930fee4c962409324a6ab0ffc52c47f7a6c231248d393611892424c3fc87f722a13126242848121264d54624867314ad0da61b48474a6cb078477a536388b20ec29b0d3630ea24d829b1d0930912246c2408672a6c3424c244848112414d56849848126a908fe0fd823ea6bf1bb4184535d87f229ca9add0d515114d6682b81e726af002c26b82bea6ab19cc5335307a0ae07a40ac8460a03b2d8c25646298c524c1c80e866ca6a7098c73853518a360d7a9a7c0ab269b0114960534b8dde1b6a9a4c16306514d1e024905686a3055c1a8534584ee4c2a9a1c6970886132a9a0c2fd1d1d4cfe2ad869aa673083491e472d80924b5a389c0e50e59069638986cf03494c7e2bc80b4a63b47cc09652c98b0e49bc12d82611e854b0e86a8a6ca53f015c011518fa31e0f1a8cec3c12339412e18990ca9117412c0d4473589b2008a1a9c35308c10a9639a92c3054a222a8cac18523291d5606a86cc809f0d543aa804e86a30d443aa903f009f47f402751c583f618ac19182eca34f0d2486d5151a1ea055486d818b03120d5401190c3234d1bd637a86329497107c63a4a43846207922b3c2390acd217e42f8403082a24aa42fc85f07f6218a1efc3df08e9279e3068e8c8ce719cc8a8928d252e279c23d91510ce6071c85d84c714fe29ec18e8a43090a296a521cc49252222b498f8a6e93cf19cc8a881c7251a11ec4f39297217647124f3c67322a24a3494b867322a2071c9488c4918ea11ec4f390bb26720fbc94f91d31496290c44f831726394a7e8568ac693cf19cc8a881c721760e9c0b189e7259211ec8e2c48505ce2a724f3d1510ce6071c62491c518ea058c94f82e713cd4cd61538ac093cf19cc8a881c7217611ec4f3933511a54cf62428a62a67714ec29c89d0a67319cc8a8869725194cde345928ca66b0a8c8d252ff8ca24c2a8a8d09322a144163169104a2a34cd423d8a7925fe19cc851866722a14cd686a8a84a6671d540bf532da12622ba8e0c1632659426e0e2815523820204995483f907e0b3c84d9292a657436c19c932aa6630a5c1964c87a516321c949532f82c60244996c2f102fd4cae81d90f4a64b11ec53c52fd86523ef470d82c11e0119ce97e9325212619ca989c2a7234919ce2448673124e454c8e9890e8ce71224339891d2063035439c467389124c4c48f84b3090a24640c2831d0c9e1ce433980d30eba)) (q (ReplayFast.packedGroup 6 0x13401f8e6b18a6116417f82c5017e1ab40818e650dae365473682b90dfe02bc1f081fb20fa39cc91e8e488a232d0c6439265237647840cf81970a2215d42cb86690e56198c33580d1138a12b4855803b008e39dc128938f189a0bfc07d81051b260f7471d45118a2247865a28251167114460cf91e10a22135c39580d100160afc950825121e94a8672182c51c6547866e582511b8946ee6438b431c5e067c6e4866b058e3982643d1f11687267c4158c8716862d6c5ac8e5f04a238fc0cf80451baa455406891cf00323a8481591af858a39fa5a1c25f04aa38bc5a18b41008a067c06891550032473c8158e571b920b147304c87933e20ac72a8e7104b238c402280d10032067c6e5804520de473c26b8e75057e321a87ace6515630b1473a499f933e098412d8e54933f397c1298e709057338c678825519c120a641489371056120c558482b86ba442c55a4829830e20ac414899f21ea46ec558499f86ba327c55a435d942e46bc463829d06ba46944cf51af86ba267c8d787f68397072c3fb51b3838642f21aec35d091224da1aec63123662ac40dc8187105620a4076835d237711dc55651b38c6220ac41480ed01b146be24081c9156145de0e38c74a2e71b2c388936a83571b240d5516f8c460bcc8d7514fa29e025401d81a0a17b03848b0508da26e11d2807c62321ba403c3225047a2de0f5a529c2f70301294630f908c949b466c0d04a4982be06e40709040948b423c9c34a3da52e4a32076c1b902be41048b280e701d641fc95040e98976459497940d9837231d406c84c702be410422480ed01d241fc51e4a418372057c0779040947b06e40af904101d22b640c3817b217a06824fec45108be185c913866d00960eec4fe4a39a3c245ca48ac5290ac522868bb91888fdb1fb4450861f14a2245499b9046922b1fb445089150c3e12245284977839242ea450ca53114243544bb48a191424e9c52648a194a6120452888a1147211dc23f8a49236628f251cca41096212fc390908b251628e2450c7ed08e62914450915181c24ea2522c413081a291451e91bb1481411e2408a4c8fdf057c2558273222d1fb63f68a4d208e29248a887ef122945469c59150a08f1fb423b8a4c8fdf1fb42418a4c8fdb28e4976935d122a4ebc345907b0ca219f43f687ef22ae411c97d53af88fa29229d3d3a7110e294a9d3c2e714714d7651c933725db0b9c529529d8afa0e92935c08b23160bdc0a9814d221e4c72360c6c10df1488e2868642a41302fc678510f818e032c887807d218641fc0ae817ca21f443c0c051518902294284dd15121364aea44bc4f9112d1b7683e9061209a133c36e44ab83724102253c32701de1a1425384ab07da11c40db5197a31a09fc8f440ed82c203b28b8d05d0af248228a3ce930b7e3a5284fc18722e142561ce907ea113057c0d75025801a203c95d847b1005402e15989769ca3054c06581a093b30a743bc42a58ce62a1a14dc2a512020a6614c89d90542220214cc299053622c2454c8710ce622a2356cce301ea314a039c7070d5a01ca725c3750d65374625c926a8f5f061c3d887af207537360b08752990f0b1473240af815e061c0784b1f963e38c25a5c25b1d692c7e72a825719c50f6e2bd83db074927ee0e59298925b08bc83141f187fa03544fd402b8056490c0f8900a91a708ac0f348d18e1e4482174c16305d1175e327831b05664a7486f45b38ca2461c8a285d70c3e45dc2d9866d119f48842cb48cd8856451a45cc695115b06f483d45d78ca2187c2eb90948eaf1d0432b8756913f0c9c88b47598de21d6484448938d26465a43ac16b03e9219619093a68e370c4464342ff85fe22b438d85ad119e219446886870c3e21fc84f830b112621d414f90ca910f06f485d486589022334345928d0912219238dc71b0d162334343848111a11c6e328930b113e1a0419391d310e91a0e812868485ff234c17388ac84530cdc38d42278c3e1a0a0eac1d5110e01c403588b883ab4bb4496408187520dcc1a14063844e08a4040906303aa2c7c17f8dcd169614ac31f8dd1058e3a045af80629ba32cec6e8406385a6018a5a5cb4b1c660b4c17d4b4b9b9a14ac163830305f6058c1698b4b1d02142c911856485ff2c7c72582ff275e3942911d22308e939468318e2d167a2cfc728850b223214a42b04dd180c60b4c7194dcd96920b4c9ae4b1f963e2c746e68dc705a64ec20eac227045202040ea8dd11b8d4ece2e093b29ba34ed416c8dd104ca0c146e453b5963a2c7c9d8c52b00c50756113808120c607549cf93b10a56142c2b085ef058239129d9c3cf08314ec631f939f85820b147214527a73e39120eac22703a90bfe3208e5283ab418c1608e2c8103089c724808105fe0b4c0ea8e6485ff14ac2878203000e17ea0eac50f03aa17ea040c0810c8239da031c7db0406018c23a40819b9638c4724822701020b4c1608e648103372c295820305fe02042b2850b058e39d2114c22708e618e429382df045205ec17f4527844e371c72493af0a4e18e42b0850f0a1638b4728c2c71ca14ebe2f78e52844f08e41138e488b5316a445753ad94ba0ff453852df8022002404b4ff185ba18e411e82fa84530b7c1144feba5be015c88b80f09d2b3fac74a84c11fe14eae0c681aea75306ec82053a782d603bc9d2c187036d) (ReplayFast.packedGroup 6 0x17c409182ae80e7014401684ff06e6020407e807286a7197c722422983a60294028869c843f017474481cf04b6161c8f5892d105502b602e81cf04b60954056821f18a6306c5f68c5a843f494c9028e6e815b1c1c626870700ba38f40e782551c62096c66e823b023a0abc02e87071c7a073c12a8e3100ef17bc7224063815a2ce459d8e3119ba313471e82370076047488f82af0732018c04d809700b63fc46e640638aae1454031405d839e096c12a870700ee0dbc1ba8371043e0174056c0ad03ca415c01f8c1a815b08ac1188c5280bb2ce459d8e3119ba313471d80ad046e00ec157809b25be025c8cd911f0bc2034402d805d09560a4c6e683b9032e13f210fcc8700ee0dd40e782551cce481462a40ad823a048c62c4077839e096c12a870700ee02b471881e519c502b603b80ad03ca073c03b80ad09fe0cdc12d856f03a6161c62f9057240a33d40248c1b198e019437f837920fa1ccc3928cdf04e233cc2df851f0a82182c26840ad80ee073c12d870719ba02b4716821f04e2390411483a91c76048c15785f31c8908a627f83430b7e15bc38140ad8e0e02b462681ef84220d4a056c3e10a421c1c0e7825b19ba01dc29b8e35023a0e646c982af0076447c0f78b3b167213fc2b78197033e41046e28229074e0ea40688e3b015a4b7c2f0837f052611d427ec2dd0cf60ca2114c055014a07bc19b81d304520d0c2fe86ff20fa1a7482681f9027204ec73e82cd05790e6601d811d014e466c13b8feb073203421f0c707039e096c66e821f806e371a03bc1cf04b61c1c03b802d006e391c10f8255045a13f210fc2550bce314a03bc1cf04aa1c1c03b85211c5e01dc2908c510e0e01dc290851f19c101de0e782550e0e1f6471787d918a21c1c03b87d91b26051e1378e2c80ef08145a184ff066e073c12d825503a61c1c052904d1b921cbc39887330e021aac1a28343074e087c627805100ee1a740a383e10436391e66e8dc7833e37121f0ccdf033e371a10fc205039e09543838e311c920f8410f80f3249e314a6e4c20509fe150c2df8dc91c5f38c4724821d1ccd37266288ce19c5a09c47204c518456086c7264c4f98a2313c10d8c4c98a308941168e2c968713fc36a8b430db51f661028353039e095438384fd0bce08b411b8c868bcf38c41188e6689fb3134629822b18a90d4e2908375005a13fc9cb87250b1248d20e7ce590bce396c1a987071c5e161c62f87d9046208ac628899f09fa073c41547d99cc213fc1b7905703ce002c024803f09ae143c6e48c511cba019437f907d0fb1019601b80648bcf1c1c81e8e2e86a71c1c71783530bce0d4c3838e2f19c224b472e4ce18e0e38bc9a391bb18a21c1c71781e91cb637240f28ce1206a1bfc83e90570016414c0f38e6109ae39643ecc2c51cae0af416682d31c8e07de0298521042207da1a9c7071c5e161c4cf882b008a415c2c3899f1056067c3838e2f0b0e267c4158045237631446e484fd1cb641b41a9935089fb1c1c7178587133e20ac0228e55239e398427e87d906f21ccc8f08e58a3d7143c83751e1840a08741198e471cba14841ba85cb0a851f6601487071c5e161c4cf882b008a473c73084fd00ca0dd43ec8e5ca3771c1c7179183046239628c1c03f20ad3fc62ee8ff0a23f01640b980929fd709cc7f540638bba0e04031847503de3fc67f8829299db082c2908055246d1c0e381858a8e0f09643838ced1cc139b633084ac9b2b08e431f830299db199c731470784b2161c1318ce1033e0b1c3834c879c6a096472c4c5fa0a614648378c5f133e08ac6764c5f905608ac6734b438e021c7c1a185890a851cae25a84b90d351c1e9038dc88aef011c85585768a2b08dc0bb8302839f067c6e44005800a1c1c12b81ce800b00142888515240a317412d8c508a2b001428885150e5619a462f472b807e49fa383ce2f04b61c1a353d2e9208a0682002c0050d4e096c12b87079c7e19a472246a7800a38bc0e7c2631cbe19a47314005839e1a9c5a185110e56001428a88d30cd619a436bc92d0c95001612d80050a32234c745400584b637548c18e9900ce3a8400284590a1e0bfc64380bf223e47ac115817b13c601ac49841cf9cb22d0c8c18e5b004e144411588d320ae134c28785150a321cac0038e5d1cbe39846e48375075e4e5c1628e471cae0b4c0e746a78a223654353851511a63962353c5111b2a14545a191830cd61a9c4698e868d4f14446ca8b4325d61a9c3348dda8d4f145400288d31d1905163538069a0fa1c92002c3370146074c013806708b20bfc05f86d70e0e234c0c1893100d205140024d958a22019c3958ced045643441814c879d423a646438dd508b22a3c05f82fe99db3a2c12d8e5896872d0c33586672419321e74e83751d312d0e28890ab0e571cac024869f0a2a415c1158e8a8e57012412d90570bcf08ac72c4511968614441f089c50a2a1cac34f804d007e179c1298dc91cb63144080866b1cc2116485582fe8bcf14445a185e70cd633d22f3c51107c22714395803f183601346758b430a2a1a7c6638459190e0bfc14e82a1020a33b42f38a7a990f182428a869f215527164e28ce104a233724e2c25d04a638ba395d1cb1685179e2f38cf687c314445a18e5519c6095c71885150d3e06840c492b31b9619a4957866b20e208148558e75000e)))) (q (q (ReplayFast.packedGroup 6 0xffc41a439985e60e62416c339244e20f2400c339244e20c23f1c32510fd1f66159830d1f651ede40087d90fc649d43db47e3a12620023f0c43723791f66173882c8f4f381470982c11de51d7e25d816b257d16860fd82ae8b3f340469482591ac1133e2cf84cf0b41087e2b6821e80cb13dc1ba80648e7b08c496b40f781ee306a39bd2d70c851cbe19c92268e07166c75246e5a3da17ea34ec1e11dbd12ae939866325050c4e076831314562924241890c86271ba418940a58d26029218ad0df0ebe1b94167431381da42f44fa8a49090623fa0e1c66b0be903b6189869d08b603b40e1875081db070c83a86f501da2b642648901090a12ac18a8a308deb070c85d44ab946228b450e8c6b1429116e39783130d3a116c0de88b90d16240434b84b501da1c0c0af92f30e6e12ac5188a2f222e28f415385390616289c30686f48957240418a8c7507de057c076836f0d2e12ac069873d145a1f8406c841f143a166c8234703917203b424384851215116e3978313037a22e422d93408d3b0c4c3978901037a41ec34582e713f10c4e38183128cf71a5c85945e7886e45121bcc68b205d0c4e1898379038e1a721bcc5e70e5e258c1bc89650cf625c434a9145205e10944b4869510de1ea43d389010eae16cc4b94757854e0c5428690be8cf70c4c24481c711bd179e0e483138e5e03b483a85e70cf61fdc83a80ed0626121c4854313a68641d451680ed217648b44808a3118ea2854189842d18d628722f3c72f20ea03b439b8c7507de131c48090bb20ea12f43ab89630fda27e44fb85e70ce627c420f89ee8eaf03b483a867b217641d40768485226228c239ec48501d91cde242889886270c4c18b89f88e5f1b1439746298ca218a2397d15312022704849897289230fec2cd84910ce11c7607791408e07424c48046c585ce240234ec48711bd19ee24289708cef12b41dc91548ae7188c17985728c1707243fb45fd864e477a2bbc2a3066915ce34c93808aa3100c2f3450da11613462cd86768787024452940ed8a1a13141e184bd266e134450b8577266e489451784c501da285a268c3c30a1a24049489289244a13142b985fd0c161544268460ba66e03b22fec9011426223c5078967054e166c0af9117208209cc1448e728ae745dc1f785731426223c2f38a0e8ae745dc1f79337097a19cc26884bd0bfa41d42b945fd8bce41d450e45e7862e0f822bbc67320ea28c2076cc7507de4a4483a890101da28c44b88a1d0622193c0af859b208219d406990c481db41d448085770fca1f8c07689728aef4a441888577265225a22bbc15f147a4104069929b08f628622b9c88f11362264448867306224a6c43780d30adf057c25545518a1a15448b3847b1445154651e83c28a37057c07081ae8a1b0f0c83a8a0b147a11ec50243e1a2e615421e1c3e10786131c50443c3a17624041f083c3111a4cd450643c387c20f0c3a88a0087870f8448084bd20ea282c3398965110e28341e1933511190f0e1f09075141612f43398965110e28341f091b307850f861f0850d098a4a444828c7507de240c85d890d0b364c9c89e450d87c213144809289252231d483a90bb0a1a0a9c28d8ac1142d146e480850d054e146c5608a1e8a3724041f7850d0a361224518454184ee09d49c8451b8a361bc4153833386220cca28dc59b11a11436244889889fb432433a43e1a2ce0f82268d07514590f864849075091228b21e1c6e913d90e660b5862322b10de64b790a512c90ad615a938c86a71c1417543438dbe1b1218cc6e120350c1630b854e85bf00b444b42159e62085479542298c3e1d5c32441cf807a056a056c15f037241040c38a4d02f50296913861708be26fc321850d21fa05644e44077a0a64c1a039c07307f22842039ca0707e62802031c4f906e217141a191a90a8101762b985d90b2d016e02e805b190d017602d805d207a3a1a02dc05d039e096c12a870700b6018c675903703d1018e83781e50a3640e202dc06316722cec7188cdd1c72011c056805b1c760f0406883530151016e056804716762ce40398c4d046e447c03b8e2d00b6025c1bd847505be4bd203bc2370732364c1578047223e172427a856f014a1cdc397807706de4b7c06883a70b1501de02a8521045207e436d86ef24a201dc72042298a4215043188237059a0bea052cd9300aa148483e871d03f202949288e40814b16b413a8e37036a0c6c18c830d131501ce2e484f506ee01cc6c980a504de38b40a382771c81051e28f854300d21cba052c211028d01ce03380d3014a014407e8072815b13d4079811d021a048c6268d931c76029402885c900e701cc72083cf203e02b406b4073989a364c1bb807304e238b203bc5df1c8901ce29082110a8648cc826406380c601cc66e8e3d00ee38e210fc5c10a460f3c06b859d015b1bbc35d40779c6208e40568077055d04e602383c322a902b67188067027208e4056819f0c7e4342056c50d015904e62868d95015b067c066857680e704e4735873d19c501760e7825b04aa1c1c02e80ad043e01cc09c8ce323d639ba09cc22b125a07946774073805a13fc19b85871c62337471e823906f238ec1d4837301021bfc82f871700ee0abc079810d1b2601cc11493b302da04e472082751c6e0c1471983031b2a0afc32086050cd9087e10f8c8686f3) (q (ReplayFast.packedGroup 6 0x459485d84c686f30a8c0478315013202540de87c3054e2b048a987ca8547023c1e98099012a21043df82a7158210f2047c31507a6026427e80af07a21edc27384e108760a8c04787bf0eee1f340dd85bb108e1a6c381408f811e27043b542a38ce60a8c0478775098a071c2448768862b0f4c04c84fd015e02541e887b7062a14ec33982a3011e1db4898837885471ddc151882286f3023c3ba83790f0114ee29d8561a3a61fb229dc0d503524124378830f054e4a4c9bb87d6862b0f4c04c80af012a0f4429d87ed0fd6023c3b682a715820c5229dc095061a110684082cf8dc20b3a21ed275108d10ee3bc808f10810c560078021003a005c3d592750fe90a8e066883081330f4c18a84fd015e0a8c04c843d0876208c22088470f9a19cc3df4441a1aa42743df443d815e0a8c04c831505b702543bb87b7003a005c1738847097218ac3af92bf0f7e0734078830f01aa365c16d8d9885470c54057809508a60cec9129019088237443ea8777108e0a8c560431589fa02bc04a83d107a60c54912901908821f543bb82a3087a46943df443d8976057c88b832725e50c5604c87eb06720cf49b78823061a19cc3df9275062a211a04cd28901310f4e24084fc81330ce4007833b002e0f4c21e809889fb0f4404a853b10861edc05784fd07e914ee04a83d1015e4294047877d0f6e212c153853b0d16122c429453b812a0f4405790a5011e1df442582a70f6e13f441c902f115a209c3e383970966035436180ec89fb03a442183390e9e4294047884b0efa0a9c25587550f8d12ae456865b24e5122e32783110b3613f2074c33921b6120c3d040af87a203a405744378f7e19cc41143f588ee20e21ebc1bf23b903a61eb8095086e122c1fa83d1103a03a424387a087eb14ec0de83d125e21edc1fa916501d212ac24287e70eae1dca255c81f090e1e92074c1bd01d10fd693984e709b212ac2cb80ed07ea20a440f85890a72197c80243f5853e4a2c2cd87610e8a158440a83f523fd15861fd90ce8a770f4440d84851095122e21b83d7012a122c3e190ad109d122e21b809507a21edc2b088530f8e14ec24545618ac212143da4561812a10dc24290ad103d14ee3b18ca1034d10de04a843724ea424c3da443787ae25dc21b44c99e36362412b8f74886f49d499b801707a21edc00e80f125e21a2c24387690f0a1e7406a927d1b810f5e1eb84370d2e1f841e88487251a12f43c987a10ce622b43c244c785ce1f2a074c15f01d110de1eb8437012912fe0c280d5017e0a74445443787a2207425e84370f6a19cc3f08814886f06f48b287e7061a10dc34883271d2d10de173881e87af0f44057c0af103a120440c40af88fe0f4424288428133024c1c6409587a2204421b83d7266e0f5c05787d101321dc43c6806b07a2204400b800f012612fc27084d9012a06f484f880d0ac20c0429d8c9087af12fc04c8771098e0f5a25fc0990ee20f4440887b70f620354244878d097e202499b8739102512fe24484bf0f1902661e888911012026437a87b10c16204204cc3d1112220244098671096a02640af91b325e502663db83d11022224440488130ce202bc3e8800f09ce138426c80170f1a1324406808f0ac216ec29d859b0ff202640388ca88ce343543d844bf867212fa057c3d1102202bc3b886710f1a10dc40884b513f6072c3d8815f266e4bca338c3d1091220421fec45d23a21d3a057c3fd07ae19c4328868b07ae12e419e8453095a12f440680f307a220443db800f09c2136400b88050f5e02bc38880d50ffa3704817855e900b12e419e8453095a12f429c87f9205e1ff4388c00f002e19cc3d7467190120ce4338880521b620b2338c47710110f5e1e88811086e20343db83d11022204c2cd864f0ce21d8438884850ff2100c89083d70ffa035426281bd0f610ff61e887b707fa204c44b90310f62131e0de84c6912f204421bc48110110f4e19c833b07a50ff6448809510110f4e21e936c812b1a4407987b7001e005c946878d13861fe404a83fd00da0f4c3fe8437194d0f4e3db869113861fe41fe83d3115a1ec21e9c18507a522461e8888f89022042446c0d5080612c2437c18522711e9e3d38e050586378a418c339067a4a02416c4830f1920860ca84ac897f436c9b043d1897e0f4434c47219dbe3dec1288f548d9709d433f4699867220249139360897f327c1e884bf11721ec225fc3d10f6e12fc326910b0ee119360c29308897f0f448a284bf0ffa10e43b844bf83460f443db801d002e03cc07887fd01e61a540078017205e02543c680d50d2a1fe40368c3e89631b2c388917a87a30f4484984b087a30f4443784bf11721e6a25fc3d1097e12ec93687eb111a42bc42344bf838241d2258c7b707a21efc437878509621f0c00b801d001e008425a926d0f560c3427384e122ee4cdc1f787cb0b760ca42cd8e9489631a6494643d18c9a0ce41e8922708ee1eea245c31109a10f4618787b7111e0ce4856882d0c3e419436590490e221c848af847707a212fc913909710610f4619c848b0962436c17f8821231249c42cc83d1102d20b623b882c911f21bc19c9227111d193689a886f0672489c326888f88ee1e5a326d11724e60c2c3268477210a20b2446c15f250d1d460e4875090df424c19c922710de11f43dd486f8672489c45c8c0a9063) (ReplayFast.packedGroup 6 0xa162288457043f05dc0e7420386ea1d8a0fcc069171d07460e88bad0cce2eba0e8c45508ae0b0c15f8b9c827711542298509236104161b7837506ee2e848ce8ba280a3014407d807481af06745a0409f88aa115c15f4081894211448c7835a80ab00ec2298457014e4a7a000c5ed0bc6176c2f78285010200046a28fa91f3e36d405080f9079e01547cc809f01ae3b5c341905d0791035e92981e9190208141108051066e3cb204fc0a1243e320402880d70d6e1a8c04f8ed703d2156c836409f8d0609e47968209247d01562f785db0bc617b41428081000236d47cf8fa9079e351407c80a10b7a0cfc01983ab270a027c9298ed70d06141c13c8f2d00aa035c35b86bb20be1c641a384770835027e6a28f9f075636d47d483cf01f204c464088c106e62c2445b4001810217bc2ed85e30bda0a140008db31a82096c1318f491da6417492980c507d2041409880f5270a3e5c1d788c1094e08cc6d74001810217bc2ed85e30bda0a140008cbb04b6098c6d48d9f20ba494c0988c39020604146d893850a6608142534001810217bc2ed85e30bda16f40008d4704b6098c7a78ed920ba494c641809f1f3604160f4855b0d41027e07c80a1075a13fc1b986b28003027c0008d1504f2349412c8cfd0a1e494c11081e90bf6308c69f802501fa15aa000c3cf075a041407c80a1079e035c00083ad02761c54060c6b1018104ee20d847f083104162b686b50d761ca4377859d099a162a04fc3cf0ada015429183010b3a1cfc35181f9059a027c07fc0f9043d027e10285811a7902062f785db0bc617b414285bd040609e409d809f04be020432d8cb71a1a33e407f856d079e417418083e9052e083429d88ab183a19040998a7502f2122448e40818bda02046ae8233094d0206929850f0bda178c2ed81d11972305c660869f041a014c99c81051966417436a86d900521c04355808100ea32f41b786a083a317bc2f692530262176c07f81d11a3e30c410684cf0466358a350c3c920d9133e2ed81e9270a35cc1d4888283a303fc2b681d1099d15ae1d48716899f0f3c2f785ed24a604c42ed85bd060241741f4888504663462180c523247e4d2c2ce409f9af6361468e8cbf01fe0f3c02a85230602494c617809f26710c0629180551a16081c91f809f8db21b6c35c86ef01ae167404f856b049d04ee10182790bde176c2f185ed050a16f412e826102763abc6d28f091e2e015429180a101f20f3c82e80d707d21adc35d86a30dde48fc0fc84cf040a0a5c29d82cd0cde22ac3208301065206fc099413b8a1e1a7c287813b20e10cde3f0923e827717bc2f69253026209e42f185db009a4e1409d80031956326c61e80ff07560f3c460905d07d104ee09d81d1840a418a09dc04d004a1f9c6de8e1f1fea3ffc79c80a100aa48fc955833703a21b547e0813b0d411f9e08085331fee3cdc6dd933900a602841e787e18db21ae406b453386e60eac441855b116d080e2f785db0bc617b4142828f0fa214ac28782210bf6001c10182d90fad0a1613f82850a661f4428792530fc21fac3fc87e70ffa1a7c66c47fd84aa1a7c66647f99842095461747e7841a1f9a3f5cd1304aa34723f3c0290fa21f9c12a8d2f1a6a4ce436a8701010240f469647e780a600a43e88d7b1b0a041499c86d90d5601d41b9903d1ae11f8629987d124a609841298f6b18ee3c947b880532672083436c86ab0ee60dcc7a387d7046607a2299c7e11a8a3ea47cf8f2d0d063b5c9298c8100a640f48318f47040a0dcc91e85330ee51f863f3868304b63d3c75a8f211e92143c929869f18e237c4014903d20c61f847a347e79a8e34946a08d1504b233f428792530d3e308c6678029207a418c69f87e1840a02049ca923c8faf4b2493782531ebd1f569648f8a8fa31f4412e826104a63b0a3e8c7cb1a16094469947cb84aa097c67d47c384ba09845c047758eea29b23dbc3af17e51ed61d68bf48f63104c20b8a928f5f1144256477d9e7e401c1088cb08ef329742408a608eef1ddc207840b11751dde45b841715211dd61ae8ab48e771a8c39d4773804e040c03a421f80aa087a38bc08106e6417c38b93b2843f028410f476d938a2c7a1acc359235a488a2d8c5b123111dae1ba83448eb30c5c3ac4763805a4e5a040c4ff01011d860e28e508ebf04949c946118d261842370c4570dc11d5e16882ba887f10fc047473d807e1cf205bc0b726351ce6875808e884310840474711811e26f2361c2a10d851c0e11e92b8883b103c20e46f5a2ae41ea370c46725511b3e310852b0c911a4610082ec8d07098c12b8f4c8283050482c467984be098466e467185820b1478f45b58b6a3ec232dced304c2341a29dceef04c2340210ac2150a763bb210ac2151d5914ee103820b1f1113f625d84ad08ce06c2263ce2b1bd90fce1f988ca894f079c82b84d50012093a21ec501245d10ee23384ac87af02240bd43d3858239e21e8c16b23310de626b904e862b16e425342db864e16e40778a39094e19e434142a38ca21a2434041ab82be0f5a0d4c40307c102be0788290815b016c7384099817e35ea04ad05505ee02b203dc07b0355023e1e9809909fa02bc04a87b7062a023c07982a301aa06a4367876525160de416d9277108d0de61bc81c7262612243ce4379898a19cc989882485470c5404a82a306f2))) (q (q (ReplayFast.packedGroup 6 0x226617a90b4907b20f441d8022912f023494248918202399a442c50f0a32191a441c3ed011d116e22d8a64899706f4265445b88b62ab4849899911062aa489a84811555220e849899908b6221c556445ba12626643279083147e116c55488830372120c49848838c9e420c51f909322ca2662429c16305ea4ad222dc45b05fe42b48d9899888b703cc4e08999180e0a7422d44d1863a13420e0c1c102be05ea425c25b192521067068ee905823eca41ccdf91f1e0b147bd459f8f4e199c394410d821a3d7c2cf82571ddd20c604784b7236920b67308e4304a239d2415c2c71f0520a65908b6f058a2e1a413cb7116460b145c4482599fe3b2c1308ee490473a9c1638dda903f361c1628d548fc31f543f0473f867a1cfa299c3750a650f9619d833d07ca023a217c33b067a023c21791688ec716942fb407380e6286c507840514051cfe19d8763011d16962d7808f0b49083e39f820f041a30b239fcc1f0432346a303cc231a2a08446a144ed8e7e378215bc4ed0c4e008c15b86068ec710bc1f345e38ec6178a40ec0ab24d1206e02d8e8a82d346340b445e38bc63b3240ac043008a1e9a35ac163224d189631286b48ffb016c40287fd1ce1201602d8e5e8ffb094471f46798ffa19e471f825d19e11ff6718935319c50f1e3e883c68ff30f2c2224343807e494c8e7864a85930d0c16443fda07a0ff23f5c31d12d51f9e07285ba8fc337cc6f8826119991f5e7a88d3704c23dca3eac7d504a6096c6ff47d5999e095466c469f8d3e135c97447b78fae1f523dac25104ba34e235cc6b91db90f1e1e387738ee6098c5a5477399fa096469246b58d6a3b3a3b1d27b1d720954777473f8b9609546f54729a7423bd238cc25f1ac11c5e5c1826116d91c56329911b0ca91bbe29485648dd7195425646bb9d9a37e41608f7a8d733d4c12b8d4a8d6f3eb41318d4a8d6b3e4c12c8f448d63344476e82531d911abe1308bb48b9f027c2e7453b8a763b32351cfe70d4338541638ef48d07135426b865ba236093a32bcfcd1c1a0b1c77446258c4a3bec1288f628c4b09548bc461b9fc647c46b342218442418a2ffc2bb0572139400c824e893b127433645fb84b237fa2f1d2791e85173e0a084ac8b9737cc6f8825f1bbd167614a920f04be09746c4458b9baa375c2df8dd28b031d0c2e745798c3e19fa26dc08503050f1e3e88ed71e9a095c6a243379aae3b9c12b8f5886030c3c1868978849702d4972422f933e20aa09dc13b045e3aec12d8d02845f098c12c8d2a827735a477d82571ec504362cf825b04c63ae2061c19b202503067c78ecd05863dea040c74f216e42aa03cc8bf153603544cb402f88ea15e41e382ad022a11d408c810d0222114495f8581074e09a406b80c3005e012c040836f072241dc0b6818104de0444079845702762ba4051802700f203043544079866e01e209dc2390c82136c8f9402f88a20464088802f018741ac0f4822f072100be137811502222b440178115021a046425083c904d2035c05183a701e6092c09d808106de2cf40298115023203cc5aa8b3906020824061413b805e09a406b80a3074e003409d8b3d00a62d5459c830116ae08241bb80c381864c343b9424b874e0c0401780a301861abc830824b16b9160623a8581078d0c0659c825704d20c022c0c115094a043408c811122ba11449528080878f045408c8475078e2d52299c2110a650f1e23a82ad0af2043408c84a1078e04441c6811518ea2b445a9837307562a4c54880e5151915e6086811515e115ae30786068a67009c981452380b633c472f82571c7d142e287822f0ac514267b58d7b04ae3c22014c0530e4a0ddc01486d28a0f250449e847708fa251227fc6570cb2426431244cf95321fa2266c1ff05d9106e0a5860d1c250fa61f48c3a8833002c04b43e98a1619221d6d0c302f50d6e37586f0868f05ac07081b6826b10b409a4105820a1edc5fd4337972e2e2c1048ae884830e148a442159666302422c8bf483a3076c22a84530af2435a04ec46508ce09f414082ec8063090410a809c805f00c40178b20820b0eac3da40d783a22d9c082925303a22d9c082803f06022e6c250845508a2115c5d383371742035c57c8347175a2e7c1428231164a17fc22c8ba907960ebc4f1820f058a2e3c5ce82d305790d1e22a845108ca146439e861b0cce1922082c1d116ce2e7c08281f98466418a082cba7020a07445b38adb08c640f45d0838f06ea0d1c33592eb175a07e4592434797422be41808b9b09422ea41e5826124b907e656d81d116ce2e7c81e8ba106ea0c045cd821908a2116403289df0dfe08740fc410586022e6c56d821903a22d9c5cf8045020a07948f8819f20e2473c81e821d17522c942798bad17422e3c2e580650a4246a42a1433f82b6066c0c041eb846607aa180c1d116ce0c0482981d1067e2d9a19bc1d1207a2d9a180c1d116ce2eb41808337067f08ac5cf433783a24d1c5b3430183a22d9c5cf8301174e143c4694301964a07445b38b9f045607a45d0845906022b6c23184670a6e0dd41c7833702f60cfc0f28af8867f114450284a101760cfc54783c7079604ac2f582ae867f02fc0e282fe866f118c1808537071e2b6c5d08375094211440ea8b41024204ac57c8ba3078e0eac547430183a248145b3413b8a4a04ea082c4510209) (ReplayFast.packedGroup 6 0x402c3068fba808f24cc334865f0d2a03b45558046964312d454891b305f92aae0c381bd096a29b454849bf8dd22aaa023c6970d2a2ba44cc81c9053e1a2c33489a50622011c4ce85891d1626fc7384999853e1a2c34a89a506220cc437886f30e122c7c28689991496267420780bf0b123e1c84249998d2a1a2c14f89a50cd213040ce829f06220cc43788b1f013214344cc899c934b46944dd450d862214344d2499da12626724d2cc0713492c7e849887a95d3424c4db4aab93821fb254acc0711d9011e9448669019a10e454b8137025e0f340238273207a04ea499ca950cd2197c0768aab152624ca568d05d02192ad68b287ec952718c425a8a9292671a5c555868b0cbe19a43338631096a1994944860b12662ad42c48ae915a2114463a83fd21561d3c0408a8502b244a426a824b021a2be6121830295a316245684af188f626ba574c97b05fa0ca47e54933897a1224499466595561a2c3348667097a199455a86730b122b6c05f8ad119e2067c8554adb8e3621f2568c2e71d4218344d74ab58c621c6c3ba4ab3832a1ebc82e85228ccb12f43458ab30ce60b9c3324ab385ce2aca499c8eb0ce624ca555c68b0c6212f40de82e70eea19cc24488ee8133103c2c4809895531bec9474a958d1603b417387d18c622a5c32f8669096a2aa45558a950fa12aae0e49289019a10e41e68047207a148a3e8c7d1098a424c2428996934f11f417f47d1952e19a433384c1033a066c1e68315079240f482e87d11556424c33289af134e2ab6306814b08063882555d1a510f92aa623d894295370a745604a978cbe199c25a874f21564c4463a83b5032a1eba54ac1bd1527061c548916505f92a467458b4d25ca016a547c29d180d2a360b1817a950b067c98b4a6d93820bf2532c98b0ce629b24efc9df11c1212e4258c2694a3067c291484b909631ca526c1bd18e928fe62e8c4d04c6306a51ecc1d185e09646104a3984c63572516ca2d04b2095c6c240fd81fa33040818dbe946f3dc469a82631d8928b678b825b1a1903f607e80f51af9288e8c281cc943f0fcc46a468d805a1a3250ec3f7081a29c21f8ca97153e2abc1f88aba827f04fc15c49ff951a27fa50ac16527550f9e19d833d07cd284e00891b89423002c15c4737807e1cda3a9d1d721e11b76233817e8da343cc891443d84b21b74368843c80b301643a94883807e4b5a31cc639223e43bc441402780a6009a507c49b0a511b2e30f86cb230d282e139912a8eef462413a887e86ef13ac19e870b06ed089e13b8273044d105620a8776941315bc1948292940f40ec3d74a0388a211d24ecc0a101ea2802458ca691162261c539818523c5231625d908c917b44dc820404d808a01341e540618c460be202fc0f100be018245bc1c923b519f623284a30cf920364ec880c804f009c03a4883812e373404d405f80be03c21bbc33b110501461ba8050828f0ddc0a347b182ee486a028c02d09f201448f292408817102c359c40d0f610fce1f988c48757040c1d586b2881722dc20588bc940313d41d78e4a916f231420888b693ff48a454a8407154927ee20388c293f30c441868a4e93ef28dc3748a8491e715041f6406f90ba246403788f293e30b9c4cb49ef890e29824f6c7690ece16ca4f1c7830b650a961528a6893bf246c3398924918f236c33988c6939330ac25649c780764552352c3970d4917ee2fd831d061e2a222fdc987062226e21e2c775063a0c444bf435f84c2372a023d05d078a0f24023835f09aa2b8a2e5cdcb1b8a097c6ea44ed89da172c12885fa8d93016c6ea44d18c9e4c143ae84d08d4b1a943649138938b057c87649bf85520c0a4dec26119cd1b3e367900e8d2318b4348499f9a160b0c6aa4999a42e19a418a4979890a229a4b9c989090a25f20e5ca7d03960bfa038c931110201c4453493180da01ac4e843e387c611d2266c62d09992366344912490a73e141608edc8a73135c8fd44918a7212423a1c29d053e2362332c6970d1626e22e8c339011e1ce43a78665242d12462cd85d10e861c3c84584908f9701b403788fc8057082401543db89420f6a3b9c62310a51dae3b982610f951a3627c876a8b4f0cec498456b8c3a15aa1a3c321068d0fa623983e88b4746242d185a70b56023c65140bd804e02f22d9c68b0b65051e108814684531a34114496f838a443a356c68d14a113ee27d8cec81f7076c8cb40f7986e1ab407d80f692d30354445424383f60aa41214967a046134233ac64f0cea408c83243ada25a063a1b4c4b70c5a0da20c7c15f037e063c1d6493189b213ac498496586760cf444144ff89fe271a4b1c157009d25161b1838c9283105485c451b837e146a1f3c3e7011d24f604791f29263169419e91b7011d109e2ab84269213416c378490585e61912174c62305d1240e13782ee82c3058403e818086970f341e4834b22b51606201859b0a1a160218ac41f21fd06d63158325172505a619381b523d2023c0b441b5864e0c5407784730369234632886848e830bd4047868d0c3e12e42ab863f0e82294422a82b906fb004c0ae89fe80c7147c03142b586fa0ad2465d2210c2a19b2385c5b9011e426220ecdcb1c0613046fd43b3883a1c2c1d94497892e1be245fc161030107560ea91be891b4b2c225435b911a4652183c723065e123c246835b060d)) (q (ReplayFast.packedGroup 6 0x4a426a80de826b1a544c44109853e103c05f83310d820422087d3910226293207dc03d2391037e12583c6819f061426840c7924e172c42e810f124d017e37488a2808f1a2c06380470d2e017c4df8a88818f017c0238697130e011c34b805f097a1a54543867314d22a5c9af405f8d2a017a059ca2d146d017e02f80b30cd2197c07680c7033e070455540c781da29b40c381bd034249cc88b856f02a6053407d83b080bf02cc0238697096a199c334865f0d2a03b4067805f03924a2421f81a9015a04dc1818197019a032c06388750b120aa40fd8135221a06b483792c109a613542dd80df0ea506b63fe905d15c6485425684d509ba157c2e341a98d2a017c0e480470d2e02cc33386690cbe03b40678c75152e1d3c85190ab07fa05648948af8826f072494484bd015a0c0c0d4822b026e04b41f7842d0872034c27480f5035a072e2448988835b182c18e81ad14e906a60e4928901da0aa409683c7050609fc13d83db048502b625e922d015a03d65328a8a815b48b443a9177085a4a2407989730c16072c0c284d114e9017e34b80470166199c334865f0d2a03b406784b5097a02b426081c7033a06440cd9311060620c420d82a1013207c407a82390446017c25441a5a1aa25fa02fc0ed08360a8425a831507920e741cd84a1072a417427e805f1516262c53f8a770c1a06140d2405f883607d402f898313122ab44c0405f883607d41e6844907220d34237836506ce017c2dd82b705260d2c18581a90ffd13f627e8a8b124e29fc306814b1c4d13f620d81f508920f341c8834d08de0d941b3805f0b760adc149834b061616043ff4449891227ba0fac5cb03e903d607a92e5078d07c6181903d04660f341c984fd13bd03d65de8add02062bf2056c697008e02cc33386690cbe1a5407680cf096a03d40cf81972156106c5468303015a08ac11181f1089113a699189248893016c3a441f1a0ba099c256846708ca027c17740ad8542065c25a80ad168a4b9207ac697008e02cc33386690cbe1a5407680cf096a112418181f1045603d455990aa81eb033c22483030456106c07a81a103161d2425a805b0b16093c61583c5a73e3a041638e3281eb473488080f50b120f14254d2c312fd0f16262852320ba093c1e584d5232103d690480f5078a0c5407884e883e303b432f86690cce12d40f890ab07fa065438683c683e31a5c05986690cbe03b402386670d2a033c22486fd207a106c8f78589110a068425483cb03e122160768669008e1a5405986970cbe199c06784490dfa40448e6824f045d1bf633c80ec889312d40b182f102f60a6c1578195268e2c8a067c2fd065224ec0e390a3019e1d4443a85891d250f6e96a84d523e9033e17e917707de071c49d832905f612d420d8885033e065c37e9213015219dc09c84ad019e011482e83db0c4a08e4111838f14120f74224488592760ca44428239045604ec13591471d212216194893b0e9b39a4674810118ad03d67498c5d19e209cc07a47499c7e3a841638dd489fb250452b44e9947e03d467840e1818e032c56c81bd01c2293445e812309d1106e459847b05fd02ce0598187037a12d4334865f152203b207ec88520dd02ce0598047065219a434a80ed01fa13f420d88b51516182c4c540fd81da1a543348667008e13040e381c9033a066c988896705421d343a4827504ce09cc425810d01fa24b42e085bf1fa9106e63a86690d2a03b427e8667008e46ac20d819f2156259c21c8e8b0b1221d6535860b12fd106e0768669008e106c43a4891915222ca43ac30b0f6e092413f812d10e24b4c0c288158c9e312227ec2a11cce106e133881a83eb23840d4891c821f23840c2810e83e3116c23e891a821f238448c891d0b3607c2059c41b037a4e440fa846710ea29340c384b50cce19a432f80ed24e613f409f905d0166224408788150ced22460c381a1021a075c02491368c671ba451a44b198aa2244673441b808e12c40e381c9033a066c33386952622259c3198a8b14fe106c493496791660bfc20d885c8c6718cc9628c8d02063562319c6330b960c7420d898892770c6c92b8a3a8e9b3f5c64981031ac11d2663e8749020634f238dc269021912c625a86670cd2197c07684b121560ff40cf8195021a1c3682e87ae89631a54333804709621c3474244b189622a2a386c633063a11ec4c444b193ce29fa0d6c185096206b2319c31d13050c6e18e831a8b970c7447041a588064e243a686330b7e06922c5c5cb0d922c7411c920b0b15069e4b381a686370c6c4ba432d8eaa24ea07ac0f51b35011e02386970cce19a432f869501da0cb40e091170ade49cc0a9819f029a09fc1d8d18d04e6075c1e3432da1464cdc38d8933053e0cb491687750b12229499b922d0eea45dc216928907de182c5648aa3157a12cc1878341072e0ec4874870c865b4cdc851871b065a229657889ba865b1c6c0e3832d02c605ec0c0819f05e24d1c1578678865b4cdc499829f038e25ec19686f120922954824897b097a19cc1ae84c5149622949cc848500f122964529379148d24ce84989b88e371c6c85181c7266e12d44998aa1136e11ec4d54aa1a512182c5628479154124ce851893302c605ec0c0819f032a0bc49a3829b055e2c8e1e3905d095a2dac5e1826315f924ce2fd939d06521fb418f89b71356) (ReplayFast.packedGroup 6 0x6f44ef40d9a14a4c8453485fb130e29cc05f818512d1031e852847d14f502ce01e80b3018e2534485829d115a2a52063c0b3008e00f4076829d115a267405f89a506220cac37886f70d7e031c06c91a5132903660369318818f4294990850d15d102ce023803d091203b425e8a9b06ba19cc45688ee810b058c15a82ea80af2a2c1ad8988808f00f4946803d116e00f4023805710ba021483d819b016502160238057007a22cc817897880af011c01e80850986179c20f80c70ece219c4318859053e122c02b886a818f00f4042907b0336011c059c45f134d0216023803d010a22b48498854810b02140238489163d0216443804700ce03b433d8085053e469456d4085a12621e2023c0850166031c06c88e1008e247406a86e722a6243a06cc887018f03640598085007a40bc4568047018d036601e8085016642cc49140b3810a00f481780d9008e03b442f80e1117202cc084810f0f2a015a087c87f0616187c153803d156e42fa084c8b90f06015e30f803d0ca2232c8c490750322130c023808f096a2284385866d08aa015a059c2a7016623bc24588e681c3036401e902f010a16f4070862900ce424c2de8569262a3f7a070c0d9007a40bc042804710be03b4153806701c202cc08488e681c30384495410991de124447640e1925e154447140d981da0a74023808500ce19ec49c875511d502ce14e8c070659021603380b3010a00f481780d909860fbc20f907b0336117c24380e081eb11f453740e192020a844be8a5914b60354437814b111a10746c8822714c503660598487007a40bc2448a60819f117c23e8a9c8167121c01e80cf0986107c04783ef00ce0214153902f0166187c328918910fe166418583310dee1d142e691a50f662282067c48700ce0214153803d205e4694244899481670a9c01e902f234a27c2042c03d205e19ec042867b00ce00f481784872126264a056d1a5132502162438a5e810325ec49d4067807a22b202bc3b72275011e90b803d8d2a00f49448057008e019c04080b3010a4aec8bb844302264cdc25e8973015a0a92059c6951236072425e89df021e0c2c2fe8ad9123a249c9948697124500f602b808100ce011c25e803d0d1e4cdc4ef878b037a061c0b4803b22d900f601e92970d2a011c01e917700ae090403384b5097a19a432f8697120202cc81280cf1122036405f8135054a19cc2c48a6114fa0d045fa89c71ae1036652b847908b5033e93980d88167019c48086970cbe19a401e81c700ae011c25a84bd012202249488299055e070444880f50166033c152858925ce2f0c8aa40cf9302260c4c384b3035102ce535847b08b500f634a80570102019c25e803d13bd015e3a8868b0d2a1a5c0408067008e12d433386690cbe2a5c39c8057013245dc0e38a4b07de10c406780b311662a2c53a831d07c102ce067810901c2067c0ca933d02ca05dc480818525a60c743ae86ed039e092409d83c7055e089413a807f0dc202cc256859b073a1ffc83f4109821211ec53f41098c9e1b8c2428a3281c3033c48080df05320abc1c4933b230637f476a82c71f49033e9678a868133249423d891e80af019c34b89010cd21ce432f86670102011c25a805722ee10c44b98187038215bc88b8295053209fc04381ad033e19dc4e2809f01ae08c4128882880af015c470408182da019c02384b50d2e042433386690cbe240404c81c9251204dc06784510101033e944806712021a2c34a8669008e12f48a480e110ea03d42c481350c1629f45308341019e101c53a842d1fe904d609a847b1305038634580e1008d04de04c81c90d161a5434b8067150e2a2430586e9156a261a04cc06712021a2c34a865f0cd2042434b816d008e12d425e803d112204dc07a81a50b1202fc04c8b59138e33c204cc4c1033a02620d4c3970b360eca084c7510d2e019c34a8109098a112209bd35b130d042603389010cd2011c260819d07920f3482e903d078e0abc11b810c80af06f4262805680cf1a5402382e700ce04240e48137035245dc0458129023e19a40f880ec83531a2c4a6860b11dd04de345804700ce044c08481c905ce04dc4a641098d2a042424482e70d16424c4dd41098d2a1a2c0c3848905ce019c0b681c90cd2197c5908a3080cf1a2c34b82e7008e019c25e81a9038e090c15b86670d2a03b4851874306121dd4452830f0212231a184c4c5234a265c24289ba856f090c34b82e71265090e0d482b704860a9c0e0424383521a5c1738243145d0ade0d4869705ce226c121c743038107d60cf9112835306a434b82e701da24cc4cc87d10cc906a634a803d837a011c02b9291011e199c32f803d0351044e8bb81130add07c68c18678839f193c18441c1a22e15bc13991170ade09fc32f9273030e45dc3348667008e12d40d6803b033e19dc04f8b2717660b145e241ad830e071c07681a1078e075c8c181650122036201ec03d096a015c94884c518ea0e141bf874f02b6473400f845723ae231426e84e5138218ba0d4c4b5030e015c0d084c50076029e0689155014e119c8204165807a075c8c1816500fe42520b2d03d23960f2a06fc16305e205f2040c3fd18ea020454280de81c32b640478187037a03848a881a102ca073a09bc6690cbe2a4c0764057830e015c00b914e80af061c8a78a13000e005402b88bc81bf))))) (q (q (q (ReplayFast.packedGroup 6 0x348558613001e13c425b849f096a47f481f89630cce19ac3b0844706ae15fc2fa82af05362f2a1abd255069614f4602435389ba0da41d2434b95f62da21a0cbb117190cc65c69263163100160028cdc865b0b0c71a432b879244ca18fc35f198d0c6e12d8f52862b09ac134896486133914751826319ed0ba678f900904c6363a15bc15726650ad631181630d9e0d4c44c42a581ca24f214ec3390f9e023a14cc1a5081622ec4fd88d483fb152c0fe41a58d66069454f8409155d090e2a5937e8483304c5fc8459166901fe03f88be839f073c48a422794221b92112cf3b04223ff210ccf95192e04046b642099962327422c8c4a83e3023c07281ae83ab004c20c41af89b20dda09ac5a30c3e16ac86c81350c85063e0df81af031d073e31a90ee835f057c25d818d225a06bc15d80e309be180c08941cb885225120a3c5c5028d070634486d0837b0dcc1d541ad841210f20d4c9ff07e10696079841480a3086402840d98c3203620b4c2f505d1059627785a6826f194c2b541358a8e1d02089c45706f9042617886b4820f083c3034029842200a207ac0ef011e463206cc35708c1035620288a6819f4ac48a1871301ca16bc045905d0fb60a3a063c76d25c619e2056c59d0d6e483a04cc6b90f6a1ac203dcd3904c63b2203cc47705fd01b60ce83c680bf104c2068a5680af016c75140479ace3e441308fe2807b00f49468057096a1944076807900be03b402b8651007a011c03d806d20ea06440ce883101322b943b785b2813303b40368ae50eee19448c4861f119645d4336860f1062166426183ef110e12d404c8135101616c445840998ff616ca036c887251a01b448d88e11246247c04c897710b90266946840f08f2246499080ad123901b604c806d091229f423c8a608133221c04c81cb0892130c1f79321018e03d4056c2a1017e03541cb81070d861af4247938881331224535407b80be015c01e928d214a429c04c848726cd017e07680570ca200f494684b500be01e683d86f507fa06440ce866b0c2e1ebc82e915305fa043202fc057007a4a34023805f00f601e457289ec80f3221c94684bd015a01e44bb867310d102b649a88e50c16218203dc05f01da015c328803d251a011c03d84c320ea21fc8c483ef03220c2c41880ad019e12fc2dc87950b65033e44389e2815b1e442d9407b81da0a7402b8047110e00f494684bd00f601e40c2904b0ce6454c48b407ba34a239203cc8ed08f623a202fc05f00ae25dc4d3406da512269a02fc0ed00ae017c14e8887234a11f4243898e80bf03b414e8057008e00f4990805f234a023c443847d0f7216ca02fc0ed008e00f4946805700be02fc83d819d262a359a033c2370c91015e01e8ae500ae00f40339075251a22b40c8819b033a03b422f807b00da249c45a8a7f017e052c03c83291276334a03cc0ed116a02fc02b845f14fe249c023803d015a2a2406c857301360422036c05720ea066c22f803d251a01b44d3886a80db015c83a819b08be03b40ce803d115a4a3405f829d019e01b44bd832919a6052c8d288ee80db015c83a803d251a22b40cd845f01da0a7406780bf033a06448a2804700f201b2067d1a5135d01b602b862301da00f49468047096a01b44a58135055e45bc23c892e80db015c31180ed053a02fc01e804702260abc8b782f306b2033c324806d0682497c6144113817e052c66740798c4645141f790a5085615cc1ac80790f96026c6148487254501ee02b90750336117c0c8803d115a4a34033807b05fe044c23e885c8227015c22f82ff096603b48a283ef007a12d41888113026e162414f83310de61bdc38487450ba614dc0b2832917de386c7f7866b22763fcc1ca936282cb188c32186490cd60bcc1578fac8227117c17f80ed022611f442a831f10b504de23e886682270c442599145085615cc23e886310aa215c1cb81850c9e125c998407b81da015c83a819d0336064401e88ad251a019c02380bf00f6044c2de8589015a0c6c1948cd31ad219ac8ec8d6b05760b146a740ad81da16242de80bf008e00f425a8623015a04d615085bd017e4b9c57e8575119d044e05f845f02260c6c1948cd3026a429409b8983226228d209bc14b08f2246209aca7b0296248a089c0bf08be451431180d906b2044c52f8a7b12460d040a58cd4822710ac2b9809b0226260c3268a6e822712cc08488e102262472084c14b1262306206cd14507de42948b7829901b101ee0768067017e015c83a819b033a00f4456928d00f625ec084407b81da0a7405f8057007a188c03d85bd0b12352c056cd89055e19ac482407b81da0a7405f845f228a04d403d80ad0bf604da056c57303a901ee14e807b08f202b203dc42b08fa11e449588e3072e0354188864f030a01ea09ac0ed053a02fc22f9145214a10948b785fb055e333c09a8137a19626aa09ac4b3029623ac49c81138c9e0614352410f97f230341d78b1680f301e44cb830f030a222a084c3291ad9019e023803d00ce4a34456891b10c224dc4728a8f01d9019e02b9075008e066c22f805f88fa116a02bc03d15ca015c03388db00be22cc84989c110f5019e02b8047007a019c57284bd1152038684982e710f902ce14f8e7680af00f4946803d0166038449289ef13864c844568a8700ae29d2070c0b3008e00f425e848920f6) (q (ReplayFast.packedGroup 6 0x223a0a7c651011e12dc229833d095a0ce40a7902d0f9e00c40d48165032239da0b2c08f09de16e450581ae829f00f493a814f02ca03b41fa4165807a49d4240814f81da10dc421411981da1e4c3d086730f09044606981ae81db0ce49138119029e03b423f881681db0664076808f06720cf419d8429229a04441c6414f88ee04660b282a702320cf4076833b011e066490c829d029e003c2738021003a136400b81ff108e0aa418a827506221cd4018859702750a9e0b286988233066407683e5023225920ccc1650d320664076829d029e003c2738021003a136400b80310b2e41c493487fc833313bc00780ed00420a94047833b067a0fb42cc81f1252a06ec0e2816503321e6c23f878e8333059424187bf108e0c5c33a4165887e03b20a7c42f01db053c0b280ed0332206423c88008333053c466808e82cb023c19c842681db120c0a780ed011e05943c285ab21aa1e920b2c165029f1cbc076803d029e302c3c6414f807a1cbc076814f18161e6a0a7c72f01da053c3ce847d1069053e076872f029e120c3cb84af0e45053e17f847d0ed103b60a784eb0042023c25b926d01da0af483a8339244e2ae40408329033239ec3fa4199801e008400e8017033243543d54199a15e06620ffcab9011d03b60dc80ed03fe4df404784b7067a114c15341ff81da023c25b926d03fe003c2738021003a136400b803120e249a415b877701020ca409d85eb0b2d0ade00b8021003a003c9348031011e12dc19e8453078e0a9e0c8913a83ff03b4047800f09ce13641f383e5050609dc2d7803120e2165c1e340ed811e12dc93684eb00420af4076842101da07fc0478453032e198486941ff801e005c010881d033a067c26c800f20e200c43d382f7055e0a6c0ff42079d963b6c1628de083ff20b473282c51b9506a640682a1053e1dc20ccd3611011053e007802109de03d42b740ed803a003c06840df8b5e0f92018c9010352037c9c5814f0061037e84981ff03521b1488b830b01da0c9406f889b065e423c10340ed835206e40af8187097603b423b803102aa428c80a8198835303b424181a883ff03b42408970835303b40ff89010352424c15386c501da24343c388df09721944343861f2312061c3f188ff056611dc6f380310af6185c05289fd069e19b2153c6c50fca49d43d4408d838a023488842078d8a03b423b938708fe00c450b91a714190806333852683ff120448541a9890603b20ccc66121f1053e23b80ed81da0664480830d029e27d20ccc901029e11044fa4157859e1bc20a7c901212625b40a78c4505ce28aa0a7d09312da05ac0c384bb1452053c5608a2b0c560c943e6865125fe06dc44a859901a60b6c1438a1b05de100c19a86f10e1e0f541ca809f0959053e5148187054e0d1c44a4127863a205486040df837e0c4a018c03101da2882018c0310906241a018c03112d615bc88b80d30616240406f82ff024e2864200832f0de21be438790a92471049e0188a4112d5037e018896b0fbe1f74871847f140900c60188a2703461fac24a8900806324040188ca513e500c62408555144900ae09380df00620d9426f84e109ba138c2a4802b0c5a134c0ab814f0bc243ea0abc62d0bb243ea0a7c5a50be9049e26f802b00620d9406f84e109ba138c2a4862d0bbe43ea06fc0310056138c270807302aa426c99782ae8063049c06f80310056137c03982af0402436c15f913f03aa053c0ce8156824f058c316908701be00c40158073055e049c89f90da824f00ac018826700e6049c0aa90db2146065c95d819d0cce19841e090f900ae2d945ff4127824e0b640abc4e309be134c01580df00620abc2d2862d09c201cc0b1845121b6428c95d86670cc2055c2f883b50a6a11a41b58a0682af17d450783c8824f18b40b181a881bf0bc4316816303fe0bac26f92e901be071c01584df05e218b40b181ff05d64ba485580df08be1334139827505564714018845106d21134335819d0d363f6c79a8fe31ace3f9407f8db88063058c27184e1220500ae851816308a218b4015847506d614b42988529220a00c41788077007a0da427180730cce19ac2fb81271dba3ebc7978fa71f5a082c2df89e913ca27841fc932b089a3e82093c16308a218b401584750a5a199c01885290cd60bc427184e1220617dc14d402b80620bc403b851d059a049c333866b02ae00ac2928c0f17962e345cc8c110a02170c2b6825f040e163439d90668057303c5e58b8d1732301427a825f00562bac0bc8b6282af14bc2958156824f00c4178807705ea42ac0cc8177024e19a45b141278a3a0b341008b3b167e2b4c5af8bab0a0a00aa018c20108a2058c1b4862d09be137403982eb25d20afc855817f2042006433582b70976126c5f2812724620ff4127834b051e14940184127811a049c19542b78c5a058c26f82eb25d242ac330866708ba114426e8073220a14a42e79133077a11441fe824b013200c20d4c20105d5055e234862d21f503662408a6a80e7055c855866b0cc2199c01e80d908be0d442288163056e0bc403986ef0c264b1c4b1800f001a002488181910f5e0d4c278857d073e111c2fa81a9055e0a6c7d0407382ae42ac8fe903f06a2258c1ab84dd0cce19ac25b849f096a00243b0824f088e0d2c0398bfe86af058c15b82f102ae036422f83510aca) (ReplayFast.packedGroup 6 0x2263378193007a1a6c9c58063136211dc4d540638c6212ec0c3911702be15bc52480e704fe03ac1448273001a0d4404a90550342197c0bd83c3011219a4333864103ca015401880a7053604e42768f8d0cee0e9c1638ed91daa3b44769803700c5064e33781c7037226c434d8477271626aa034c68d00d21bfa021c0430326078c8aa4339986a35dc69182031b0507f60f4920103ca0ce20ccc05b1c7d06163d38b751cd9049e0c2812682cb06640b2408d83fa04c421185ba801f003c0464395801e0eb20c7c00f031d070600781c08723003c45e4389801e23c21c2c00f09fd0df600790e4860b003c18240a5801e0292114c00f04510dee007913686ef003c4b74373801e1ab21b5c00f21c50da6007937486cf003c98e4365801e153206ec00f01b90d7600788a086b7003c4494359801e153a1abc00f21cd0d4e00790c286a3003c83f434f801e328a19ec00f20750cee00784f08047003c011407b89924dc412c807a8303119c0c04339a20e4aba09bc13724210cde9aa8a5d14e20fec54043359b9e3a341638e348657373c1e98e34864b2dcc5f382c317990c765dc874b164d0c5e5c68b1904ba2f2a18acd8f1aee116466d431381ae2f241298b1686233c7c12b8d8e861f24b4110828c85d3027c4e442db8bd23bd216cc9bd1ccd0b3e61a826119090ade7088fb5058a3f82159cf811aaa094c7ab42a784f604b214ec37b14050a5e8f392ac83ff2edc5824137826e098c7d5825d026d07c624f81a083bb20840edc71715ed07660ec8dde8393072476341d99bd6096c66441c99e32096c68741af833619e20d6c25d0e3106a65b587c315e9066612e82631f560b0c7c04165826e267c161825f1a7504de6c3825f1a91044682e80ab032e1baa085c111021604dc1fb8401155d04de50f8111919204441ff84031185044646488c1082e2a92085cabb07e6103455340df9e42098468940c79e8e34b2059cf2d1f32080c7d1401f84aa096c6a0401b9ec23f8c12d8d66801b0034063801b001a031c088880f2716120c3c5401b88ee200a00ace631c8a095c67b400d801a120c063400d8166007c006801b03ba0054849810b0d26037c3c18a990f560c341598fbd214e0ca206fc0df0166042c349803102ca066c0ce81370331042e84980c702221f143cf810b08ee20da06fc30b061a0c4406f91170f45037e06f889f0f1104660b182ee8167046405980c7035a06a4197884d12121f020d6c30f06221f220d4c4bd08ee00c414f81650336067409b81990d36117c41d8c070f7106660ed81d703ba03a419b4137826e076c0eb800d03b2077400a866b0cce04ec75b9371078e09cc160875f1b2237bc6258df5035a38a20b2c1db00b60594335866700ad05960eb81dd02ca19a47508e3f058639fa0b2c1d703ba053e7228e8305863a9a09bc1d703ba167a08cc1110166031c173884d10a2120c3d18a99222e1fcc524830b05660c1c3bf410b837215bc0c3815f0976114486d90a302aa0684330817b021604e2059c0b30223120406340b38166031c42490930f8a037c3f8830d05660c1c2fe877a81a71a1c22f819501a502ce34386510d96031c0ed81d7006202640ce819701a602cc23b883281c7084463040c7807a044407180c70fd2037c84987bc81bf18ac0ec81dd064a05ac17740c7806200f415982cd018e04440eb81dd0232037c3e982fb0d39046601e80e305660b3406381db03ae077439082fd113e474c3de40df861a0aac41f40c7807a038c08880c70f32133c159803102321f4c17b877701bd04660eb81dd052e07843bb8eca818f038c088803d0232031c89a87bc818f00c40eb801b08fa4694417829508be067c063411982da046484981bb0f79046689a81cc822300f440340ef878e00c2076c099006103a633884c681c700f442282e7100d037e0ed81d703ba00c41598720802f071400b40d389721944228861725ba27f42ba834e811f0714007926a8043003c4b78161030642440d040178aaa005c00ec00f2312187c34386512142228409b866d24421c2a00bc00f231221fc30f86870ca2462c09a86cb11420a242db866d0c86488444b8c9923861752007c00f0912005a007c01d001e0ce486d879b0e9e17442558118803b120400bc00f01da0ce400b88430e9e204425590930f8d005e00780ed01d1003e047800f002e10ac06f4017802e03bc069801d10261e04989884e803b435400bc0e301da1f1c23d87ba801f038c076800f0f8e12043df400f81a6003c010801d002e43544238477107903be07680ef0392071428340ef811e0cf48a1829d01a603b427384d9087e1a6c2cb800f0042007400b803124d2015a071c0ed011e003c19e80210676007426c801702220a7407181bb07da1cfc2b7916101de00c4934917505fa41c42f140ef811e0cf419d80ef11e5044693981110cbe007400780d1030e023c25b833d08a644ec00b8021003a003c934803124e613ac26c8661057e41c475b937105860ba2088d273011e044439c841f0cba132a088c0d30672023c8168111002e008400e800f24d200c40c380ed096e0cf4229869b2276067402b4111811e061c25b833d08a644ec9be40d389de07c401e9275029e1a2407684ef006206a408881af01a6059424087c682cb00c40d486cd02c9044627788090f7e0444366416581da))) (q (q (ReplayFast.packedGroup 6 0x67419a40c98192008a03fc07f06a1042e1f7810b16120a62049c05901250d261a4906926de253c309839b06750d6632c8424850f17141434021801a00821a1c00d06b106fe2188342831f0b5c80641358ca21a242bc85a306e6187c32190d905a204d420c40dd86d6037482a815f037e404c1ca82d1031d0e460068187211247341c8407183ca07a490083cc80df01c40374289a0e2472c14442cf8e4a1b6c38f86d90d56148402984f906ea080c2a192e700e902ce6408f991e5a3e8c05980bf0a65011e333866b20e6473c01f9053008e087411982cf1f5a117483991cf007e414c3358047043a08cc33382cf207a3e9c21e8f9c88bb41cc8e7803f20a619ac023821d0466199c64282cf88ba0b3c657445da07a11746c481011e7a40142998ffa88bb09846c18d7704c2114e0f78d228893300c60084ac888f1c04346444395be2b74256444197764dea21fcbbf178212b221ec1ef1e5d10e669c82551b11011e33390730cd6011a21bcb030d5e2f8a063c25501be031c69881ef184110c61189182885f4c7c82e913a885b066c87b442b97d20b0c5ba442986ba0ca2213c72d110605fa212c4b90af6461a211c2f70c8d10860b5813e88330be42ac82fc87f710644364207840e0fec6fb82c31c010fee160882a87f30fec1fc441f8cd619a4074441d9e2a3894163900683633b246fa82c71ef1050688c860102821d5c0d8441b9dba380c1638fb0878b0f145bf8dd8882b10546f34419a126220220bc09f17b210565c582c31825104601e81cd06690b2e0c382ca80430714010440f813e0c92196ce8d065a39e21efc4b707bd102e5ed8b8d05863052146c2d305a20a32204ceeb1c1e0b1c7ec440781020ca47f68e17058e3bda202c8531c05100e04092fc829f03a40cd814e82a318ac17740e981d23b9c0a88fc687ff02041948ff31e020b0c7de43fb87f63bfc1628ee087f70b1c97743f99c0e37941618e1887ef3fcc78082c71c350fce4118e44831b3c3480182c71c4505461638e0a81eb12ec04f82b9003206348fc8a14809f0034027834918de452c0cd815101e903562d4840d01a90cae01e83f321260cac20b83ff10e50fd601e92f712b50fce1f98a71080622ba1f9c41707fe22aa195c3f308060caa19bc03d066e424c1fa80c313260fe44d143f5807a0fd41f983fb13210fd620883ff13190fce01e89a1212629c21f8c03d1336424c53343e58062016c0b3826703ca0f941f3c111013e2ce458e82c116910f9659d8b5103c2491a195c03d265a21da0b3c3e50062016c13582670656059c179918901022d445a7811082cf00c402d934f04ca059a195c2670156065c1f883e7269a0caa1f8c0ab007a027c32a905d25b612b4155869b16c50f9e11b822b04d60aac1f38651092623448cf82fc87cf00f434d852687cb00c402d83e184d2099c9c843db9d6237741628eaa87af310463141678062016c19a832b0c0217fc04f826702ce11ac08843d587a63b041318d3087a7096412d8d08878f3d747ee825b1abd08be0e6822e8787067440d43018602120401e9093060f11ec4d44301a12600f44d9887b060226dc901830687833d641618f78877b067403d43b796762d1c12e8af2876b066c74743b38cd61a8a147c1fb05520a3a067c2f502c6033a0fac19d03e90ec63b6819f06690eb62f485e521b90eae16d810c874319ac03d4397a0ae0432067d261205101f615692b1228601f41d09113019d0c1682986d6845316b4114406d80da1ff2052c031001a02949c5845f060a0ff4311861d0c42066c0cf82f906fa0aac33c437183364592027c159009d0d1e0b1924c865f13d429082110a850c362bf824e859706ec0d042b58fae3eac12d8d4885673d04159825b1a7504c6022803f02610a2628785f8850f13e41b8851f26d1078e6ab8cdb058a363a0d1ce031f0a0b147d8417d9ed235dc12b8f0481a7078c240894902fa252c0698477127d05f6337806305ce248a0bdd09326b5050e3fb8a8680c7050c061806315124354044809509022a1a0a1c4bd03c5018e01e81430d364e2c03180c3034617ec19784770eb22b1a0a1d28d018602541738481159d025606181430c46437417a8163113200c43358095033a066c0bf9253015a4ad403d4143a716050c23b8ac68287050c85787ec82874e2c23b8a7a812b00c444c866b0129039e85087051131025631182f502c6226488981930e0a067c8e8816905d6168413c83c680ab12ec0c3815f222a146c2b780e701d60d440be809502f6068417b83d700aa008c31c81430c8618743ab42839ade0dd46bc427fa2e20a4a0f1c03d0185071e96a828c8327058c17a91132532064a07ac0f50721030e06180308327431c15a40c39502064c0618acd038e26c40c3834715362352061c193064621fc54080c3212626c2061c1930ca20c8c315867f0cce2a0456586692616061c0b59165068e030c9d2819d11aa09dc1438283191e0bbc1e386f30562077c81e86df08c20b2c3068abe832715844d881e3113e064a0f1c7ed03c62a048578acc83c72a043f6830d0ac226c489a832705fa405c850939b20a2195a0e3d0931501064e0c993a30fd9064e88b830b030e2a0456690df0a361d9455488d48113018c44f8088814f0b147db408980c61a1c4db9337090226c2031c089137206e401e80630d35) (ReplayFast.packedGroup 6 0xc432882ab067e00340e086890546099c957810c81d709a403d406b82d603ac0da806b02ae00c40f09093055a09bc0d981710bbe17cc23b80ff26220b9c4d7417180620ab40ab806b036a07840b581b302e217742f88185056203fe2918cdd1c7e390471d826904ca364c07f8e2c830b1984722819100f64174212417180620ab40ab806b036a03ac13781e102d606140d9803d1c8a07340b8817903220ac4330807b04ce099482e82df15ae1ebc2568cb516ee0bd404042df83c2099c132905d15ae173c125846505932ddc1778080856300c4156815700d606d40b581b300f600c4156815700d606d40d9866d03361c5407441b383c217a42ca866b1c8a066c85581b284eb00341c48642830b38d40cd819107562dcc82e84190e2a0612137c16b036a003401882ab0b5a0cfc0e082a304ce04320e9c19d1c6905ae0da803102ae07840cf819d07ca38fc2f48e4481d7055c01881b503c203ac0b58eef1c6a06740868d0104d609947788ead04d2368407f8eeb0be63bd20b5c1b502ae00c40f082da81d71fbc0188187036a0aac17c916322120c84432819d04d209bc075830305f2188c0b582ef09761a4c04f83a10d261c42071c2df03a60f5412d80e31d5107f63f782bf05f20c0c0b591090642188c48141b5855601dc0f49053268e11840358157055a06ce23b82ff08b629142bb407783fa17cc038406b80d600f484982e7136a00c4155833f02ae06cc03b868926c906ce01e909300d60b9c4da865127060c1c4d9416f80620aac17a8773075a07d4182810c80d70ab4870806b02db00f408288d680d70b9c870803d00d6052e3f7894680d700c40c3815703c200f4155816d00d606cc0b59109064209bc0da82750606188c17782b1014a2b0c0a582c902dd09d60188273830e4424137826922c60674190816b05561a440b582ed0c4e00341e8837d00160e5a0dac187221209bc155833f036906ce01e81b321c2293a0d9c157007a00c487089f926620c643784157807a0ab401882ab036622241fa815705ce3fa44f54157807a0c2c190928f02ae27320d9c1b304e609d488b82ab08ee120424188fb014a23e213ad093055a00c415583fb04ea120c46e4275a1260d9439386fb191d06ce84982ad00620aac14a8275064e04140d9848311ba0d9439386fb06650d969c3847708fe25544ac91a712a506ce0c3856f0366066c64786f921524e1c23b847f090623e447a8c6f11ed0c9e13a9093064e0aac7f48960864f09d415581870ade06dc884847311b20be44e784210fb109d684982e704ea0aac2418481064e2584682895e864f0c9c2b788fc86bb3c747bb82571b190cfe2d6865126164e0c17d432f8bd617cc03d42df9d5e3c3c1088c6883a7342467c82111479052675f825b1a0d01a608683c70f6e01a4902884a80d301a40a487b7021a074c16f825b1e4609bc4ec8daa85bf346410d9053268e079c82b8d6519a2135c00582c5057e35320e9c06903de0526086814904b640f47ad4149821a40f46ad40bd8db61c7c36a870106ea0b7c2c4832e80d31edc0868f5f1ac2074c902903d10963f441ba84f900d23f8482991d1040a086c7088f3300a61c9436a80bd0e0205243464069a07a3f4427c860900d24d1c0f3905726ae0ada034c375040a086c799852106261514306806886270dd439887330e021aac16f80bf004d090627c84f709ea3fe210ac0ab04ce195434041d783ae14641c240678476019a0f5d2530e7a19220c0c00d06b9043e3338308820b193c08286e9219a2272082c2e7021e0604082837108bd060686a8870820b0bfc23b8104821f041408793a30302120c434418189020412087c10f05ce21c2087c105212612044594105807a0b9c45740c988a2115c9704083a40a020c0ce8083008a032422884570302056c0648083048207ac5f14083807a1144041906b042a090418984a10796116c082849908c61194233844f088a00bc1f6810f0a4a142a087c465010611448358241042a12841e5845b0192043c8be8241042a1144250808320d60f2c22d831308c60414222846508ce1264227802f07da45ac087c08308a241ac087431388a212841e5845b020a17cc0874105820a2c2c58783a916190906064866917d5085610a83130cd61144041906b0cd20902189d2eb042b03245f180c908a2115c23382150092481419f4215a40a08542508451010641ac1e580c90dba1144041906b125a2f745818ae116562f841d78375029624a210ac19f008a1144041906b03d6473c10a41eb83ca059e0ce8166819308ac0f2822b240200c4829934708aa115c15f84a70736117412d80d6810740f40648365010600fc01891cb086210da041c463071e143c1c681eb06ca0324041803120e2418c381855b086e4874334831288bb2bb458982c515fd0e6e5998c09058a2f521c5cbf716620b145e941eb83ae128c250845108ae118c024815b07160e3c0f5819b06d10e2e22b84510092056c048934686cb118c902892d071d032623180c917da48141c740c988c603248f5838e8193020c23192530716047c01892d90735020e0eb845706ca01140f2906f0a1e020c064436583ae128422a84630796472c900803f071e16441b2443d820214ca212cb8b171a12b220ccb7516e612b21f7ccf519ba0b0c672439b833a14421b9c19f06d7)) (q (ReplayFast.packedGroup 6 0x3d669b82591b0d03ae291803d01de0aa400181cd05ee0bc403d93110601038e6838d7b04b234ba070c4b524cd01ce01891d10336067c03940d588ce0b22068d247160d03160cf81a903b902fe0018762816f04b407b80a581c2041204dc003055d01de0cf816680df0bdc121406b85420a7c082405f8c6e4602027c3111ef1010e6c18d110416348a015c47324c24602002c3bd00ad000e00282ad00d6055c082803d05561fbc02185f100560be418188650aae0464001402b808617c42ee85e500560014156806b02ae0414018809b009e0f0c086404f830e003401e826704d20f840db91f7033a01dc02f83cd079204641a6839d06f5010e0158005008601bc027809b016e066c05285ff0e5102de002804300de013c04d802b0a8217d433585950cc6163c07a832c814b0014021806f009e00ac018819d03360ecc086409b806209cc002406f808600143f7802b0062061c15585eb00de0be48b19109033a03aa037c5eb008600143f7802b0062061c03780a522c644240ce871a80df01ac15682ab013601bc64a40a58bd600140158031206610cc03b83e1103501de0c384bb033a066c086826704d202dc2ff81b70f4e119c736404f8fde061c15582f90606442431182770386190a021c2ab000a1fbc2f9804f0bd200ac01880430d260c0a021cfd700be0674021405f9dd628e47eb4003813601bc001404f800a0ab40358157020a00f4027807702321c7402f4077855a01ac0ab8105009e100400287ef2066120c48e404f8be600143f7802b055a01ac0ab8105007a00c415589d703c201dc8198a1d14ce013c53c86930cce0c0c541860d1de501de156806b02ae041401e811901aa1c74533402b800a00c449682ab24020794015826900d2061c0f384d720ae002c0fe402b83ca480449684a7030e4424034856f05f10016156806b02ae041401e8031055600142cc85d904d609c413b85df0bc216bc2ee802b03c201dc05280f9143a06640f4918303ca0ce2052cf0d044a460c06240779b86369c6d6825b03ca3312015c03d13ae25441c389d2800b01ac01e803105560014068807700560014071806b014a00f499240a580d629f405f80a5033a067c335816e817f00f40358a8313120ab40ab8105006202fc535859506aa03fa05fc0bf081a341a071c00500ee0ab40358157020a00f401885eb0be6029407189891506344405f8a6b06aa0c22071c48101c502960ce80a481c700ac03b806b007a0aac1fa8a79024e01ac01e898502ae0aac1fa802b14f2122449092f900ee0014081860d0be217ac018815501c60d2c1338b1081c700f4071826720ba38dc77f81911cd905560188b7704ce0cba071c163021a04ec13682dd01c611d41bf8a5d0a7e3b041e98f0e824f01ac01e89850be6183401881e1032e3c7c33084250ce60ee4533410385f60ca40408ee8814b38fc021c19f07c90016015806b007a001453c803105560ab40ab8077014a05540f08105036618240818e3b0826103452d861108b5001601882ab055a01ac0ab8077005602940aa81e1036618240818e3516762ce43498127085e16543318005008605be1b0938e82071a4c156806b02ae041401e81cd033a066c0b7840706860ca404081791a06040c63241b38d2600c415582ad00d6055c03b80a502aa078401e81d5039a05bc19480811dd206cc77f41d58d2638d472181b38c7e070a0ccc03d1e1a3bd472281cd033a05e4688810318d90556349815524b6164c335858f04e9055601e89d70bea155c23f89d0814b17cc2f885eb005601dc0ab803d055a00c405281e102aa19840cc90dd039a39120ccc08106522ddc5bc8e37033a0644972813a82e33c54759821118d9055601881e10be617c42f5815700d60ab4155864b024f19b424e84a30ca6049c0408329057638dc0cd83f8824f00f417a8623039a43f40cc809b00de044451f40a580d600f415589d513ad00ae052802a80c3190c030864a82334eb42099372805701ac01e8031055600ac068c1e113ae12044ed402b855600c4035815700ee00ac06882db02e10346228824904ce099482e80d103c22dd4774808105ca1c54087c2e9049503464ee812712a101ce335810e80570aac18190a3055600c4039830305f61144156800d01a2436c28b802b0cd619843338613067649542c2915500f50346155830302aa099413382ab006201cc18182fb08a20ab40358157001a4c04015866b0cc2199c309833b049a160c068811908d61ebc08880d983220c22068c613001a0c0c98082fb00560cec2c186610cd60afc82285cf01b2068486880d10692075206cc303033a05e45888213249101ce181807305f501de0d980310556079c26b9057001607948299347230607a449681df055a01ac0ab8105057e01dc06c826f0369036601e85f30d260e4c3bc828301b20fc2141c39301aa02fc1418c6684df0aac01881e709ae415c00582bf03ca4804829934703a7078c12d900903833f141628e28836b3d646fa82c51ef106ce15584a6830b207c66c4105820a22d208cc2fb02320c0a0b5c1cd1d123a1c72681ef18a9055e03582ad05560cfc0ab909708e611bc0b5892d03d2460c9a381e5071e05fc0378c2682d700c40b581e102ae0aac19f81d31a0105c60e9810c82d716b4328930b00d60aac4e590e123a625420abc0bb0b5a) (ReplayFast.packedGroup 6 0x1e9c0088165026e07741034013800200f407785ef021a190410682130d36058c191862b0cbe0542007c001001e0044009863b064a0894046c19504ed004e00885ef032a1cac333865f081e4b92008c5ef000200f4320820d04261a6c191862b068e2342007c0010cce059432f8007a0ba0312000c0010ca212e404f801300021a240038667001e24b404e819f033a00440468334802324b40108010813b00c4007892d0cd20274010810c813b00c4007892d0cd200043448007021a023611c820b041a084c1bc92e925a1007e0e480f504ae098c7b9400f806219a4007850f03f209ea007c00100621a24334809f003e194400384b90cce178c0778041032e067c05484ad09da0b1c04680cd001e18ac16a82d109260f8c94e400f801a0bf415d800f0a71023627680ef0272118413a845905fd007e000865101e6007c0fc8021013a0674046866901dd027601880f3003e00840fc80010ca219a43fe808d813e12e42ff920b05a2124a020c13702223e32010c5ef04720aba00fc0010062194425c801f033a0644010892d0cd2027c56884ac804306740188001004219a483c87b6803f03cc00f80108043194425c809f0cd2178c009c5ff24164c2a008c0010062194425c8667066a004400985ef055e1eb48504013866a067c1d8867901e207448b840118cce0cd40cf8031000212e400883b10cf217fc009809d085d004601880010cd24284328909f002209ac985401f8a1e494c496906f0961004e09e902b2615001e3438001807a00042f7869b0c6a190432f809f000e17fc82e92b508da043a003c001007a17bc018869b0c8209c4334800704760aa400880cf214207f2008c03d039a206a003c001007a17bc496869b0c82199c00384d725d20042003c669000217bc01e869b0062197c496809b000e1904333801186d600f400085ef0d3619a4018892d0c820432003c007013e199c006813d25d2067c0ca819b09be13941a585631042004400991c9239a012c13681cb086a0e92009c74f02b20e0c152812e80231d1c07d4007813e1904006802106ee0714850834b2052058c0e740018022004c000863504e219a401e80310d26178c07e850f24a64144838822120c6033c005854b0aba08bc15f84e5000e0c3c3f3828a800f002c15f84e501fa00f482880cf045e001c34f809f027e007c098828f011a0f7c222401f81ca0db419b82e303e2045c5d2801f17f90006334803d0d3600c42f685db0bc60a2418780450001004e00882710cd200f4320869b0062176c0fc828d01020ca43124011802230ac05a401180620044078866904e241e482e865f0cce027c01e84ad0082092400980ab03b603140f081ff03d20342009c03d006203c4334827120f2004402082490cbe027c82e84ad096e17fc333824f061a139497481db033a004c5f48b75058e2cb2009c64103d20b4c18190b1015d00460088013238d03c626e84df0cb5010632f809f0062417425684b708d61a0c2ff866720f209c4334803d01e207ec34d8ae7066e158c11f8041033e07fa020c03d21561024020811f0ff107ee235846d0062199c2f686930aca07ec11e82ed06e6000211ec23d085a2eac0ce81db826e076c0e3c2c7052d03c625b80310d0617fc333907904e209f42ed86930aca07ec14181e9038e0a4412680f0850711ac23682ed0002067c5f2841084fb12dc01e8ae7066e11345ef42718976061c138827d013e09de32f92e484e309dc32086350c76061c25d85ef0cbe027c210852908ea454404f892d09760abc1cc855d21420ae4138801306d909f613b86410c7619a413e837301dd09f6018850f04ee1904334827a84ef061c25d8669007a1a6c018865f0bde027c256905d04ee178c287827ba0de1eda13bc4bb030e027c256905d03f201b213aced11e06095475e427387ae310464582c7188509c601e84ad21a60f6414c840884df057c9a4426d879a0e34234836323a909262ae933e848716ec25b83e3095904fe170813e84670adc0e18261107106b60d686ba8387070c668422588562f3a0a8d2bd02a1084e320823905f50836320930e841717bc320856683fb05fc8e0813e83830a542ce81c108723624023903d041607f46bb90710a1e360c6b38431043a114c61a41c1852a09841298f75008e4024106804925560702106c261207a3fec83890570a1e40147f18431043a32bc21e8f3c83fb01240fe420ba0ae4d1c0fed2ab03c507a61688328835b06b429d41dd904a0b1495682611bd507563ea8df0838735941628d4c8367354468b81ef1849014681e8d491b0e35d46b28431186607e46c081ef1a4209f413d8d8b00a2330a0cccf7d1e5231ec0f78f7e82df3eac6ff82c51f01059e16681f682ab40f4023814902aa1f5412a881f1ae200dc3db8431185e055c68e820d059e07e46bf415785a608741134155808e052481e8d330fae33341628d270f6e10c40aa9063044e0b4c063415584660874063414984a6098407c4127895a10941638b348233074c0da40e38a12038c131814881ef098c07b410581ee095c7b982c71be5040e1ba85210626151207ccf7301f237cc0cd880481f340f47b382c51ebe3d5c2188c7701f2418c1138f6d059a0b4c0328f2501ff1bfc290821120fa490a07cc033040a08cc10e822b1eda0b3c79240f781ea0b1c66c82591999)))) (q (q (ReplayFast.packedGroup 6 0x129c0ce8191079608141198431043a007c256802702de03140c280af08922e54080802c804f08cc218903d004e0984028810f058a2bba013c43f088611040f78b90803f0e6c22e838b04c20ebc18e845a801f002c00386690cbe199c82e819d0322076c09b84ad038e027c414400b8006003c82e80070322066c32f803d0016481404184a7095a0aa425d846d14461caa005c0070cbe003c0cd800b0cce000420787a7008217fc3ad872a801f001c0ce800b0cd20004034400b801e002c11580070cd2197c333803d00060aa40e6819105ee1cac34d801f20ba09ac13384ad08ca234200fc03d039a0bdc851819d003e03ac01380fd08ee2a0a013c03d0c1a120453c400f800e06e400181870cbe003c3bb82fd268a4422007c0070376066c005803d0d360bcc22f800f02da27dc01e8c8f0de2422c013891321be052a013c2e7007a11f4561400f80f2009c00784770c6629fa007c723090611dc24789430bae2442005c00701360494090812b01e619a43338001038a066c0dd82f906061a4c343809d001e0414014903d20ae079c00584d709e60afc0c280af018a03e405181bd1c3e3f04162900080533c3c02282d30051003e181845f005e01c407b800e805f00bc2c4845b08ee0fc2017c03d0186009e24180d2801f038c0ec83d5003e0b142e48eb70bf60b4409d4007804e00cc003802f001e0aa417c8303013a016a007c00700660aa400780e50cd2000403484a71c6900be0918007005e003c01980e50cbe199c006800104d609a42b7805f034207c40c58189016a01041a984d5055209941338183233e234c05383f90d0a034202fc00720ba00bc32f882100be000c395405f805e197c82e882108d612e400382690ade003c01986690cce000402f8647013a4d1c92583291621012e1159346800f009c02d8667004e003c00380010cd2197c072802f03e2012c08b82610342062c960803f006601d481e907903322ac418f404b8ed603c40208261040d001e00780e5004e19a432f804b000e1daa025c00f006619a49a38049009610c4045810d0f6d012e024800f006604b409180b1258100be007803301ca19a40068457094a068401781a901924d1c02480cb06cd00be00784a503421264228845708c61194233803301e603940138001010600bc57a8b7d16e62c6c12d821f0142035c56a812f140209ac2f98b7b170a012c2df815b00c6022434390930285032e0459182811b055415a82b3058a0752007c0bb00660394013865f0cce016c04680ab01964b040074033804e199c019810300b602ac0cf934d0789040e01980e5004e197c046c05b20f22b8c59d905d05d100ce013865f000200cc0468103013608ac9028183043640f401e81a1030e05aa081c05b20f2026c11580832022092c133904324b1023607280270cbe199c02d8b391676010404683c4806719a433c80330002199c32f8669004e039408f903d268e08146778ceb05b210c410e8c1b0206337a091c05b004d00ce00086670cbe19a401380e5023e048c9a38205207a09847378e6b00660b64218821d18a60b3c72441238cd219e208fc11f0cf2098402d907921ea0d7a08fc0f100b641e467a8ce5058a331a08bd079038610c481e84a70342081410e805103164b04012810f058a335c6658cd5059e3062087c1b31aa503c66878af703521dac66482c5008233fa072c6670cd2009c13180f10e0e077c07281a1016a30ac1f740e58cce19a401380f10e0e098c072809f15e60232072c66701ca043a078c259022e201412f809f033e0f94078411784be077c0cf83e5040d043e0468b1505862c02078c19f02222ca41638bc681cb2bfc1618b1280eb0994153405f8116017c2114045808a01d47e182c11c4d01d616382c31c11011678c8deb058a3b92013c0270cd2199c7508b5b16b238fc1638dd5011a2942013c6690cbe199c000903d01ca081474e8ea116b62d6474c82411d1608ac118821d18ba393c0138045005a03cc8aa83a7040500b60298375005a051403a402798ba33c40788026821b4b041fe91cc820700b4167402786ea040c013860d088e1aa207ec9ad212629f207ac02d06ea014c36981f681e339c4678810118b903960f384d703ca4d1c25386a70cd2199c36491af1d4103167fc8e1d058a3efa014cc691e123abc0148dea815f32b462382c519110276334865f0d0e1a4c179863700020a540188265055e099c134826b013a02bc1f584a723be03140f080e5212605ec4e981a713b903964a8895d12c2122c4ab40d1a48a4922062c0c50bf603447878f070b823c42068c0d10b92171478b40d19e1216fc78540c59dee3be477e8da3079e1b1c0bd89a2815f18dc32f80310d260bcc1328267013a0abc3348001024604ac09480af05de41e404f847516222b5c92340af85e618f4233846d05aa023425383c4814f09cc1ed82111e2637a41628ee2813b11c4231846905de010682e810e8043057c213401381020ca44204001800200c2008c1c502a6136a007c3c5033e0fba000c667001e47ac0ce819f00021e9c3208011004208e410590b10419004600791eb0002067c10380130b0e097c4148827033e0042009c00f23d6067c000866917ae0e6c008c1110082029c276400f8002003c0fc892d008e09140e1883904c219a415b400f8cd2199c009800f0002) (q (ReplayFast.packedGroup 6 0x466d8d11058e363c01a802f005600ce0bc8cf6805700ac0008d1105f2365416682d31b06348c02185210ae244ba015c009000203b2003c177000e067c0178302800f067c013802b00e605dc000802f05f2188c00392b71a22494c39b40078c4605dc14282d5000d00be0048001046e08c4076402b8002067c58c4027804e00c2014c0090002013a013c001004e002405d807b013200bc015809b046e19ac01486a304ae066c722402f8056009c05d8009000200c404c823b013500b617c800b05f500ae01380bb001200040188099024a0052014c00900023b241e081b11ec214540c78642804f481405d803f006200868e58020804700046b34021801200040e08fad0636352a00cc1b503c6094c0d1400f8b6a0824080831480130024018400d8002003c3514009803200341348267000219ac331826525c609ac00491cb0042105c13f40218042066c00692e30012472c00c866304ce000482e8269004e19ac01182a90816038408485fe804700349718009239600643318267000209ac340905d04d2009c98f842517e207840684021801a4b8c00491cb0032198c133800104d61a0482e826904ca19ac98f8029085e000460a8425058e2cda006c001001a19b438a814f0002003424e866d0946044400c8269207a129c116892d04560082006c01904d209ac82e800d000200f4330802b03da414c011821b0a320aa4115800304ce12340858385004e0b940408fc88057198400c826904d64174000802b04ce08540cf819d032e0994014901c804f12ec0c3802680570004198801900e6000413582672256417413482650052198406c84ac8053119c232809f05de4e9404080d5165e0b045e84019800200643358047005202b200cc02900024174015931f25c6198c00491cb005a00640178317095900be04f882908ba0974103402d8cc6000425c842f08ca19f4140867e803300a482e802b263e4b8c0588009239600bc0cd80190cc600b420783b7095900be33190ab0f5e066c1db402d8336087c1c880b68057000433686550162002438a8029005641c4287903d000207046a58fad1f2236dc7d38f9d08622764642402b800204dc0b28825058a06bc6f64029800202ac32a802903e619b2014c19f033a07cc0238bab033a011c1f34027887606da011d05d207a01341e580ab258100867ef8fd31fc636e46b389d91929005e0008d571a220b0466d401180160004030400f85a203a2005c0210016003c330866b002e058c17a8427002200c40fa809f01de07fc02040218016003c00b80110c0207d4067809b024a1a9a00bc0112736003a008c00f0016414c0188017001e004431f800b001a000433586150c1e008c0ba80bf0041008e007866b0016005c04d8679001e067c10040218136000414d8404802f003c30a800b03ce003c00882f5002e008400081ab00e6100a010c00d065201cc1ca40178302003a008c011001a005c01040118042003406e8001002202041948fce80230084008800d038a058419e83770002188c0c990dd02d2444c0b182eb00fa0d4400180db04f202e409984a109360212010c0230006009c000800f001600a40f28021084e220c052816301020ca410c402980021ca4018819f0336003c3358678804f008c00682288047002c000809b05363e4200fc001083a05c43be82c7042e312a00eceb3058e3cfa007c00b001e000444c84a7044e00c4009c1e5000248049a38118801f003c0058001113210540188013003a039c0cf840b015a10bc04c401d800203a415d86050bfe135c272866d0b2e106c04c80cd0535004e005800d013603743bb8012801f003409a800b00022264018800f01020ca40099201094e0794113934703a63d92009c00111320ca404083ff01ce0fda007c001001a06e402a400b80020bdc007800b0c9630ec0bf82350d45002e00e80cf001e46140ae83bf00020bdc0c181910dba4154037800d069e10a41ac800b0025007617b800f20aa000401e808b0122007423584b72326113419b8bfe803b00040df800f05ee415400e823b00ce437430f801e803b000401881bf001e468c0068087067a024403782f7069e19ac330860f003a1aec8d0922b035a008c12a881d01ae02a200fd39b0025007615d82bf0b9e188c1cf8112801f0bdc00680010336067c013801f019e294c8bf8c3b006200741378047001d007e013800d05ee066c03f814d032a0004037801f0c8a07ac0cf800d069e19ac12680ee803f022c000806f05ee003401e861d0c46187c15e803106b602540df806b003e0302013c00d05ee066c03f8195000201bc013823b00ce192c00fc615003d009e00682f7033601fc000806f14a60fa461d8357069e0e8c1b4401f88d61194006838906ae31fa007c2f7000200341238553070a023c00f400b85ee002c007401f81021d34052400ba22e002a007c2f70002191432582350055002e000800b03ae0202005c0011f9d001e02c80fb0f620a743a74001806219a43338001000e002c007819b033a01b43f0808d20a201a4166903d0862055c00f8027005a096c7a380df1e9631c41088028805b34540838d431a7e308c014c053017a4472013c261018d007e81e801f0292083c6bf8d71185e347401b82ce803f02cc6a2400f800e066c00580070cd2197c3338001001e40f483c846120ba) (ReplayFast.packedGroup 4 0x3416982d505ae44941fb80d1003e000c14985250485003e30480090022003c1158013a6b2004a008c00900020674008400f805607e481e8609000e00240008019004241449ac8157004a0b34102802f006600d401b8503001e3dbc1298fa6806f001c004800118f2094c642400f86ea03d40fb800f0daa1c041a240358012000479382531e5d00ce00480011ed2094c7ce402f986a336c6bb8d831a4603fc032402b833e01240258020804f01dc8044023833a0fca00ec0010039006600480010031005e003800118da312c1638cb0802347c402b40078002001c008819d1d1d004601380070045002e00480011ef2402412a8fb0800f0044003811b023a290c01880090002398c0178e44800f00440ce80010016001c5b08b630076005c16b80930056004200bc0172736001a017c2511ced001e008819d0002290c0038526801700440ce80171486001c000800b0282149a005c00b005e0bec0b98011033a290c01d8007000239142938b6116c60b4c16b80591ca611d404b836f07020d8c1bf8e9f24763a6c6ce832b09f500be008819d0057290c0048001046e398c73b8e4504a200c200bc011033a0004003801114860fca008c02f002e494c39e80110606009c0008032802f009c003800119b6002468882c71b1e0e840138007002e))) (q (q (ReplayFast.packedGroup 3 0x3d82001c0310c1200040078003033e008a001c0010c12003c20b8009007a026400a807b0682066c0c88663083e005c0938003040a088c11c841d09ee0044006835d0032063400e83a70776080c0be401d8002002403d80990bb2001c01e805d23b2144c15d817d07260b340d280f4803317640959027259900360cd8001001202640018223002208e420e8205002e01ec20f866303220d0420b803d0b3200340a3818d0bd604ac22591d907ba1d5c13f4011800200746f7400d800200241a0807b082e0e9c81383bb031a05f401c828680070004004834100f6105c0c885750336107c3318099000e026c01682cb022a) (ReplayFast.packedGroup 2 0xc400480011ec2000c7f3866b1fc6006c12c90731de9000e00080030062003400786a1000e3e4412982550c35001e00086a1000e24b4004800100d23f8c03b81e4800f0004350892d207a182400392010436325479a8e151fa64a9c7ef82c50d1a3ee437f905120fa059a007c00300020ed2006c0090002)) (q (ReplayFast.packedGroup 1 0x2c0008029033a3a9a005c0090016234c11585190025002e00580090002011c7d88f7904a6363a005c00120e607948f88027001500163358004800f) (ReplayFast.packedGroup 0 0x62000c003800b001200040028003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24358 : (runProg 6 (evenMask 217) (s24358,get4 s24358 0) p24358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h44 h64 h78 h87 h90 h94 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u41 := (R u44 (R u43 Z2210 43) 44)
  have u47 := (R u44 (R u43 Z2211 43) 44)
  have u35 := (R u44 (R u43 Z2212 43) 44)
  have u59 := (R u44 (R u43 Z2213 43) 44)
  have u11 := (R u44 (R u43 Z2214 43) 44)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s24358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4564 u96 96),Z7838,(R u1 Z3 1)⟩,⟨(R u87 Z980 87),(R Z5473 u86 86),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2058,Z6674,Z2058,Z2058⟩,⟨(R u113 Z2928 113),Z7236,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z176,(R Z4789 u96 96),Z176,Z176⟩,⟨(R u87 Z1189 87),(R Z5779 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u44 (R u43 Z2248 43) 44),Z6825,(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,⟨Z3261,(R Z7351 u16 16),Z3261,Z3261⟩⟩,⟨⟨Z365,(R (R Z4956 u86 86) u96 96),Z365,Z365⟩,⟨(R Z1464 u96 96),Z6060,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u49 Z2529 49),(R Z6936 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R Z7467 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z616 u108 108),(R Z5270 u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1873,Z6334,Z1873,Z1873⟩,⟨(R u113 Z2725 113),Z7029,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z4048,Z7639,Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R Z5494 u86 86),Z1019,Z1019⟩,⟨Z2078,Z6718,Z2078,Z2078⟩,⟨(R u107 Z3033 107),Z7281,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u1 Z195 1),Z4845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1217,Z5811,Z1217,Z1217⟩,⟨(R u109 Z2322 109),Z6870,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R Z7393 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z393,(R Z5016 u96 96),Z393,Z393⟩,⟨(R u87 Z1615 87),Z6174,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2579 49),Z6957,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3758,Z7489,Z3758,Z3758⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z5293,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u109 Z1931 109),Z6422,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2812 u23 23),(R Z7072 u28 28),(R Z2812 u23 23),(R Z2812 u23 23)⟩,⟨Z4112,(R Z7677 u64 64),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,Z5683,Z1037,Z1037⟩,⟨Z2094,Z6749,Z2094,Z2094⟩,⟨Z3096,(R Z7304 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R Z269 u14 14),Z4876,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1315 26),Z5854,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2481,Z6898,Z2481,Z2481⟩,⟨Z3397,Z7418,Z3397,Z3397⟩⟩,⟨⟨(R u65 Z449 65),Z5044,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1742,(R Z6242 u16 16),Z1742,Z1742⟩,⟨Z2649,Z6976,Z2649,Z2649⟩,⟨Z3825,Z7567,Z3825,Z3825⟩⟩,⟨⟨Z810,(R Z5321 u86 86),Z810,Z810⟩,⟨Z1982,Z6476,Z1982,Z1982⟩,⟨Z2843,(R Z7166 u64 64),Z2843,Z2843⟩,⟨Z4238,Z7719,Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4743,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R Z5758 u96 96),Z1111,Z1111⟩,⟨(R Z2206 u110 110),Z6780,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 (R u94 Z3191 94) 126),(R Z7330 u16 16),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4927 u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1398,(R Z5990 u28 28),Z1398,Z1398⟩,⟨(R u113 Z2513 113),(R Z6919 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3572,Z7436,Z3572,Z3572⟩⟩,⟨⟨(R u107 Z547 107),Z5207,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1782,(R (R Z6290 u16 16) u64 64),Z1782,Z1782⟩,⟨Z2676,(R Z6997 u28 28),Z2676,Z2676⟩,⟨Z3884,(R (R Z7596 u28 28) u64 64),Z3884,Z3884⟩⟩,⟨⟨(R u26 Z894 26),Z5386,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z2032,(R Z6550 u28 28),Z2032,Z2032⟩,⟨Z2876,Z7190,Z2876,Z2876⟩,⟨(R Z4358 u86 86),(R Z7764 u28 28),(R Z4358 u86 86),(R Z4358 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4572 u96 96),(R Z7851 u64 64),(R u65 Z20 65)⟩,⟨Z992,(R Z5477 u86 86),Z992,Z992⟩,⟨Z2062,Z6694,Z2062,Z2062⟩,⟨Z2946,Z7244,Z2946,Z2946⟩⟩,⟨⟨Z182,Z4794,Z182,Z182⟩,⟨(R u87 Z1194 87),(R Z5785 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u44 (R u43 Z2252 43) 44),Z6835,(R u44 (R u43 Z2252 43) 44),(R u44 (R u43 Z2252 43) 44)⟩,⟨(R u126 Z3292 126),(R (R Z7357 u16 16) u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4962 u86 86),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R u29 Z1490 29) u30 30),Z6072,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u113 Z2549 113),Z6941,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3672,Z7475,Z3672,Z3672⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5274 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1882,Z6344,Z1882,Z1882⟩,⟨Z2750,(R Z7033 u64 64),Z2750,Z2750⟩,⟨Z4074,(R Z7647 u28 28),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4646,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5499 u86 86),Z1025,Z1025⟩,⟨Z2082,Z6724,Z2082,Z2082⟩,⟨(R u107 Z3042 107),(R Z7289 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4860 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1233 87),Z5823,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 Z2326 109),Z6875,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,Z7398,Z3352,Z3352⟩⟩,⟨⟨Z398,Z5021,Z398,Z398⟩,⟨(R (R Z1621 u93 93) u96 96),Z6188,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2604 113),(R Z6961 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3765,Z7501,Z3765,Z3765⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5298,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1955,Z6434,Z1955,Z1955⟩,⟨(R u87 Z2820 87),Z7095,(R u87 Z2820 87),(R u87 Z2820 87)⟩,⟨(R Z4196 u86 86),Z7682,(R Z4196 u86 86),(R Z4196 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,Z5694,Z1042,Z1042⟩,⟨Z2098,Z6762,Z2098,Z2098⟩,⟨(R Z3103 u108 108),(R Z7308 u16 16),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u78 Z282 78),Z4884,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),Z5861,(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R Z2485 u110 110),Z6902,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3462,(R Z7422 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u26 Z469 26),Z5051,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1768,(R Z6250 u16 16),Z1768,Z1768⟩,⟨Z2660,Z6980,Z2660,Z2660⟩,⟨Z3831,Z7572,Z3831,Z3831⟩⟩,⟨⟨(R u78 Z818 78),(R Z5326 u86 86),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1993 u110 110),(R Z6490 u64 64),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2852,(R Z7175 u16 16),Z2852,Z2852⟩,⟨Z4250,(R Z7742 u28 28),Z4250,Z4250⟩⟩⟩,⟨⟨⟨Z146,Z4748,Z146,Z146⟩,⟨(R u87 Z1177 87),(R Z5764 u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2235 107),Z6789,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u94 Z3199 94) 126),(R Z7335 u16 16),(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨Z341,Z4931,Z341,Z341⟩,⟨Z1409,(R Z6026 u64 64),Z1409,Z1409⟩,⟨(R u113 Z2517 113),(R Z6924 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3579,(R Z7445 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u107 Z556 107),(R Z5215 u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1827 107),Z6300,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2680,Z7012,Z2680,Z2680⟩,⟨Z3976,(R Z7617 u64 64),Z3976,Z3976⟩⟩,⟨⟨(R Z932 u86 86),Z5408,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2046,(R Z6564 u28 28),Z2046,Z2046⟩,⟨Z2881,Z7197,Z2881,Z2881⟩,⟨Z4494,Z7804,Z4494,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4580 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R Z5483 u86 86),Z999,Z999⟩,⟨Z2066,(R Z6708 u64 64),Z2066,Z2066⟩,⟨Z2975,(R Z7253 u28 28),Z2975,Z2975⟩⟩,⟨⟨Z187,(R Z4806 u86 86),Z187,Z187⟩,⟨(R u87 Z1199 87),Z5791,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u45 Z2309 45),(R Z6843 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3298,(R Z7372 u16 16),Z3298,Z3298⟩⟩,⟨⟨Z385,Z4996,Z385,Z385⟩,⟨(R u29 Z1576 29),Z6088,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2553 113),(R Z6945 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3684,Z7480,Z3684,Z3684⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z5280,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨(R Z1888 u108 108),Z6356,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u126 Z2768 126),(R Z7052 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩,⟨Z4090,(R (R Z7651 u28 28) u64 64),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4676,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,(R Z5507 u86 86),Z1029,Z1029⟩,⟨Z2086,Z6728,Z2086,Z2086⟩,⟨Z3052,(R Z7295 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z232 65),(R Z4864 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5831,Z1254,Z1254⟩,⟨(R u45 Z2331 45),(R Z6883 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3373,Z7409,Z3373,Z3373⟩⟩,⟨⟨Z402,Z5030,Z402,Z402⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6206,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2616 113),Z6966,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3794,(R Z7526 u28 28),Z3794,Z3794⟩⟩,⟨⟨Z773,Z5303,Z773,Z773⟩,⟨Z1964,(R Z6448 u64 64),Z1964,Z1964⟩,⟨Z2827,Z7111,Z2827,Z2827⟩,⟨(R Z4216 u96 96),(R Z7687 u64 64),(R Z4216 u96 96),(R Z4216 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z5702,Z1096,Z1096⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7318 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z296 u86 86),Z4891,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1387,(R Z5966 u16 16),Z1387,Z1387⟩,⟨(R u49 Z2505 49),(R Z6907 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,Z7427,Z3488,Z3488⟩⟩,⟨⟨(R u78 Z492 78),(R Z5198 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1772,(R Z6264 u16 16),Z1772,Z1772⟩,⟨Z2666,Z6985,Z2666,Z2666⟩,⟨Z3861,Z7576,Z3861,Z3861⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5373 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z2017 u35 35) u47 47),Z6502,(R (R Z2017 u35 35) u47 47),(R (R Z2017 u35 35) u47 47)⟩,⟨(R Z2865 u64 64),(R Z7180 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨(R Z4276 u96 96),(R Z7750 u28 28),(R Z4276 u96 96),(R Z4276 u96 96)⟩⟩⟩,⟨⟨⟨Z161,(R Z4774 u96 96),Z161,Z161⟩,⟨(R u87 Z1181 87),(R Z5769 u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z2239 107),Z6806,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z7339 u16 16),(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩,⟨⟨Z348,(R Z4937 u86 86),Z348,Z348⟩,⟨Z1447,(R Z6038 u16 16),Z1447,Z1447⟩,⟨(R u113 Z2521 113),(R Z6928 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(R Z7450 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z597,(R Z5219 u86 86),Z597,Z597⟩,⟨Z1849,Z6308,Z1849,Z1849⟩,⟨(R u49 Z2694 49),Z7018,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨(R Z4012 u96 96),Z7627,(R Z4012 u96 96),(R Z4012 u96 96)⟩⟩,⟨⟨(R Z957 u23 23),(R Z5447 u86 86),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2050,(R Z6628 u64 64),Z2050,Z2050⟩,⟨Z2885,Z7215,Z2885,Z2885⟩,⟨Z4502,(R Z7816 u64 64),Z4502,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4604,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,(R Z5488 u86 86),Z1008,Z1008⟩,⟨Z2072,Z6714,Z2072,Z2072⟩,⟨(R u126 Z2989 126),Z7270,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z191,(R Z4810 u86 86),Z191,Z191⟩,⟨Z1213,Z5799,Z1213,Z1213⟩,⟨(R u109 Z2318 109),Z6863,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3307,(R Z7379 u16 16),Z3307,Z3307⟩⟩,⟨⟨Z389,(R Z5012 u96 96),Z389,Z389⟩,⟨(R u29 Z1584 29),(R Z6100 u64 64),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2557 113),(R Z6949 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3696,Z7484,Z3696,Z3696⟩⟩,⟨⟨(R u78 Z708 78),Z5286,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u109 Z1918 109),(R Z6400 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,(R Z7060 u16 16),Z2787,Z2787⟩,⟨Z4102,Z7669,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1033,(R Z5668 u96 96),Z1033,Z1033⟩,⟨Z2090,Z6736,Z2090,Z2090⟩,⟨Z3087,(R Z7300 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z244,Z4870,Z244,Z244⟩,⟨(R (R Z1301 u90 90) u93 93),Z5842,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6887,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3388,(R Z7413 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z406,Z5038,Z406,Z406⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2645,(R Z6970 u64 64),Z2645,Z2645⟩,⟨Z3811,Z7553,Z3811,Z3811⟩⟩,⟨⟨(R u78 Z804 78),Z5309,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1973,Z6466,Z1973,Z1973⟩,⟨(R u87 Z2833 87),(R (R Z7136 u28 28) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩,⟨Z4230,(R (R Z7696 u28 28) u64 64),Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4736 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R Z5754 u96 96),Z1102,Z1102⟩,⟨Z2175,(R Z6773 u16 16),Z2175,Z2175⟩,⟨(R u109 Z3145 109),(R (R Z7322 u16 16) u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z328,Z4900,Z328,Z328⟩,⟨Z1391,Z5976,Z1391,Z1391⟩,⟨(R u113 Z2509 113),Z6913,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z7431,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z503 78),Z5202,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1778,(R Z6278 u16 16),Z1778,Z1778⟩,⟨Z2672,(R Z6993 u28 28),Z2672,Z2672⟩,⟨Z3880,(R Z7587 u64 64),Z3880,Z3880⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5378 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2023,(R Z6530 u64 64),Z2023,Z2023⟩,⟨Z2870,(R Z7186 u16 16),Z2870,Z2870⟩,⟨(R Z4337 u86 86),(R Z7757 u28 28),(R Z4337 u86 86),(R Z4337 u86 86)⟩⟩⟩,⟨⟨⟨Z166,Z4780,Z166,Z166⟩,⟨(R u87 Z1185 87),(R Z5774 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u44 (R u43 Z2244 43) 44),(R Z6817 u64 64),(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,⟨Z3238,(R (R Z7343 u16 16) u28 28),Z3238,Z3238⟩⟩,⟨⟨Z357,Z4946,Z357,Z357⟩,⟨(R (R Z1460 u90 90) u96 96),Z6050,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u49 Z2525 49),Z6932,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,Z7463,Z3618,Z3618⟩⟩,⟨⟨Z608,Z5255,Z608,Z608⟩,⟨Z1866,Z6320,Z1866,Z1866⟩,⟨(R u113 Z2714 113),Z7022,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4036,(R Z7632 u64 64),Z4036,Z4036⟩⟩,⟨⟨(R Z962 u23 23),(R Z5453 u86 86),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2054,(R Z6650 u64 64),Z2054,Z2054⟩,⟨Z2889,(R Z7228 u28 28),Z2889,Z2889⟩,⟨(R Z4556 u96 96),Z7828,(R Z4556 u96 96),(R Z4556 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4566 u96 96),(R Z7842 u64 64),(R u1 Z8 1)⟩,⟨Z986,(R Z5474 u86 86),Z986,Z986⟩,⟨Z2059,Z6676,Z2059,Z2059⟩,⟨(R u113 Z2934 113),(R Z7237 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z177,Z4791,Z177,Z177⟩,⟨(R u87 Z1190 87),(R Z5780 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u44 (R u43 Z2249 43) 44),Z6826,(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,⟨Z3262,(R (R Z7352 u16 16) u64 64),Z3262,Z3262⟩⟩,⟨⟨Z366,(R Z4958 u86 86),Z366,Z366⟩,⟨(R (R Z1465 u90 90) u96 96),(R Z6062 u28 28),(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u49 Z2530 49),Z6938,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,Z7470,Z3635,Z3635⟩⟩,⟨⟨(R Z617 u108 108),(R Z5271 u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1875,Z6336,Z1875,Z1875⟩,⟨(R u113 Z2726 113),(R Z7030 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4054,Z7641,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1020,(R Z5495 u86 86),Z1020,Z1020⟩,⟨Z2079,Z6719,Z2079,Z2079⟩,⟨(R u107 Z3035 107),(R Z7282 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u1 Z200 1),Z4846,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1218,Z5815,Z1218,Z1218⟩,⟨(R u109 Z2323 109),Z6871,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,(R (R Z7394 u16 16) u64 64),Z3322,Z3322⟩⟩,⟨⟨Z395,(R Z5017 u96 96),Z395,Z395⟩,⟨(R u87 Z1616 87),Z6176,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2588 49),(R Z6958 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3762,(R Z7491 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z724,Z5294,Z724,Z724⟩,⟨(R u109 Z1936 109),Z6426,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2815,Z7074,Z2815,Z2815⟩,⟨Z4118,Z7678,Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4700,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5687,Z1038,Z1038⟩,⟨Z2095,Z6753,Z2095,Z2095⟩,⟨(R Z3099 u108 108),(R Z7305 u16 16),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z270,Z4878,Z270,Z270⟩,⟨(R u26 Z1316 26),Z5856,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6899,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3399,Z7419,Z3399,Z3399⟩⟩,⟨⟨Z455,Z5046,Z455,Z455⟩,⟨Z1754,(R Z6244 u16 16),Z1754,Z1754⟩,⟨Z2651,Z6977,Z2651,Z2651⟩,⟨Z3826,(R Z7568 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z812,(R Z5322 u86 86),Z812,Z812⟩,⟨Z1988,Z6478,Z1988,Z1988⟩,⟨Z2844,(R Z7169 u64 64),Z2844,Z2844⟩,⟨Z4240,Z7728,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4744,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R Z5760 u96 96),Z1114,Z1114⟩,⟨(R u107 Z2232 107),Z6782,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u94 Z3193 94) 126),(R (R Z7331 u16 16) u64 64),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨Z335,Z4928,Z335,Z335⟩,⟨Z1399,Z6006,Z1399,Z1399⟩,⟨(R u113 Z2514 113),(R Z6920 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3574,Z7439,Z3574,Z3574⟩⟩,⟨⟨(R u107 Z548 107),(R Z5210 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1815 107),(R (R Z6292 u16 16) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2677,(R Z6998 u28 28),Z2677,Z2677⟩,⟨Z3885,Z7608,Z3885,Z3885⟩⟩,⟨⟨Z906,Z5391,Z906,Z906⟩,⟨Z2034,(R Z6554 u28 28),Z2034,Z2034⟩,⟨Z2877,(R Z7192 u28 28),Z2877,Z2877⟩,⟨(R Z4366 u86 86),(R (R Z7765 u28 28) u64 64),(R Z4366 u86 86),(R Z4366 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4574 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z5478 u86 86),Z993,Z993⟩,⟨Z2063,Z6696,Z2063,Z2063⟩,⟨(R u26 Z2950 26),(R Z7247 u64 64),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z184,Z4795,Z184,Z184⟩,⟨(R u87 Z1195 87),(R Z5787 u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 Z2299 45),Z6837,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3293 126),(R (R Z7358 u16 16) u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z380,(R Z4963 u86 86),Z380,Z380⟩,⟨Z1572,Z6074,Z1572,Z1572⟩,⟨(R u113 Z2550 113),Z6942,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3677,Z7476,Z3677,Z3677⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5276 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1884 u108 108),(R Z6346 u64 64),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R Z2755 u62 62),Z7034,(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨(R Z4082 u96 96),(R Z7648 u28 28),(R Z4082 u96 96),(R Z4082 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4648,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1026,(R Z5502 u86 86),Z1026,Z1026⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨(R u107 Z3044 107),(R Z7292 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4861 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1234 87),Z5825,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 Z2327 109),Z6878,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3357,Z7400,Z3357,Z3357⟩⟩,⟨⟨Z399,Z5022,Z399,Z399⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z6194 u28 28),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2605 113),Z6963,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3767,(R Z7502 u28 28),Z3767,Z3767⟩⟩,⟨⟨(R (R (R Z749 u11 11) u16 16) u47 47),Z5299,(R (R (R Z749 u11 11) u16 16) u47 47),(R (R (R Z749 u11 11) u16 16) u47 47)⟩,⟨Z1956,Z6436,Z1956,Z1956⟩,⟨Z2821,(R Z7097 u28 28),Z2821,Z2821⟩,⟨Z4206,Z7683,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4712,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1065 u23 23),Z5697,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2099,(R Z6763 u64 64),Z2099,Z2099⟩,⟨(R Z3104 u108 108),(R Z7309 u16 16),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u78 Z284 78),Z4885,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),Z5863,(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R Z2486 u108 108),Z6903,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3464,Z7423,Z3464,Z3464⟩⟩,⟨⟨(R u26 Z475 26),Z5053,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1769,(R Z6252 u16 16),Z1769,Z1769⟩,⟨Z2663,(R Z6981 u64 64),Z2663,Z2663⟩,⟨Z3854,Z7573,Z3854,Z3854⟩⟩,⟨⟨Z821,(R Z5353 u96 96),Z821,Z821⟩,⟨(R Z1994 u110 110),(R Z6492 u64 64),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2853,(R Z7176 u16 16),Z2853,Z2853⟩,⟨Z4252,(R Z7744 u28 28),Z4252,Z4252⟩⟩⟩,⟨⟨⟨Z158,Z4750,Z158,Z158⟩,⟨(R u87 Z1178 87),(R Z5765 u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2236 107),Z6791,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u94 Z3202 94) 126),(R Z7336 u16 16),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨(R u87 Z343 87),Z4933,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1410,(R Z6028 u64 64),Z1410,Z1410⟩,⟨(R u113 Z2518 113),(R Z6925 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R Z7447 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u107 Z557 107),(R Z5216 u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u107 Z1830 107),Z6302,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2681,Z7014,Z2681,Z2681⟩,⟨Z3984,Z7619,Z3984,Z3984⟩⟩,⟨⟨(R Z933 u90 90),Z5411,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2047,(R (R Z6566 u28 28) u64 64),Z2047,Z2047⟩,⟨Z2882,Z7198,Z2882,Z2882⟩,⟨Z4496,Z7805,Z4496,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4588 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R Z5484 u86 86),Z1001,Z1001⟩,⟨Z2067,(R Z6710 u64 64),Z2067,Z2067⟩,⟨(R u126 Z2978 126),(R Z7255 u28 28),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z188,(R Z4807 u86 86),Z188,Z188⟩,⟨(R u87 Z1200 87),Z5792,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 Z2310 45),(R Z6844 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3301 126),(R Z7373 u16 16),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z386,Z4997,Z386,Z386⟩,⟨Z1578,Z6094,Z1578,Z1578⟩,⟨(R u113 Z2554 113),Z6946,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3688,Z7481,Z3688,Z3688⟩⟩,⟨⟨(R u78 Z702 78),Z5281,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1889 u108 108),Z6384,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u126 Z2771 126),(R Z7053 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z4092,Z7663,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4678,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1030,(R Z5663 u96 96),Z1030,Z1030⟩,⟨Z2087,Z6729,Z2087,Z2087⟩,⟨(R (R (R Z3074 u28 28) u59 59) u64 64),(R Z7296 u16 16),(R (R (R Z3074 u28 28) u59 59) u64 64),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4865 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5834,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u45 Z2334 45),Z6884,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,(R Z7410 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z403,Z5032,Z403,Z403⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6218,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),Z6967,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3799,(R Z7527 u28 28),Z3799,Z3799⟩⟩,⟨⟨Z774,Z5304,Z774,Z774⟩,⟨Z1967,Z6450,Z1967,Z1967⟩,⟨(R u87 Z2828 87),Z7112,(R u87 Z2828 87),(R u87 Z2828 87)⟩,⟨Z4218,(R Z7689 u28 28),Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4728,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1098,Z5704,Z1098,Z1098⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7319 u16 16) u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z300,Z4893,Z300,Z300⟩,⟨Z1388,(R Z5968 u16 16),Z1388,Z1388⟩,⟨(R u113 Z2506 113),Z6909,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z7428,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z496 78),Z5199,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1774,(R Z6266 u16 16),Z1774,Z1774⟩,⟨Z2669,Z6987,Z2669,Z2669⟩,⟨Z3866,(R Z7577 u64 64),Z3866,Z3866⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5375 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z2018 u35 35) u47 47),Z6506,(R (R Z2018 u35 35) u47 47),(R (R Z2018 u35 35) u47 47)⟩,⟨(R Z2866 u64 64),(R Z7183 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩,⟨Z4294,(R (R Z7753 u28 28) u64 64),Z4294,Z4294⟩⟩⟩,⟨⟨⟨Z163,Z4777,Z163,Z163⟩,⟨(R u87 Z1182 87),(R Z5770 u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2240 107),(R Z6808 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z7340 u16 16),(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩,⟨⟨Z353,(R Z4942 u96 96),Z353,Z353⟩,⟨Z1448,(R Z6040 u16 16),Z1448,Z1448⟩,⟨Z2522,(R Z6929 u16 16),Z2522,Z2522⟩,⟨Z3615,(R Z7451 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z599,(R Z5221 u86 86),Z599,Z599⟩,⟨Z1850,(R Z6310 u28 28),Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z7019,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z4016,Z7628,Z4016,Z4016⟩⟩,⟨⟨(R Z958 u23 23),(R Z5448 u86 86),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2051,Z6630,Z2051,Z2051⟩,⟨Z2886,Z7223,Z2886,Z2886⟩,⟨Z4510,(R Z7817 u64 64),Z4510,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4608,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,(R Z5489 u86 86),Z1016,Z1016⟩,⟨Z2073,(R Z6715 u16 16),Z2073,Z2073⟩,⟨(R Z2996 u90 90),(R Z7271 u64 64),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z192,(R Z4812 u86 86),Z192,Z192⟩,⟨Z1214,Z5801,Z1214,Z1214⟩,⟨(R u109 Z2319 109),Z6865,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3315 u96 96),(R (R Z7387 u16 16) u64 64),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z390,(R Z5013 u96 96),Z390,Z390⟩,⟨(R u29 Z1585 29),Z6110,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2558 113),Z6954,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3735,(R Z7485 u64 64),Z3735,Z3735⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z5287,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u109 Z1924 109),Z6402,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2795,(R Z7064 u16 16),Z2795,Z2795⟩,⟨Z4104,Z7670,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,(R Z5671 u96 96),Z1034,Z1034⟩,⟨Z2091,Z6742,Z2091,Z2091⟩,⟨Z3089,(R Z7301 u16 16),Z3089,Z3089⟩⟩,⟨⟨Z247,Z4871,Z247,Z247⟩,⟨(R (R Z1302 u90 90) u93 93),Z5843,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6889,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3390,Z7415,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z414 1),Z5041,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2646,Z6971,Z2646,Z2646⟩,⟨Z3813,(R Z7556 u64 64),Z3813,Z3813⟩⟩,⟨⟨(R u78 Z805 78),Z5311,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1975,Z6468,Z1975,Z1975⟩,⟨Z2834,Z7154,Z2834,Z2834⟩,⟨Z4232,Z7710,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R Z5755 u96 96),Z1105,Z1105⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z6774 u16 16),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,⟨(R u126 Z3185 126),(R Z7325 u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u87 Z329 87),Z4902,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1392,Z5978,Z1392,Z1392⟩,⟨(R u113 Z2510 113),(R Z6916 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z7432,Z3506,Z3506⟩⟩,⟨⟨(R Z509 u90 90),Z5203,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1779,(R Z6280 u16 16),Z1779,Z1779⟩,⟨Z2673,(R Z6994 u28 28),Z2673,Z2673⟩,⟨Z3881,(R Z7590 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5379 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2025,(R Z6532 u64 64),Z2025,Z2025⟩,⟨Z2871,(R (R Z7187 u16 16) u64 64),Z2871,Z2871⟩,⟨(R Z4338 u86 86),(R (R Z7758 u28 28) u64 64),(R Z4338 u86 86),(R Z4338 u86 86)⟩⟩⟩,⟨⟨⟨Z167,Z4781,Z167,Z167⟩,⟨(R u87 Z1186 87),(R Z5775 u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u44 (R u43 Z2245 43) 44),Z6818,(R u44 (R u43 Z2245 43) 44),(R u44 (R u43 Z2245 43) 44)⟩,⟨Z3250,(R Z7345 u16 16),Z3250,Z3250⟩⟩,⟨⟨Z359,Z4949,Z359,Z359⟩,⟨(R (R Z1461 u90 90) u96 96),Z6052,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u49 Z2526 49),Z6933,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,Z7464,Z3619,Z3619⟩⟩,⟨⟨(R Z613 u108 108),Z5257,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1867,Z6322,Z1867,Z1867⟩,⟨(R u113 Z2718 113),Z7023,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4038,(R Z7633 u28 28),Z4038,Z4038⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z5467 u86 86) u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2055,Z6658,Z2055,Z2055⟩,⟨Z2891,Z7232,Z2891,Z2891⟩,⟨(R Z4558 u96 96),(R Z7829 u64 64),(R Z4558 u96 96),(R Z4558 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4568 u96 96),(R Z7845 u64 64),(R u1 Z18 1)⟩,⟨Z989,(R Z5475 u86 86),Z989,Z989⟩,⟨Z2060,(R Z6688 u64 64),Z2060,Z2060⟩,⟨(R u113 Z2937 113),(R Z7238 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z178,Z4792,Z178,Z178⟩,⟨(R u87 Z1191 87),(R Z5782 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u44 (R u43 Z2250 43) 44),(R Z6828 u64 64),(R u44 (R u43 Z2250 43) 44),(R u44 (R u43 Z2250 43) 44)⟩,⟨Z3263,(R (R Z7354 u16 16) u28 28),Z3263,Z3263⟩⟩,⟨⟨Z372,(R Z4959 u86 86),Z372,Z372⟩,⟨(R u29 Z1477 29),(R Z6064 u28 28),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2531 49),Z6939,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R Z7473 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5272 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1876,Z6338,Z1876,Z1876⟩,⟨Z2731,Z7031,Z2731,Z2731⟩,⟨Z4056,(R Z7642 u64 64),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z35,Z4636,Z35,Z35⟩,⟨Z1021,(R Z5496 u86 86),Z1021,Z1021⟩,⟨Z2080,Z6720,Z2080,Z2080⟩,⟨(R u107 Z3037 107),(R Z7286 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u1 Z206 1),Z4848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1219,Z5818,Z1219,Z1219⟩,⟨(R u109 Z2324 109),Z6872,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R (R Z7396 u16 16) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z396,(R Z5018 u96 96),Z396,Z396⟩,⟨Z1617,Z6182,Z1617,Z1617⟩,⟨(R u113 Z2602 113),Z6959,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3763,Z7497,Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z746 u11 11) u16 16) u47 47),Z5295,(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z746 u11 11) u16 16) u47 47)⟩,⟨Z1939,Z6428,Z1939,Z1939⟩,⟨(R u87 Z2817 87),Z7078,(R u87 Z2817 87),(R u87 Z2817 87)⟩,⟨Z4120,Z7680,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4706,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1040,Z5689,Z1040,Z1040⟩,⟨Z2096,Z6758,Z2096,Z2096⟩,⟨(R Z3101 u108 108),(R (R Z7306 u16 16) u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z272 u14 14),Z4879,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1317 26),Z5857,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R Z2483 u108 108) u110 110),(R Z6900 u64 64),(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,⟨Z3433,Z7420,Z3433,Z3433⟩⟩,⟨⟨(R u26 Z462 26),Z5048,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1755,(R Z6246 u16 16),Z1755,Z1755⟩,⟨Z2652,Z6978,Z2652,Z2652⟩,⟨Z3829,Z7570,Z3829,Z3829⟩⟩,⟨⟨(R u78 Z814 78),(R Z5323 u86 86),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1990 u110 110),Z6486,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2846,(R Z7173 u16 16),Z2846,Z2846⟩,⟨Z4242,(R Z7729 u64 64),Z4242,Z4242⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4745,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1175 87),(R Z5762 u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2233 107),Z6785,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3195 126),(R Z7332 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u87 Z336 87),Z4929,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1407,Z6008,Z1407,Z1407⟩,⟨(R u113 Z2515 113),(R Z6921 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,Z7440,Z3575,Z3575⟩⟩,⟨⟨(R u107 Z551 107),(R Z5213 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1818 107),Z6296,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2678,(R Z6999 u28 28),Z2678,Z2678⟩,⟨Z3886,(R Z7611 u64 64),Z3886,Z3886⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z5399,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z2043,(R Z6556 u28 28),Z2043,Z2043⟩,⟨Z2879,Z7194,Z2879,Z2879⟩,⟨(R Z4368 u86 86),(R (R Z7767 u28 28) u64 64),(R Z4368 u86 86),(R Z4368 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4576 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,(R Z5480 u86 86),Z995,Z995⟩,⟨Z2064,(R Z6698 u64 64),Z2064,Z2064⟩,⟨(R u26 Z2962 26),(R Z7249 u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z185,(R Z4804 u86 86),Z185,Z185⟩,⟨(R u87 Z1196 87),Z5789,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 Z2300 45),(R Z6840 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3295,(R (R Z7360 u16 16) u28 28),Z3295,Z3295⟩⟩,⟨⟨Z382,(R Z4965 u86 86),Z382,Z382⟩,⟨(R u29 Z1573 29),Z6078,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2551 113),Z6943,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3679,(R Z7478 u64 64),Z3679,Z3679⟩⟩,⟨⟨(R u109 Z657 109),Z5278,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1885 u108 108),(R Z6348 u64 64),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R Z2756 u62 62),(R Z7035 u64 64),(R Z2756 u62 62),(R Z2756 u62 62)⟩,⟨(R Z4084 u96 96),(R Z7649 u28 28),(R Z4084 u96 96),(R Z4084 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,(R Z5503 u86 86),Z1027,Z1027⟩,⟨Z2084,Z6726,Z2084,Z2084⟩,⟨(R u107 Z3045 107),(R Z7293 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4862 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1237 87),Z5827,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6879,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3359,(R Z7401 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z400,Z5023,Z400,Z400⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z6196 u28 28),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2613 113),Z6964,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3773,Z7508,Z3773,Z3773⟩⟩,⟨⟨(R (R Z750 u11 11) u47 47),Z5300,(R (R Z750 u11 11) u47 47),(R (R Z750 u11 11) u47 47)⟩,⟨Z1959,Z6442,Z1959,Z1959⟩,⟨(R u87 Z2822 87),(R Z7106 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩,⟨Z4208,(R Z7684 u64 64),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1084 87),Z5698,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2100,(R Z6764 u16 16),Z2100,Z2100⟩,⟨Z3105,(R (R Z7310 u16 16) u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z288 78),Z4889,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1360,Z5865,Z1360,Z1360⟩,⟨(R u49 Z2490 49),Z6904,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,(R Z7424 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z486 78),Z5055,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1770,(R (R Z6254 u16 16) u28 28),Z1770,Z1770⟩,⟨Z2664,(R Z6982 u28 28),Z2664,Z2664⟩,⟨Z3858,Z7574,Z3858,Z3858⟩⟩,⟨⟨(R Z828 u96 96),Z5358,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R Z1995 u110 110),(R Z6494 u28 28),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2863,(R Z7177 u16 16),Z2863,Z2863⟩,⟨(R Z4254 u86 86),(R Z7746 u28 28),(R Z4254 u86 86),(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨Z159,Z4768,Z159,Z159⟩,⟨(R u87 Z1179 87),(R Z5767 u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z2237 107),(R Z6792 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7337 u16 16),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z344,Z4934,Z344,Z344⟩,⟨Z1411,Z6034,Z1411,Z1411⟩,⟨(R u113 Z2519 113),(R Z6926 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,(R Z7448 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z565,(R Z5217 u86 86),Z565,Z565⟩,⟨Z1833,Z6304,Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z7015 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4004,Z7623,Z4004,Z4004⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5445 u86 86),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2048,Z6616,Z2048,Z2048⟩,⟨Z2883,(R Z7201 u64 64),Z2883,Z2883⟩,⟨Z4498,Z7806,Z4498,Z4498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4592,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,(R Z5485 u86 86),Z1002,Z1002⟩,⟨Z2068,(R Z6712 u64 64),Z2068,Z2068⟩,⟨(R u126 Z2983 126),(R (R Z7256 u28 28) u64 64),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z189,(R Z4808 u86 86),Z189,Z189⟩,⟨Z1201,Z5797,Z1201,Z1201⟩,⟨(R u45 Z2311 45),(R (R Z6847 u28 28) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3302 126),(R Z7374 u16 16),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,Z4998,Z387,Z387⟩,⟨Z1579,Z6096,Z1579,Z1579⟩,⟨(R u113 Z2555 113),Z6947,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3690,(R Z7482 u64 64),Z3690,Z3690⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z5282,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1890,Z6388,Z1890,Z1890⟩,⟨(R u126 Z2774 126),(R Z7056 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩,⟨Z4094,(R Z7666 u64 64),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,(R Z5666 u96 96),Z1031,Z1031⟩,⟨Z2088,(R Z6730 u64 64),Z2088,Z2088⟩,⟨Z3083,(R (R Z7297 u16 16) u28 28),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z237 65),(R Z4867 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u29 (R u26 Z1261 26) 29),Z5836,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3384,Z7411,Z3384,Z3384⟩⟩,⟨⟨Z404,Z5033,Z404,Z404⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6230 u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6968,Z2626,Z2626⟩,⟨Z3800,(R (R Z7530 u28 28) u64 64),Z3800,Z3800⟩⟩,⟨⟨Z775,Z5306,Z775,Z775⟩,⟨Z1970,(R Z6454 u28 28),Z1970,Z1970⟩,⟨Z2830,Z7114,Z2830,Z2830⟩,⟨Z4220,(R Z7693 u28 28),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4734,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1099,Z5706,Z1099,Z1099⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6769 u16 16) u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7320 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z309,Z4894,Z309,Z309⟩,⟨Z1389,Z5970,Z1389,Z1389⟩,⟨(R u113 Z2507 113),Z6910,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z7429,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z498 78),Z5200,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1775,(R Z6270 u16 16),Z1775,Z1775⟩,⟨Z2670,Z6988,Z2670,Z2670⟩,⟨Z3868,(R Z7578 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5376 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z2020 u47 47),Z6518,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2867,(R Z7184 u16 16),Z2867,Z2867⟩,⟨Z4296,(R Z7754 u28 28),Z4296,Z4296⟩⟩⟩,⟨⟨⟨Z164,Z4778,Z164,Z164⟩,⟨(R u87 Z1183 87),(R Z5771 u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R (R u107 Z2241 107) u108 108),Z6812,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7341 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z354,Z4943,Z354,Z354⟩,⟨Z1449,Z6042,Z1449,Z1449⟩,⟨(R u49 Z2523 49),(R Z6930 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,(R (R Z7452 u28 28) u64 64),Z3616,Z3616⟩⟩,⟨⟨Z603,(R Z5248 u96 96),Z603,Z603⟩,⟨Z1853,(R Z6312 u28 28),Z1853,Z1853⟩,⟨(R u113 Z2712 113),Z7020,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z4020,(R Z7629 u64 64),Z4020,Z4020⟩⟩,⟨⟨(R Z959 u23 23),(R Z5449 u86 86),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2052,Z6638,Z2052,Z2052⟩,⟨Z2887,(R Z7226 u64 64),Z2887,Z2887⟩,⟨Z4512,Z7819,Z4512,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4612,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,(R Z5491 u86 86),Z1017,Z1017⟩,⟨Z2076,Z6716,Z2076,Z2076⟩,⟨(R u107 Z3028 107),Z7274,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z193,(R Z4839 u96 96),Z193,Z193⟩,⟨Z1215,Z5806,Z1215,Z1215⟩,⟨(R u109 Z2320 109),(R Z6868 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,(R Z7388 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z391,(R Z5014 u96 96),Z391,Z391⟩,⟨(R u29 Z1588 29),(R Z6170 u16 16),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2575,Z6955,Z2575,Z2575⟩,⟨Z3739,(R Z7487 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z5289,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u109 Z1925 109),Z6406,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2810 u23 23),(R (R Z7067 u16 16) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z4108,(R Z7672 u64 64),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4692,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1035,Z5676,Z1035,Z1035⟩,⟨Z2092,Z6744,Z2092,Z2092⟩,⟨Z3091,(R Z7302 u16 16),Z3091,Z3091⟩⟩,⟨⟨Z251,Z4872,Z251,Z251⟩,⟨(R Z1304 u90 90),Z5851,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2435,Z6894,Z2435,Z2435⟩,⟨Z3392,Z7416,Z3392,Z3392⟩⟩,⟨⟨(R u65 Z440 65),Z5042,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6238 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2647,(R Z6972 u28 28),Z2647,Z2647⟩,⟨Z3818,(R Z7563 u64 64),Z3818,Z3818⟩⟩,⟨⟨(R u78 Z807 78),(R Z5315 u86 86),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1976,Z6470,Z1976,Z1976⟩,⟨Z2840,Z7159,Z2840,Z2840⟩,⟨Z4234,(R Z7711 u64 64),Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4741 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,(R Z5756 u96 96),Z1107,Z1107⟩,⟨(R (R Z2203 u108 108) u110 110),(R Z6775 u16 16),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,⟨(R u126 Z3186 126),(R Z7327 u16 16),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z331,Z4921,Z331,Z331⟩,⟨Z1393,Z5982,Z1393,Z1393⟩,⟨(R u113 Z2511 113),(R Z6917 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3517,(R Z7433 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R u107 Z542 107),Z5204,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1780,(R Z6282 u16 16),Z1780,Z1780⟩,⟨Z2674,(R Z6995 u28 28),Z2674,Z2674⟩,⟨Z3882,(R Z7592 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5381 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2026,(R Z6542 u28 28),Z2026,Z2026⟩,⟨Z2873,Z7188,Z2873,Z2873⟩,⟨(R Z4346 u86 86),(R Z7759 u28 28),(R Z4346 u86 86),(R Z4346 u86 86)⟩⟩⟩,⟨⟨⟨Z172,Z4783,Z172,Z172⟩,⟨(R u87 Z1187 87),(R Z5776 u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u44 (R u43 Z2246 43) 44),(R Z6819 u28 28),(R u44 (R u43 Z2246 43) 44),(R u44 (R u43 Z2246 43) 44)⟩,⟨Z3258,(R Z7348 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z360,Z4951,Z360,Z360⟩,⟨(R (R Z1462 u90 90) u96 96),Z6054,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u49 Z2527 49),Z6934,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,Z7465,Z3620,Z3620⟩⟩,⟨⟨(R Z614 u108 108),(R Z5268 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1869,Z6330,Z1869,Z1869⟩,⟨(R u113 Z2719 113),Z7024,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4040,Z7636,Z4040,Z4040⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z5468 u86 86) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2056,Z6660,Z2056,Z2056⟩,⟨Z2893,Z7233,Z2893,Z2893⟩,⟨(R Z4560 u96 96),(R Z7836 u64 64),(R Z4560 u96 96),(R Z4560 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4570 u96 96),(R Z7848 u64 64),(R u65 Z19 65)⟩,⟨Z990,(R Z5476 u86 86),Z990,Z990⟩,⟨Z2061,Z6690,Z2061,Z2061⟩,⟨Z2942,Z7240,Z2942,Z2942⟩⟩,⟨⟨Z181,Z4793,Z181,Z181⟩,⟨(R u87 Z1193 87),(R Z5783 u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u44 (R u43 Z2251 43) 44),Z6833,(R u44 (R u43 Z2251 43) 44),(R u44 (R u43 Z2251 43) 44)⟩,⟨(R u126 Z3291 126),(R (R Z7355 u16 16) u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4960 u86 86),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u29 Z1489 29) u30 30),Z6070,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u49 Z2532 49),Z6940,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,Z7474,Z3641,Z3641⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5273 u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1879,Z6342,Z1879,Z1879⟩,⟨Z2734,Z7032,Z2734,Z2734⟩,⟨(R Z4062 u86 86),(R Z7646 u28 28),(R Z4062 u86 86),(R Z4062 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4640,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1024,(R Z5498 u86 86),Z1024,Z1024⟩,⟨Z2081,(R Z6721 u28 28),Z2081,Z2081⟩,⟨(R u107 Z3041 107),Z7288,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4859 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1221,Z5819,Z1221,Z1221⟩,⟨(R u109 Z2325 109),(R Z6873 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R (R Z7397 u16 16) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z397,(R Z5020 u96 96),Z397,Z397⟩,⟨(R u87 Z1618 87),Z6186,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2603 113),Z6960,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3764,(R Z7500 u64 64),Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z5297,(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,⟨Z1943,Z6430,Z1943,Z1943⟩,⟨Z2818,(R Z7081 u64 64),Z2818,Z2818⟩,⟨(R Z4194 u86 86),(R Z7681 u64 64),(R Z4194 u86 86),(R Z4194 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,Z5692,Z1041,Z1041⟩,⟨Z2097,Z6760,Z2097,Z2097⟩,⟨(R Z3102 u108 108),(R Z7307 u16 16),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u78 Z275 78),Z4882,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u26 Z1327 26),Z5859,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R Z2484 u108 108) u110 110),(R Z6901 u16 16),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3460,Z7421,Z3460,Z3460⟩⟩,⟨⟨Z463,Z5050,Z463,Z463⟩,⟨Z1756,(R Z6248 u16 16),Z1756,Z1756⟩,⟨Z2659,Z6979,Z2659,Z2659⟩,⟨Z3830,Z7571,Z3830,Z3830⟩⟩,⟨⟨(R u78 Z816 78),(R Z5324 u86 86),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1991 u110 110),Z6488,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2847,(R Z7174 u16 16),Z2847,Z2847⟩,⟨Z4244,(R Z7732 u64 64),Z4244,Z4244⟩⟩⟩,⟨⟨⟨Z141,Z4747,Z141,Z141⟩,⟨(R u87 Z1176 87),(R Z5763 u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z2234 107),Z6787,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u94 Z3197 94) 126),(R (R Z7333 u16 16) u28 28),(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨(R u87 Z340 87),Z4930,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1408,Z6012,Z1408,Z1408⟩,⟨(R u113 Z2516 113),(R (R Z6922 u16 16) u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3578,(R Z7443 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R u107 Z554 107),(R Z5214 u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u107 Z1819 107),Z6298,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2679,(R (R Z7000 u28 28) u64 64),Z2679,Z2679⟩,⟨Z3974,Z7614,Z3974,Z3974⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5407,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2044,(R Z6562 u28 28),Z2044,Z2044⟩,⟨Z2880,Z7195,Z2880,Z2880⟩,⟨Z4480,(R (R Z7768 u28 28) u64 64),Z4480,Z4480⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4578 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,(R Z5481 u86 86),Z996,Z996⟩,⟨Z2065,(R Z6700 u64 64),Z2065,Z2065⟩,⟨(R u126 Z2973 126),(R Z7251 u28 28),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z186,(R Z4805 u86 86),Z186,Z186⟩,⟨(R u87 Z1197 87),Z5790,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 Z2301 45),(R Z6842 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3296,(R (R (R Z7361 u16 16) u28 28) u64 64),Z3296,Z3296⟩⟩,⟨⟨Z383,(R Z4992 u96 96),Z383,Z383⟩,⟨(R u29 Z1575 29),Z6086,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2552 113),Z6944,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3680,Z7479,Z3680,Z3680⟩⟩,⟨⟨(R u109 Z659 109),Z5279,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1887 u108 108),Z6350,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u126 Z2762 126),(R Z7036 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z4088,(R Z7650 u28 28),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1028,(R Z5505 u86 86),Z1028,Z1028⟩,⟨Z2085,Z6727,Z2085,Z2085⟩,⟨Z3047,(R Z7294 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z231 65),(R Z4863 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1253 u86 86) u96 96),Z5828,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u45 Z2330 45),(R Z6880 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3372,Z7407,Z3372,Z3372⟩⟩,⟨⟨Z401,Z5028,Z401,Z401⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z6202,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2614 113),Z6965,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3793,(R Z7511 u64 64),Z3793,Z3793⟩⟩,⟨⟨Z772,Z5302,Z772,Z772⟩,⟨Z1962,(R Z6446 u64 64),Z1962,Z1962⟩,⟨(R u87 Z2823 87),(R Z7108 u28 28),(R u87 Z2823 87),(R u87 Z2823 87)⟩,⟨(R Z4214 u96 96),(R Z7686 u64 64),(R Z4214 u96 96),(R Z4214 u96 96)⟩⟩⟩,⟨⟨⟨Z87,Z4720,Z87,Z87⟩,⟨(R (R Z1093 u86 86) u93 93),Z5701,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2101,(R Z6765 u16 16),Z2101,Z2101⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7316 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u78 Z291 78),Z4890,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1383 u11 11) u28 28) u59 59),Z5870,(R (R (R Z1383 u11 11) u28 28) u59 59),(R (R (R Z1383 u11 11) u28 28) u59 59)⟩,⟨(R u49 Z2495 49),Z6905,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3467,Z7426,Z3467,Z3467⟩⟩,⟨⟨Z489,(R Z5193 u86 86),Z489,Z489⟩,⟨Z1771,(R Z6262 u16 16),Z1771,Z1771⟩,⟨Z2665,Z6984,Z2665,Z2665⟩,⟨Z3860,Z7575,Z3860,Z3860⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5362,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2006,(R Z6496 u28 28),Z2006,Z2006⟩,⟨(R Z2864 u64 64),(R (R Z7178 u16 16) u28 28),(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨(R Z4256 u86 86),(R (R Z7747 u28 28) u64 64),(R Z4256 u86 86),(R Z4256 u86 86)⟩⟩⟩,⟨⟨⟨Z160,(R Z4769 u86 86),Z160,Z160⟩,⟨(R u87 Z1180 87),(R Z5768 u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2238 107),Z6800,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,(R Z7338 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u87 Z346 87),Z4936,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1412,Z6036,Z1412,Z1412⟩,⟨(R u113 Z2520 113),(R Z6927 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3613,(R Z7449 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z586 u11 11) u16 16) u28 28),(R Z5218 u86 86),(R (R (R Z586 u11 11) u16 16) u28 28),(R (R (R Z586 u11 11) u16 16) u28 28)⟩,⟨Z1837,Z6306,Z1837,Z1837⟩,⟨(R u49 Z2688 49),Z7016,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨(R Z4010 u96 96),(R Z7626 u64 64),(R Z4010 u96 96),(R Z4010 u96 96)⟩⟩,⟨⟨Z936,(R Z5446 u86 86),Z936,Z936⟩,⟨Z2049,(R Z6626 u64 64),Z2049,Z2049⟩,⟨Z2884,(R Z7214 u64 64),Z2884,Z2884⟩,⟨Z4500,(R Z7814 u64 64),Z4500,Z4500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4600,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R Z5487 u86 86),Z1005,Z1005⟩,⟨Z2069,Z6713,Z2069,Z2069⟩,⟨(R u126 Z2984 126),Z7266,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z190,(R Z4809 u86 86),Z190,Z190⟩,⟨Z1212,Z5798,Z1212,Z1212⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R Z6862 u64 64),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,⟨(R u126 Z3304 126),(R (R Z7376 u16 16) u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z388,Z4999,Z388,Z388⟩,⟨Z1582,(R Z6098 u64 64),Z1582,Z1582⟩,⟨(R u113 Z2556 113),Z6948,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3691,Z7483,Z3691,Z3691⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z5284,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨(R u45 Z1892 45),(R Z6398 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2783 u86 86),(R (R Z7058 u16 16) u28 28),(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z4100,Z7667,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z5667 u96 96),Z1032,Z1032⟩,⟨Z2089,(R Z6732 u16 16),Z2089,Z2089⟩,⟨Z3085,(R Z7299 u16 16),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z239 65),Z4868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1296,Z5840,Z1296,Z1296⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6886,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3385,Z7412,Z3385,Z3385⟩⟩,⟨⟨Z405,Z5035,Z405,Z405⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6232 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2628,Z6969,Z2628,Z2628⟩,⟨Z3810,Z7548,Z3810,Z3810⟩⟩,⟨⟨Z776,Z5307,Z776,Z776⟩,⟨Z1972,(R Z6456 u28 28),Z1972,Z1972⟩,⟨(R u87 Z2831 87),(R Z7117 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩,⟨Z4228,(R Z7695 u28 28),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R Z5753 u96 96),Z1101,Z1101⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6771 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7321 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z323 u23 23),Z4897,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1390,Z5972,Z1390,Z1390⟩,⟨(R u113 Z2508 113),Z6912,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,Z7430,Z3501,Z3501⟩⟩,⟨⟨Z500,Z5201,Z500,Z500⟩,⟨Z1777,(R Z6274 u16 16),Z1777,Z1777⟩,⟨Z2671,(R Z6991 u64 64),Z2671,Z2671⟩,⟨Z3875,Z7584,Z3875,Z3875⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5377 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z2021 u35 35) u47 47),Z6520,(R (R Z2021 u35 35) u47 47),(R (R Z2021 u35 35) u47 47)⟩,⟨Z2869,(R Z7185 u16 16),Z2869,Z2869⟩,⟨(R Z4324 u86 86),(R Z7755 u28 28),(R Z4324 u86 86),(R Z4324 u86 86)⟩⟩⟩,⟨⟨⟨Z165,Z4779,Z165,Z165⟩,⟨(R u87 Z1184 87),(R Z5773 u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u44 (R u43 Z2243 43) 44),Z6814,(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨(R (R (R Z3236 u47 47) u59 59) u64 64),(R (R Z7342 u16 16) u64 64),(R (R (R Z3236 u47 47) u59 59) u64 64),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨Z356,Z4944,Z356,Z356⟩,⟨Z1459,Z6044,Z1459,Z1459⟩,⟨(R u49 Z2524 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,Z7462,Z3617,Z3617⟩⟩,⟨⟨Z605,Z5254,Z605,Z605⟩,⟨Z1856,Z6318,Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R Z7021 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4032,(R Z7631 u64 64),Z4032,Z4032⟩⟩,⟨⟨Z960,(R Z5451 u86 86),Z960,Z960⟩,⟨Z2053,Z6646,Z2053,Z2053⟩,⟨Z2888,Z7227,Z2888,Z2888⟩,⟨(R Z4554 u96 96),Z7827,(R Z4554 u96 96),(R Z4554 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R Z5493 u86 86),Z1018,Z1018⟩,⟨Z2077,Z6717,Z2077,Z2077⟩,⟨(R u107 Z3031 107),Z7279,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z194,Z4843,Z194,Z194⟩,⟨Z1216,Z5807,Z1216,Z1216⟩,⟨(R u109 Z2321 109),Z6869,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R (R Z7391 u16 16) u64 64),Z3318,Z3318⟩⟩,⟨⟨Z392,(R Z5015 u96 96),Z392,Z392⟩,⟨Z1591,(R Z6172 u16 16),Z1591,Z1591⟩,⟨(R u49 Z2576 49),Z6956,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3756,(R Z7488 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z5291,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R u109 Z1930 109),(R Z6410 u28 28),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2811 u23 23),Z7070,(R Z2811 u23 23),(R Z2811 u23 23)⟩,⟨Z4110,Z7674,Z4110,Z4110⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4694,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5681,Z1036,Z1036⟩,⟨Z2093,(R Z6747 u64 64),Z2093,Z2093⟩,⟨Z3093,(R Z7303 u16 16),Z3093,Z3093⟩⟩,⟨⟨Z263,Z4875,Z263,Z263⟩,⟨(R (R Z1305 u90 90) u93 93),Z5853,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6897,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3395,Z7417,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z446 65),Z5043,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1731,(R Z6240 u16 16),Z1731,Z1731⟩,⟨Z2648,Z6975,Z2648,Z2648⟩,⟨Z3821,(R Z7566 u64 64),Z3821,Z3821⟩⟩,⟨⟨Z808,(R (R Z5317 u86 86) u96 96),Z808,Z808⟩,⟨Z1979,Z6474,Z1979,Z1979⟩,⟨Z2841,Z7160,Z2841,Z2841⟩,⟨Z4236,Z7714,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4742,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R Z5757 u96 96),Z1108,Z1108⟩,⟨(R (R Z2204 u108 108) u110 110),(R (R Z6778 u16 16) u64 64),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,⟨(R u126 (R u94 Z3188 94) 126),(R Z7328 u16 16),(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4922 u86 86),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1395,Z5984,Z1395,Z1395⟩,⟨(R u113 Z2512 113),(R Z6918 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,(R Z7434 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u107 Z545 107),Z5205,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1781,(R Z6288 u16 16),Z1781,Z1781⟩,⟨Z2675,(R Z6996 u28 28),Z2675,Z2675⟩,⟨Z3883,(R Z7593 u28 28),Z3883,Z3883⟩⟩,⟨⟨Z883,Z5384,Z883,Z883⟩,⟨Z2028,(R Z6548 u28 28),Z2028,Z2028⟩,⟨Z2875,Z7189,Z2875,Z2875⟩,⟨(R Z4348 u86 86),(R (R Z7762 u28 28) u64 64),(R Z4348 u86 86),(R Z4348 u86 86)⟩⟩⟩,⟨⟨⟨Z175,(R Z4784 u86 86),Z175,Z175⟩,⟨(R u87 Z1188 87),(R Z5778 u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u44 (R u43 Z2247 43) 44),Z6823,(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨Z3260,(R Z7349 u16 16),Z3260,Z3260⟩⟩,⟨⟨Z363,(R Z4954 u86 86),Z363,Z363⟩,⟨(R Z1463 u90 90),Z6058,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u49 Z2528 49),Z6935,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7466,Z3632,Z3632⟩⟩,⟨⟨(R Z615 u108 108),(R Z5269 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1870,Z6332,Z1870,Z1870⟩,⟨(R u113 Z2720 113),Z7027,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4046,Z7638,Z4046,Z4046⟩⟩,⟨⟨Z971,(R (R Z5470 u86 86) u96 96),Z971,Z971⟩,⟨Z2057,(R Z6672 u64 64),Z2057,Z2057⟩,⟨(R u49 Z2902 49),Z7234,(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨(R Z4562 u96 96),Z7837,(R Z4562 u96 96),(R Z4562 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24358 ok24358)
