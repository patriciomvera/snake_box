import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s27363 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207763) (lf 3589) (lf 3589)) (node (lf 26147) (lf 30089963544) (lf 26147) (lf 26147)) (node (lf 5840188786643076100) (lf 15418160365626) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29150791) (lf 11291506264078) (lf 29150791) (lf 29150791))) (node (node (lf 52761221) (lf 27431573528) (lf 52761221) (lf 52761221)) (node (lf 8199096845) (lf 21239458846) (lf 8199096845) (lf 8199096845)) (node (lf 14321218848908) (lf 15346491738124) (lf 14321218848908) (lf 14321218848908)) (node (lf 32138698415) (lf 8177087867297812) (lf 32138698415) (lf 32138698415))) (node (node (lf 74257) (lf 27431599180) (lf 74257) (lf 74257)) (node (lf 15179472401) (lf 7471891813004332) (lf 15179472401) (lf 15179472401)) (node (lf 8459670569720008) (lf 15349990849584) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 128757) (lf 6697147621204006) (lf 128757) (lf 128757))) (node (node (lf 21246059654) (lf 12801166832656) (lf 21246059654) (lf 21246059654)) (node (lf 25684698795) (lf 28476211252) (lf 25684698795) (lf 25684698795)) (node (lf 128735) (lf 8387367857063944) (lf 128735) (lf 128735)) (lf 207143))) (node (node (node (lf 75403) (lf 201071) (lf 75403) (lf 75403)) (node (lf 45960839) (lf 30089969688) (lf 45960839) (lf 45960839)) (node (lf 60661447) (lf 27681922112) (lf 60661447) (lf 60661447)) (node (lf 24754071587912) (lf 6697969033705486) (lf 24754071587912) (lf 24754071587912))) (node (node (lf 7118946179815563) (lf 23102248995) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8468586027) (lf 7472852006637598) (lf 8468586027) (lf 8468586027)) (node (lf 32132402831) (lf 16385203297294) (lf 32132402831) (lf 32132402831)) (node (lf 63299305) (lf 14316510158890) (lf 63299305) (lf 63299305))) (node (node (lf 19499129481) (lf 19344142352) (lf 19499129481) (lf 19499129481)) (node (lf 63267473) (lf 7262022529488940) (lf 63267473) (lf 63267473)) (node (lf 32939281045) (lf 14527778299972) (lf 32939281045) (lf 32939281045)) (node (lf 199939) (lf 8175716430542890) (lf 199939) (lf 199939))) (node (node (lf 95899) (lf 7472850127589392) (lf 95899) (lf 95899)) (node (lf 11122667829094444) (lf 27681922100) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 115423) (lf 6906326220285964) (lf 115423) (lf 115423)) (lf 213303))) (node (node (node (lf 39129733) (lf 215423) (lf 39129733) (lf 39129733)) (node (lf 119473) (lf 16522768597016) (lf 119473) (lf 119473)) (node (lf 28104297097) (lf 7895894745720904) (lf 28104297097) (lf 28104297097)) (node (lf 29152811) (lf 6203739358644244) (lf 29152811) (lf 29152811))) (node (node (lf 53828237) (lf 26894700598) (lf 53828237) (lf 53828237)) (node (lf 14914706959) (lf 15414402269214) (lf 14914706959) (lf 14914706959)) (node (lf 15187877393) (lf 29979918396) (lf 15187877393) (lf 15187877393)) (node (lf 15733664309) (lf 16793095694398) (lf 15733664309) (lf 15733664309))) (node (node (lf 23798817417) (lf 8455126335372304) (lf 23798817417) (lf 23798817417)) (node (lf 8201201189) (lf 15416541866030) (lf 8201201189) (lf 8201201189)) (node (lf 111255) (lf 6202638236395528) (lf 111255) (lf 111255)) (node (lf 206095) (lf 7331429738380336) (lf 206095) (lf 206095))) (node (node (lf 21515282572) (lf 15412523221008) (lf 21515282572) (lf 21515282572)) (node (lf 8740691487) (lf 33062966) (lf 8740691487) (lf 8740691487)) (node (lf 58987) (lf 6274107029604364) (lf 58987) (lf 58987)) (lf 198981))) (node (node (node (lf 43848327) (lf 19344949264) (lf 43848327) (lf 43848327)) (node (lf 31590276779) (lf 6556271619103774) (lf 31590276779) (lf 31590276779)) (node (lf 8247326714725514) (lf 8459670142369870) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 117453) (lf 8174888844025876) (lf 117453) (lf 117453))) (node (node (lf 23526186631) (lf 27431573568) (lf 23526186631) (lf 23526186631)) (node (lf 25681546895) (lf 14591636564012) (lf 25681546895) (lf 25681546895)) (node (lf 30253883081) (lf 14525086070822) (lf 30253883081) (lf 30253883081)) (node (lf 126707) (lf 6626916047021092) (lf 126707) (lf 126707))) (node (node (lf 7120103955) (lf 8456225847008272) (lf 7120103955) (lf 7120103955)) (node (lf 10915272581729302) (lf 14179599162414) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 23368217) (lf 7330049980126216) (lf 23368217) (lf 23368217)) (node (lf 210207) (lf 8386962519522364) (lf 210207) (lf 210207))) (node (node (lf 25677872783) (lf 13766999693336) (lf 25677872783) (lf 25677872783)) (node (lf 50164894) (lf 16517668307002) (lf 50164894) (lf 50164894)) (node (lf 27576901) (lf 6697144131543052) (lf 27576901) (lf 27576901)) (lf 216399)))) (node (node (node (node (lf 5639) (lf 217441) (lf 5639) (lf 5639)) (node (lf 10277415978025988) (lf 30089964568) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 30791799493) (lf 14595394670656) (lf 30791799493) (lf 30791799493)) (node (lf 61198023) (lf 14315163262990) (lf 61198023) (lf 61198023))) (node (node (lf 3938827) (lf 32263430168) (lf 3938827) (lf 3938827)) (node (lf 23264578189) (lf 7894102402167838) (lf 23264578189) (lf 23264578189)) (node (lf 6020685853485732934) (lf 14523737072652) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16524813900974) (lf 12941315307556) (lf 16524813900974) (lf 16524813900974))) (node (node (lf 6581132809) (lf 27700034638) (lf 6581132809) (lf 6581132809)) (node (lf 15183667729) (lf 13766999703596) (lf 15183667729) (lf 15183667729)) (node (lf 8459670569717904) (lf 16383601597488) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 65661116) (lf 8175715893671974) (lf 65661116) (lf 65661116))) (node (node (lf 9857674860046344) (lf 7894100523119632) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33737762475) (lf 14045636759604) (lf 33737762475) (lf 33737762475)) (node (lf 108187) (lf 11014211902476) (lf 108187) (lf 108187)) (lf 203051))) (node (node (node (lf 68101) (lf 199029) (lf 68101) (lf 68101)) (node (lf 30915776134) (lf 16519547359256) (lf 30915776134) (lf 30915776134)) (node (lf 9816541705) (lf 16522768597056) (lf 9816541705) (lf 9816541705)) (node (lf 63296231) (lf 8175850111400974) (lf 63296231) (lf 63296231))) (node (node (lf 9434636550935556) (lf 15416273438252) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 6589009423) (lf 7473126884546590) (lf 6589009423) (lf 6589009423)) (node (lf 8389164252630158) (lf 14522665423892) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32409232049) (lf 12942925920304) (lf 32409232049) (lf 32409232049))) (node (node (lf 21647138441) (lf 14587878453264) (lf 21647138441) (lf 21647138441)) (node (lf 7395894803) (lf 7473266202549292) (lf 7395894803) (lf 7395894803)) (node (lf 16796195850388) (lf 5216926054750216) (lf 16796195850388) (lf 16796195850388)) (node (lf 204035) (lf 8175853869497386) (lf 204035) (lf 204035))) (node (node (lf 49100435) (lf 7262018771392528) (lf 49100435) (lf 49100435)) (node (lf 49641133) (lf 16522768597044) (lf 49641133) (lf 49641133)) (node (lf 12391577405141072) (lf 11291505739788) (lf 12391577405141072) (lf 12391577405141072)) (lf 210235))) (node (node (node (lf 43326085) (lf 199041) (lf 43326085) (lf 43326085)) (node (lf 87595) (lf 11840970053662) (lf 87595) (lf 87595)) (node (lf 8177095005538440) (lf 16519551049800) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 120491) (lf 7329639273875476) (lf 120491) (lf 120491))) (node (node (lf 4165213703) (lf 51182646) (lf 4165213703) (lf 4165213703)) (node (lf 32124526251) (lf 11980291202092) (lf 32124526251) (lf 32124526251)) (node (lf 15192072781) (lf 15348108648484) (lf 15192072781) (lf 15192072781)) (node (lf 13096641922902068) (lf 6626366291203108) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 7330463521249416) (lf 11839091529744) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 15717393957) (lf 23370689582) (lf 15717393957) (lf 15717393957)) (node (lf 114375) (lf 11703821554696) (lf 114375) (lf 114375)) (node (lf 220433) (lf 8388197859500080) (lf 220433) (lf 220433))) (node (node (lf 25274951820) (lf 21223193624) (lf 25274951820) (lf 25274951820)) (node (lf 8471211551) (lf 27413485622) (lf 8471211551) (lf 8471211551)) (node (lf 120549) (lf 8174063136557068) (lf 120549) (lf 120549)) (lf 209221))) (node (node (node (lf 52240007) (lf 14587878458896) (lf 52240007) (lf 52240007)) (node (lf 16105367230090) (lf 21223204894) (lf 16105367230090) (lf 16105367230090)) (node (lf 11687544482993220) (lf 16521161662548) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 122479) (lf 7330601346556948) (lf 122479) (lf 122479))) (node (node (lf 27829019279) (lf 32263430208) (lf 27829019279) (lf 27829019279)) (node (lf 6697148857535630) (lf 12804923354156) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 30253883025) (lf 15348110221354) (lf 30253883025) (lf 30253883025)) (node (lf 64344793) (lf 6697971986495524) (lf 64344793) (lf 64344793))) (node (node (lf 11422413333) (lf 13763241601040) (lf 11422413333) (lf 11422413333)) (node (lf 8202774059) (lf 16516061388846) (lf 8202774059) (lf 8202774059)) (node (lf 59093705) (lf 7330462296989704) (lf 59093705) (lf 59093705)) (node (lf 218399) (lf 8387374836385852) (lf 218399) (lf 218399))) (node (node (lf 7824008820896918) (lf 15416273426456) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17071677) (lf 8458018190561338) (lf 17071677) (lf 17071677)) (node (lf 26511909) (lf 6697281570497548) (lf 26511909) (lf 26511909)) (lf 212309)))) (node (node (node (node (lf 4650039322884967428) (lf 197987) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5263726381305709572) (lf 14043757704216) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8036082504795268) (lf 14183613110336) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770855) (lf 6626088460504078) (lf 62770855) (lf 62770855))) (node (node (lf 40704651) (lf 26213908510) (lf 40704651) (lf 40704651)) (node (lf 45438605) (lf 14039999610910) (lf 45438605) (lf 45438605)) (node (lf 6020685853350202382) (lf 14525347691532) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 29679209) (lf 16789606033444) (lf 29679209) (lf 29679209))) (node (node (lf 10876099081) (lf 16522790363232) (lf 10876099081) (lf 10876099081)) (node (lf 5480322201191733264) (lf 15416273436716) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 108227) (lf 14525360274492) (lf 108227) (lf 108227)) (node (lf 6885977045520137278) (lf 6697148158074922) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 8140307) (lf 14038120562704) (lf 8140307) (lf 8140307)) (node (lf 8809175004828826) (lf 26876612660) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 17209720673434) (lf 7328126371634188) (lf 17209720673434) (lf 17209720673434)) (lf 203057))) (node (node (node (lf 18092549) (lf 203659) (lf 18092549) (lf 18092549)) (node (lf 61170343) (lf 15420568410136) (lf 61170343) (lf 61170343)) (node (lf 14114132489) (lf 7473132521691208) (lf 14114132489) (lf 14114132489)) (node (lf 61197001) (lf 11291507836948) (lf 61197001) (lf 61197001))) (node (node (lf 45423243) (lf 26218102830) (lf 45423243) (lf 45423243)) (node (lf 14911036943) (lf 7473264323501086) (lf 14911036943) (lf 14911036943)) (node (lf 13040393805) (lf 28363014180) (lf 13040393805) (lf 13040393805)) (node (lf 16593398636720) (lf 13080633310258) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 28093784719) (lf 6062589015505936) (lf 28093784719) (lf 28093784719)) (node (lf 5516420680164066322) (lf 14591647590444) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 60999) (lf 6624300948789256) (lf 60999) (lf 60999)) (node (lf 215971) (lf 8597242509288496) (lf 215971) (lf 215971))) (node (node (lf 49627803) (lf 14038133676048) (lf 49627803) (lf 49627803)) (node (lf 97855) (lf 15418152481846) (lf 97855) (lf 97855)) (node (lf 30257291424) (lf 12940773193740) (lf 30257291424) (lf 30257291424)) (lf 203069))) (node (node (node (lf 51726981) (lf 10877022256144) (lf 51726981) (lf 51726981)) (node (lf 5372024291182269986) (lf 7048715393062942) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 104011) (lf 7895895282591820) (lf 104011) (lf 104011)) (node (lf 65918635) (lf 7329776712829972) (lf 65918635) (lf 65918635))) (node (node (lf 10611334667) (lf 14182433463354) (lf 10611334667) (lf 10611334667)) (node (lf 32128197295) (lf 8456229605104684) (lf 32128197295) (lf 32128197295)) (node (lf 13040390673) (lf 15349719267364) (lf 13040390673) (lf 13040390673)) (node (lf 64349909) (lf 8596691142857764) (lf 64349909) (lf 64349909))) (node (node (lf 75283) (lf 7259819748120592) (lf 75283) (lf 75283)) (node (lf 15719492117) (lf 12805209617454) (lf 15719492117) (lf 15719492117)) (node (lf 126615) (lf 6625950216243208) (lf 126615) (lf 126615)) (node (lf 205077) (lf 7331292567861298) (lf 205077) (lf 205077))) (node (node (lf 10069198377858070) (lf 15414394371096) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062196767) (lf 28487231542) (lf 17062196767) (lf 17062196767)) (node (lf 124647) (lf 6204150601765900) (lf 124647) (lf 124647)) (lf 221513))) (node (node (node (lf 3359904261) (lf 15412515341840) (lf 3359904261) (lf 3359904261)) (node (lf 8200149547) (lf 15414394382366) (lf 8200149547) (lf 8200149547)) (node (lf 11687544482990092) (lf 14526151952392) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 17074789935) (lf 7331288541329428) (lf 17074789935) (lf 17074789935))) (node (node (lf 27824823943) (lf 14595423774792) (lf 27824823943) (lf 27824823943)) (node (lf 8386960926002318) (lf 14179318131756) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 28105347729) (lf 14526160865322) (lf 28105347729) (lf 28105347729)) (node (lf 33081643224) (lf 8386821859342372) (lf 33081643224) (lf 33081643224))) (node (node (lf 28493292676) (lf 15412515334160) (lf 28493292676) (lf 28493292676)) (node (lf 5660817894048293930) (lf 33057844) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 47643) (lf 6909074462504968) (lf 47643) (lf 47643)) (node (lf 202021) (lf 8389848737566780) (lf 202021) (lf 202021))) (node (node (lf 42286737) (lf 23370685464) (lf 42286737) (lf 42286737)) (node (lf 99907) (lf 14043770820666) (lf 99907) (lf 99907)) (node (lf 117445) (lf 8175712404011020) (lf 117445) (lf 117445)) (lf 210263)))) (node (node (node (node (lf 99973) (lf 201065) (lf 99973) (lf 99973)) (node (lf 10347922430116870) (lf 26862452760) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 20746823) (lf 27413485632) (lf 20746823) (lf 20746823)) (node (lf 119401) (lf 6626775655276558) (lf 119401) (lf 119401))) (node (node (lf 44899979) (lf 15419376713758) (lf 44899979) (lf 44899979)) (node (lf 45435533) (lf 16513910210590) (lf 45435533) (lf 45435533)) (node (lf 28105870991) (lf 14525079779342) (lf 28105870991) (lf 28105870991)) (node (lf 29676113) (lf 16377557605414) (lf 29676113) (lf 29676113))) (node (node (lf 9575649051678728) (lf 11839088898064) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 32392961681) (lf 7261747651579948) (lf 32392961681) (lf 32392961681)) (node (lf 15725791765) (lf 15972898492476) (lf 15725791765) (lf 15725791765)) (node (lf 29672001) (lf 6697285597029418) (lf 29672001) (lf 29672001))) (node (node (lf 15480331) (lf 16512031162384) (lf 15480331) (lf 15480331)) (node (lf 8740173357) (lf 27413485620) (lf 8740173357) (lf 8740173357)) (node (lf 49759) (lf 5991532539160588) (lf 49759) (lf 49759)) (lf 205107))) (node (node (node (lf 9710085) (lf 213919) (lf 9710085) (lf 9710085)) (node (lf 90789) (lf 16520352668696) (lf 90789) (lf 90789)) (node (lf 27030030985) (lf 7473269960645704) (lf 27030030985) (lf 27030030985)) (node (lf 123625) (lf 13078214245396) (lf 123625) (lf 123625))) (node (node (lf 53813901) (lf 51150900) (lf 53813901) (lf 53813901)) (node (lf 14914706987) (lf 7895889108576286) (lf 14914706987) (lf 14914706987)) (node (lf 15187877449) (lf 28366159920) (lf 15187877449) (lf 15187877449)) (node (lf 64874163) (lf 13494292351036) (lf 64874163) (lf 64874163))) (node (node (lf 28089588361) (lf 10877021469712) (lf 28089588361) (lf 28089588361)) (node (lf 63534259) (lf 12805191788590) (lf 63534259) (lf 63534259)) (node (lf 111315) (lf 6624438387743752) (lf 111315) (lf 111315)) (node (lf 206089) (lf 8175717235849264) (lf 206089) (lf 206089))) (node (node (lf 42281613) (lf 7895887229528080) (lf 42281613) (lf 42281613)) (node (lf 17062723131) (lf 27400372278) (lf 17062723131) (lf 17062723131)) (node (lf 58981) (lf 16376747056140) (lf 58981) (lf 58981)) (lf 215361))) (node (node (node (lf 18616839) (lf 26210233360) (lf 18616839) (lf 18616839)) (node (lf 25144679083) (lf 8456090287101982) (lf 25144679083) (lf 25144679083)) (node (lf 53843595) (lf 16520087920716) (lf 53843595) (lf 53843595)) (node (lf 120493) (lf 8596688995374100) (lf 120493) (lf 120493))) (node (node (lf 21378702987) (lf 24997557283) (lf 21378702987) (lf 21378702987)) (node (lf 32123999911) (lf 23102253100) (lf 32123999911) (lf 32123999911)) (node (lf 28105874121) (lf 16795915315236) (lf 28105874121) (lf 28105874121)) (node (lf 64342741) (lf 6908253586874404) (lf 64342741) (lf 64342741))) (node (node (lf 47001235) (lf 11976530484240) (lf 47001235) (lf 47001235)) (node (lf 8470160935) (lf 15416541872174) (lf 8470160935) (lf 8470160935)) (node (lf 23374409) (lf 7329775102217224) (lf 23374409) (lf 23374409)) (node (lf 214297) (lf 8598067411450930) (lf 214297) (lf 214297))) (node (node (lf 21650814607) (lf 23099103256) (lf 21650814607) (lf 21650814607)) (node (lf 17062190623) (lf 14043757707322) (lf 17062190623) (lf 17062190623)) (node (lf 124611) (lf 7330050516997132) (lf 124611) (lf 124611)) (lf 221517))) (node (node (node (lf 27015844487) (lf 26210270224) (lf 27015844487) (lf 27015844487)) (node (lf 8199099917) (lf 21223205918) (lf 8199099917) (lf 8199099917)) (node (lf 54893253) (lf 14519710525452) (lf 54893253) (lf 54893253)) (node (lf 32409245359) (lf 7331425980283924) (lf 32409245359) (lf 32409245359))) (node (node (lf 7259957204161670) (lf 14183643782220) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 6589012497) (lf 23118507052) (lf 6589012497) (lf 6589012497)) (node (lf 32405562057) (lf 16383600024618) (lf 32405562057) (lf 32405562057)) (node (lf 128747) (lf 8175853064191012) (lf 128747) (lf 128747))) (node (node (lf 8138259) (lf 19344157712) (lf 8138259) (lf 8138259)) (node (lf 25685227179) (lf 24997557300) (lf 25685227179) (lf 25685227179)) (node (lf 38427) (lf 8175849306094600) (lf 38427) (lf 38427)) (node (lf 197927) (lf 8177093504442430) (lf 197927) (lf 197927))) (node (node (lf 30107057296) (lf 23386938392) (lf 30107057296) (lf 30107057296)) (node (lf 104131) (lf 7895892866672698) (lf 104131) (lf 104131)) (node (lf 60132005) (lf 8175849842965516) (lf 60132005) (lf 60132005)) (lf 221527))))) (node (node (node (node (node (lf 5637) (lf 211297) (lf 5637) (lf 5637)) (node (lf 84517) (lf 32241641496) (lf 84517) (lf 84517)) (node (lf 5840189336398889988) (lf 16517672001594) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29150759) (lf 11428945218574) (lf 29150759) (lf 29150759))) (node (node (lf 52765321) (lf 27700010008) (lf 52765321) (lf 52765321)) (node (lf 23801976461) (lf 12803045880862) (lf 23801976461) (lf 23801976461)) (node (lf 106063) (lf 14522663326732) (lf 106063) (lf 106063)) (node (lf 16524813913294) (lf 11704364717092) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 2285640201) (lf 14596229081166) (lf 2285640201) (lf 2285640201)) (node (lf 8737020433) (lf 7894104281216044) (lf 8737020433) (lf 8737020433)) (node (lf 7895689420968080) (lf 14526162438192) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 65923773) (lf 6697972254930982) (lf 65923773) (lf 65923773))) (node (node (lf 19244814706696) (lf 7049675586696208) (lf 19244814706696) (lf 19244814706696)) (node (lf 25684694683) (lf 30089969716) (lf 25684694683) (lf 25684694683)) (node (lf 114331) (lf 8177086256685064) (lf 114331) (lf 114331)) (lf 208167))) (node (node (node (lf 99979) (lf 205711) (lf 99979) (lf 99979)) (node (lf 60645031) (lf 32241647640) (lf 60645031) (lf 60645031)) (node (lf 54365831) (lf 15421642156096) (lf 54365831) (lf 54365831)) (node (lf 24754071586888) (lf 7331287736023054) (lf 24754071586888) (lf 24754071586888))) (node (node (lf 72205) (lf 23103045676) (lf 72205) (lf 72205)) (node (lf 6589011471) (lf 7895064474849310) (lf 6589011471) (lf 6589011471)) (node (lf 8389164252632262) (lf 28361959444) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 63299281) (lf 16378094476330) (lf 63299281) (lf 63299281))) (node (node (lf 21647138445) (lf 13763241586704) (lf 21647138445) (lf 21647138445)) (node (lf 16516476655760) (lf 7895341231806508) (lf 16516476655760) (lf 16516476655760)) (node (lf 16796599297220) (lf 15352412020804) (lf 16796599297220) (lf 16796599297220)) (node (lf 201607) (lf 8386822664648746) (lf 201607) (lf 201607))) (node (node (lf 41760403) (lf 7895062595801104) (lf 41760403) (lf 41760403)) (node (lf 21723960603692) (lf 15421642156084) (lf 21723960603692) (lf 21723960603692)) (node (lf 114383) (lf 7328538688497676) (lf 114383) (lf 114383)) (lf 214327))) (node (node (node (lf 43324037) (lf 217471) (lf 43324037) (lf 43324037)) (node (lf 61170313) (lf 30097850392) (lf 61170313) (lf 61170313)) (node (lf 31327621769) (lf 8458844703336520) (lf 31327621769) (lf 31327621769)) (node (lf 122603) (lf 6274108103346196) (lf 122603) (lf 122603))) (node (node (lf 7189451020506244) (lf 27431573558) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 23802500775) (lf 16513913905182) (lf 23802500775) (lf 23802500775)) (node (lf 13040392777) (lf 14522669618212) (lf 13040392777) (lf 13040392777)) (node (lf 15729994293) (lf 6626091413294116) (lf 15729994293) (lf 15729994293))) (node (node (lf 28093784713) (lf 10877037722640) (lf 28093784713) (lf 28093784713)) (node (lf 8201201173) (lf 16516057688110) (lf 8201201173) (lf 8201201173)) (node (lf 108231) (lf 6695219449309192) (lf 108231) (lf 108231)) (node (lf 211217) (lf 8386960908909616) (lf 211217) (lf 211217))) (node (node (lf 25274954900) (lf 16512034856976) (lf 25274954900) (lf 25274954900)) (node (lf 17062723119) (lf 16519547359286) (lf 17062723119) (lf 17062723119)) (node (lf 54851) (lf 6625950753114124) (lf 54851) (lf 54851)) (lf 200005))) (node (node (node (lf 52236935) (lf 26210238480) (lf 52236935) (lf 52236935)) (node (lf 12805221734026) (lf 11978412153886) (lf 12805221734026) (lf 12805221734026)) (node (lf 105037) (lf 16520356356174) (lf 105037) (lf 105037)) (node (lf 117421) (lf 8597101312237588) (lf 117421) (lf 117421))) (node (node (lf 27821153927) (lf 27700010048) (lf 27821153927) (lf 27821153927)) (node (lf 32128196263) (lf 15416273430572) (lf 32128196263) (lf 32128196263)) (node (lf 32401366729) (lf 15349719791654) (lf 32401366729) (lf 32401366729)) (node (lf 126695) (lf 6697284791723044) (lf 126695) (lf 126695))) (node (node (lf 11415071251) (lf 19341535248) (lf 11415071251) (lf 11415071251)) (node (lf 95803) (lf 14591916025902) (lf 95803) (lf 95803)) (node (lf 59093717) (lf 6626774849970184) (lf 59093717) (lf 59093717)) (node (lf 213279) (lf 8598068753628220) (lf 213279) (lf 213279))) (node (node (lf 25677346447) (lf 14041878648856) (lf 25677346447) (lf 25677346447)) (node (lf 25684434078) (lf 24997560378) (lf 25684434078) (lf 25684434078)) (node (lf 27576869) (lf 7330462833860620) (lf 27576869) (lf 27576869)) (lf 221519)))) (node (node (node (node (lf 9735) (lf 218465) (lf 9735) (lf 9735)) (node (lf 10280715588487714) (lf 32241642520) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 30791801541) (lf 15420031537216) (lf 30791801541) (lf 30791801541)) (node (lf 61197991) (lf 16376747580430) (lf 61197991) (lf 61197991))) (node (node (lf 11278859) (lf 51182616) (lf 11278859) (lf 11278859)) (node (lf 45438629) (lf 8457052359783454) (lf 45438629) (lf 45438629)) (node (lf 6020121941324106766) (lf 15348370793484) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16524812852398) (lf 13078754262052) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 10876100105) (lf 15421668114516) (lf 10876100105) (lf 10876100105)) (node (lf 10700453750265872) (lf 14041878659116) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 8459670569193616) (lf 16385212210224) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 33355375) (lf 8386822127777830) (lf 33355375) (lf 33355375))) (node (node (lf 19253271211016) (lf 8457050480735248) (lf 19253271211016) (lf 19253271211016)) (node (lf 6697975103968410) (lf 14183076237364) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 128715) (lf 5780013988191244) (lf 128715) (lf 128715)) (lf 204075))) (node (node (node (lf 3412485) (lf 200053) (lf 3412485) (lf 3412485)) (node (lf 85669) (lf 26876612632) (lf 85669) (lf 85669)) (node (lf 14114132549) (lf 30097850432) (lf 14114132549) (lf 14114132549)) (node (lf 61198025) (lf 8386956345506830) (lf 61198025) (lf 61198025))) (node (node (lf 4830535838627795972) (lf 15419380383788) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14911036967) (lf 7895339352758302) (lf 14911036967) (lf 14911036967)) (node (lf 8389164117101710) (lf 14523739169812) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 63296209) (lf 13492681738288) (lf 63296209) (lf 63296209))) (node (node (lf 23794622089) (lf 15412515319824) (lf 23794622089) (lf 23794622089)) (node (lf 7932765715) (lf 14179330726956) (lf 7932765715) (lf 7932765715)) (node (lf 45639) (lf 11013942417416) (lf 45639) (lf 45639)) (node (lf 205711) (lf 8598066337709098) (lf 205711) (lf 205711))) (node (node (lf 49100427) (lf 7473125005498384) (lf 49100427) (lf 49100427)) (node (lf 49641133) (lf 30097850420) (lf 49641133) (lf 49641133)) (node (lf 30255981217) (lf 11703822603276) (lf 30255981217) (lf 30255981217)) (lf 212283))) (node (node (node (lf 51714693) (lf 201089) (lf 51714693) (lf 51714693)) (node (lf 7931189803) (lf 11840970577950) (lf 7931189803) (lf 7931189803)) (node (lf 8177644761352328) (lf 7473270497516620) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65920747) (lf 8596276678510612) (lf 65920747) (lf 65920747))) (node (node (lf 6316368399) (lf 26221248570) (lf 6316368399) (lf 6316368399)) (node (lf 25682075303) (lf 7048854711065644) (lf 25682075303) (lf 25682075303)) (node (lf 13040392721) (lf 14523743364132) (lf 13040392721) (lf 13040392721)) (node (lf 25579375077428) (lf 6696735035905060) (lf 25579375077428) (lf 25579375077428))) (node (node (lf 7330465535302796) (lf 6556132301101072) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 15717393941) (lf 23386942510) (lf 15717393941) (lf 15717393941)) (node (lf 126687) (lf 12116138418184) (lf 126687) (lf 126687)) (node (lf 198933) (lf 8599304093605936) (lf 198933) (lf 198933))) (node (node (lf 81439) (lf 13765120637976) (lf 81439) (lf 81439)) (node (lf 17062196791) (lf 16520352668726) (lf 17062196791) (lf 17062196791)) (node (lf 124645) (lf 8596275604768780) (lf 124645) (lf 124645)) (lf 211273))) (node (node (node (lf 6977933276680327) (lf 14587878475280) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 16105367754378) (lf 13765120649246) (lf 16105367754378) (lf 16105367754378)) (node (lf 5984022775292528652) (lf 16522772275296) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17075330639) (lf 8597238751192084) (lf 17075330639) (lf 17075330639))) (node (node (lf 23529856651) (lf 51182656) (lf 23529856651) (lf 23529856651)) (node (lf 8386960926004390) (lf 23102254124) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 32401366673) (lf 14523744937002) (lf 32401366673) (lf 32401366673)) (node (lf 125673) (lf 6909078220601380) (lf 125673) (lf 125673))) (node (node (lf 9716666117399556) (lf 14038120556560) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 16524801587) (lf 16804916) (lf 16524801587) (lf 16524801587)) (node (lf 115417) (lf 6626912288924680) (lf 115417) (lf 115417)) (node (lf 220447) (lf 8177093236006972) (lf 220447) (lf 220447))) (node (node (lf 7824008820896910) (lf 16515789248536) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17071665) (lf 13768892911674) (lf 17071665) (lf 17071665)) (node (lf 119525) (lf 6697968765270028) (lf 119525) (lf 119525)) (lf 217429)))) (node (node (node (node (lf 69253) (lf 200035) (lf 69253) (lf 69253)) (node (lf 45435525) (lf 15418152481816) (lf 45435525) (lf 45435525)) (node (lf 8036632260609156) (lf 14595931543616) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64868007) (lf 6696457205206030) (lf 64868007) (lf 64868007))) (node (node (lf 44898955) (lf 13770109259806) (lf 44898955) (lf 44898955)) (node (lf 49636013) (lf 14177439088670) (lf 49636013) (lf 49636013)) (node (lf 28105873095) (lf 16795909023756) (lf 28105873095) (lf 28105873095)) (node (lf 15195755057) (lf 11704633152550) (lf 15195755057) (lf 15195755057))) (node (node (lf 10884489741) (lf 30115953760) (lf 10884489741) (lf 10884489741)) (node (lf 46489261) (lf 16515789258796) (lf 46489261) (lf 46489261)) (node (lf 124627) (lf 13494272165948) (lf 124627) (lf 124627)) (node (lf 33350241) (lf 7330466860392490) (lf 33350241) (lf 33350241))) (node (node (lf 8140299) (lf 14175560040464) (lf 8140299) (lf 8140299)) (node (lf 8809037429298330) (lf 14183613110324) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 25475669) (lf 11015017211916) (lf 25475669) (lf 25475669)) (lf 197939))) (node (node (node (lf 5511685) (lf 215971) (lf 5511685) (lf 5511685)) (node (lf 85641) (lf 16520084232216) (lf 85641) (lf 85641)) (node (lf 5911824443228325896) (lf 7895344989902920) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 119525) (lf 11703824700436) (lf 119525) (lf 119525))) (node (node (lf 53811851) (lf 15419380908078) (lf 53811851) (lf 53811851)) (node (lf 8468059687) (lf 7895476791712798) (lf 8468059687) (lf 8468059687)) (node (lf 15187877453) (lf 29973626916) (lf 15187877453) (lf 15187877453)) (node (lf 124531) (lf 14317583900722) (lf 124531) (lf 124531))) (node (node (lf 28097979023) (lf 10877018323984) (lf 28097979023) (lf 28097979023)) (node (lf 5516420955041973266) (lf 8459665578967084) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 36375) (lf 7327988395808776) (lf 36375) (lf 36375)) (node (lf 222127) (lf 6697973597108272) (lf 222127) (lf 222127))) (node (node (lf 40708749) (lf 7473262444452880) (lf 40708749) (lf 40708749)) (node (lf 8740697655) (lf 16517668303926) (lf 8740697655) (lf 8740697655)) (node (lf 15491735330976) (lf 13490529011724) (lf 15491735330976) (lf 15491735330976)) (lf 209815))) (node (node (node (lf 69127) (lf 13421542128656) (lf 69127) (lf 69127)) (node (lf 5372023466279846922) (lf 7189452882466846) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 20748875) (lf 8458845240207436) (lf 20748875) (lf 20748875)) (node (lf 61707947) (lf 6204151675507732) (lf 61707947) (lf 61707947))) (node (node (lf 10611334663) (lf 14594750326842) (lf 10611334663) (lf 10611334663)) (node (lf 32124526223) (lf 11980307455020) (lf 32124526223) (lf 32124526223)) (node (lf 15187874321) (lf 14525353983012) (lf 15187874321) (lf 15187874321)) (node (lf 125669) (lf 6274934884556836) (lf 125669) (lf 125669))) (node (node (lf 13380115) (lf 7470925982226448) (lf 13380115) (lf 13380115)) (node (lf 15717386773) (lf 13767268139054) (lf 15717386773) (lf 15717386773)) (node (lf 8670640303869078) (lf 6696318960945160) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 206101) (lf 8175717504284722) (lf 206101) (lf 206101))) (node (node (lf 10069198377858062) (lf 16513910193176) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8470158879) (lf 16522768597046) (lf 8470158879) (lf 8470158879)) (node (lf 118467) (lf 6274519346467852) (lf 118467) (lf 118467)) (lf 211277))) (node (node (node (lf 9804456457) (lf 15419373043728) (lf 9804456457) (lf 9804456457)) (node (lf 6588487181) (lf 16513910204446) (lf 6588487181) (lf 6588487181)) (node (lf 54893259) (lf 14527762571272) (lf 54893259) (lf 54893259)) (node (lf 6597710796861000750) (lf 8175713477752852) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 27829026447) (lf 15420057501768) (lf 27829026447) (lf 27829026447)) (node (lf 8386960790473870) (lf 14591636565036) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 32405562061) (lf 14527771484202) (lf 32405562061) (lf 32405562061)) (node (lf 128635) (lf 8597928093448228) (lf 128635) (lf 128635))) (node (node (lf 77335) (lf 16512031156240) (lf 77335) (lf 77335)) (node (lf 5660817894048293914) (lf 24981304372) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 42571) (lf 7331286930716680) (lf 42571) (lf 42571)) (node (lf 204069) (lf 7331843934292030) (lf 204069) (lf 204069))) (node (node (lf 59064991) (lf 13767268129816) (lf 59064991) (lf 59064991)) (node (lf 35395) (lf 7895480549809210) (lf 35395) (lf 35395)) (node (lf 117413) (lf 8386818638116876) (lf 117413) (lf 117413)) (lf 213335)))) (node (node (node (node (lf 71303) (lf 207209) (lf 71303) (lf 71303)) (node (lf 10351222040579618) (lf 27400372248) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 54366919) (lf 14596199980096) (lf 54366919) (lf 54366919)) (node (lf 24754071587940) (lf 6697144399978510) (lf 24754071587940) (lf 24754071587940))) (node (node (lf 53288587) (lf 16518888349726) (lf 53288587) (lf 53288587)) (node (lf 6626779844921484) (lf 21239463966) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 32132931215) (lf 15349713500174) (lf 32132931215) (lf 32132931215)) (node (lf 29676081) (lf 12117486886954) (lf 29676081) (lf 29676081))) (node (node (lf 9575653213215756) (lf 19340996624) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 46488209) (lf 7472853885685804) (lf 46488209) (lf 46488209)) (node (lf 6128983214411523140) (lf 16383604743228) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 51569016896) (lf 6697972791801898) (lf 51569016896) (lf 51569016896))) (node (node (lf 81563) (lf 19360415760) (lf 81563) (lf 81563)) (node (lf 8202775085) (lf 14596199980084) (lf 8202775085) (lf 8202775085)) (node (lf 48719) (lf 6202638773266444) (lf 48719) (lf 48719)) (lf 212277))) (node (node (node (lf 18098693) (lf 210303) (lf 18098693) (lf 18098693)) (node (lf 84617) (lf 27681922072) (lf 84617) (lf 84617)) (node (lf 28104298121) (lf 7895482428857416) (lf 28104298121) (lf 28104298121)) (node (lf 63296201) (lf 13490531108884) (lf 63296201) (lf 63296201))) (node (node (lf 27560059533) (lf 30115938356) (lf 27560059533) (lf 27560059533)) (node (lf 14910510607) (lf 8458839066191902) (lf 14910510607) (lf 14910510607)) (node (lf 10892382737) (lf 29976772656) (lf 10892382737) (lf 10892382737)) (node (lf 65922739) (lf 14318926078012) (lf 65922739) (lf 65922739))) (node (node (lf 23798817421) (lf 7047751441333264) (lf 23798817421) (lf 23798817421)) (node (lf 63530642) (lf 23370688558) (lf 63530642) (lf 63530642)) (node (lf 114393) (lf 7328125834763272) (lf 114393) (lf 114393)) (node (lf 203021) (lf 8386823469955120) (lf 203021) (lf 203021))) (node (node (lf 49627797) (lf 8458837187143696) (lf 49627797) (lf 49627797)) (node (lf 8740695599) (lf 28476211254) (lf 8740695599) (lf 8740695599)) (node (lf 51779) (lf 16789063919628) (lf 51779) (lf 51779)) (lf 217409))) (node (node (node (lf 10231303) (lf 12801167619088) (lf 10231303) (lf 10231303)) (node (lf 31587130027) (lf 11840989452318) (lf 31587130027) (lf 31587130027)) (node (lf 61710027) (lf 7895895551027278) (lf 61710027) (lf 61710027)) (node (lf 123621) (lf 6274932737073172) (lf 123621) (lf 123621))) (node (node (lf 23526186635) (lf 24997561914) (lf 23526186635) (lf 23526186635)) (node (lf 25681548943) (lf 13766999697452) (lf 25681548943) (lf 25681548943)) (node (lf 30253883085) (lf 16797525927972) (lf 30253883085) (lf 30253883085)) (node (lf 126583) (lf 7330466055086116) (lf 126583) (lf 126583))) (node (node (lf 47003283) (lf 6556269740055568) (lf 47003283) (lf 47003283)) (node (lf 10911423350197270) (lf 16516057694254) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 23374361) (lf 6626362533106696) (lf 23374361) (lf 23374361)) (node (lf 217369) (lf 6909218880781372) (lf 217369) (lf 217369))) (node (node (lf 25677872795) (lf 23099627544) (lf 25677872795) (lf 25677872795)) (node (lf 25684696735) (lf 14181197185082) (lf 25684696735) (lf 25684696735)) (node (lf 16661580728514) (lf 8596687921632268) (lf 16661580728514) (lf 16661580728514)) (lf 210255))) (node (node (node (lf 52761223) (lf 26213891096) (lf 52761223) (lf 52761223)) (node (lf 8200149541) (lf 14039999605790) (lf 8200149541) (lf 8200149541)) (node (lf 28105345677) (lf 15344344246284) (lf 28105345677) (lf 28105345677)) (node (lf 32409243343) (lf 8175850916707348) (lf 32409243343) (lf 32409243343))) (node (node (lf 7259959083474570) (lf 14595960645708) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15179472429) (lf 12804924929068) (lf 15179472429) (lf 15179472429)) (node (lf 30253879953) (lf 16795916888106) (lf 30253879953) (lf 30253879953)) (node (lf 128699) (lf 8598065532402724) (lf 128699) (lf 128699))) (node (node (lf 14433815) (lf 14587878468624) (lf 14433815) (lf 14433815)) (node (lf 25416263339) (lf 26862452788) (lf 25416263339) (lf 25416263339)) (node (lf 63003) (lf 8386955540200456) (lf 63003) (lf 63003)) (node (lf 200999) (lf 8599305972654142) (lf 200999) (lf 200999))) (node (node (lf 18979) (lf 16803864) (lf 18979) (lf 18979)) (node (lf 100933) (lf 8458842824288314) (lf 100933) (lf 100933)) (node (lf 118375) (lf 8386956077071372) (lf 118375) (lf 118375)) (lf 210267))))) (node (node (node (node (node (lf 9733) (lf 213345) (lf 9733) (lf 9733)) (node (lf 7125355013) (lf 33056792) (lf 7125355013) (lf 7125355013)) (node (lf 28642218693) (lf 14045636759616) (lf 28642218693) (lf 28642218693)) (node (lf 62771943) (lf 12116139991054) (lf 62771943) (lf 62771943))) (node (node (lf 13763258682500) (lf 28505319448) (lf 13763258682500) (lf 13763258682500)) (node (lf 46488235) (lf 7049677465744414) (lf 46488235) (lf 46488235)) (node (lf 14919441935) (lf 14523468636172) (lf 14919441935) (lf 14919441935)) (node (lf 16524813913262) (lf 12116681580580) (lf 16524813913262) (lf 16524813913262))) (node (node (lf 6581132813) (lf 15420862808142) (lf 6581132813) (lf 6581132813)) (node (lf 15183667757) (lf 8457054238831660) (lf 15183667757) (lf 15183667757)) (node (lf 8458639374389392) (lf 15350796159024) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 128701) (lf 6909078489036838) (lf 128701) (lf 128701))) (node (node (lf 9857674860046344) (lf 7190413076100112) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33738815147) (lf 32241647668) (lf 33738815147) (lf 33738815147)) (node (lf 108235) (lf 8388192490790920) (lf 108235) (lf 108235)) (lf 197931))) (node (node (node (lf 99987) (lf 209263) (lf 99987) (lf 99987)) (node (lf 60640903) (lf 33062936) (lf 60640903) (lf 60640903)) (node (lf 60657287) (lf 16521157978176) (lf 60657287) (lf 60657287)) (node (lf 63296231) (lf 8175712672446478) (lf 63296231) (lf 63296231))) (node (node (lf 6044260869) (lf 26217578540) (lf 6044260869) (lf 6044260869)) (node (lf 14911036971) (lf 8458014432464926) (lf 14911036971) (lf 14911036971)) (node (lf 7825252091006094) (lf 14521860114452) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 63299249) (lf 16790411339818) (lf 63299249) (lf 63299249))) (node (node (lf 23794622093) (lf 14038120542224) (lf 23794622093) (lf 23794622093)) (node (lf 91699) (lf 8458291189422124) (lf 91699) (lf 91699)) (node (lf 14872050501780) (lf 15971289976900) (lf 14872050501780) (lf 14872050501780)) (node (lf 201987) (lf 8597928898754602) (lf 201987) (lf 201987))) (node (node (lf 41760395) (lf 8458012553416720) (lf 41760395) (lf 41760395)) (node (lf 21723557161004) (lf 16521157978164) (lf 21723557161004) (lf 21723557161004)) (node (lf 114335) (lf 8172963624921100) (lf 114335) (lf 114335)) (lf 219447))) (node (node (node (lf 51712645) (lf 219519) (lf 51712645) (lf 51712645)) (node (lf 119433) (lf 32245342232) (lf 119433) (lf 119433)) (node (lf 8177645701663940) (lf 14595405686856) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 128747) (lf 6625951826855956) (lf 128747) (lf 128747))) (node (node (lf 73231) (lf 30115938358) (lf 73231) (lf 73231)) (node (lf 25682075307) (lf 11980288056364) (lf 25682075307) (lf 25682075307)) (node (lf 15187876425) (lf 15347303339044) (lf 15187876425) (lf 15187876425)) (node (lf 25579378755668) (lf 6204153822991396) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 28097987217) (lf 6133919832889360) (lf 28097987217) (lf 28097987217)) (node (lf 15719492147) (lf 23386941486) (lf 15719492147) (lf 15719492147)) (node (lf 126675) (lf 7328538151626760) (lf 126675) (lf 126675)) (node (lf 215313) (lf 8598067143015472) (lf 215313) (lf 215313))) (node (node (lf 25274954892) (lf 11840967949336) (lf 25274954892) (lf 25274954892)) (node (lf 17062723103) (lf 26876612662) (lf 17062723103) (lf 17062723103)) (node (lf 6381115388755739682) (lf 6696319497816076) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 202053))) (node (node (node (lf 39657095) (lf 14044983498768) (lf 39657095) (lf 39657095)) (node (lf 16105367754923) (lf 11978428406814) (lf 16105367754923) (lf 16105367754923)) (node (lf 10354461197) (lf 8459670947676244) (lf 10354461197) (lf 10354461197)) (node (lf 105133) (lf 6626913899537428) (lf 105133) (lf 105133))) (node (node (lf 23529857679) (lf 28505319488) (lf 23529857679) (lf 23529857679)) (node (lf 32123997839) (lf 16515789252652) (lf 32123997839) (lf 32123997839)) (node (lf 28105872017) (lf 15349988228134) (lf 28105872017) (lf 28105872017)) (node (lf 126709) (lf 7330603494040612) (lf 126709) (lf 126709))) (node (node (lf 7120103941) (lf 12801165256720) (lf 7120103941) (lf 7120103941)) (node (lf 8471737907) (lf 8459665847402542) (lf 8471737907) (lf 8471737907)) (node (lf 56994505) (lf 6697143594672136) (lf 56994505) (lf 56994505)) (node (lf 215327) (lf 7331843665856572) (lf 215327) (lf 215327))) (node (node (lf 25677344399) (lf 14179318126616) (lf 25677344399) (lf 25677344399)) (node (lf 50158750) (lf 7261749530628154) (lf 50158750) (lf 50158750)) (node (lf 30722629) (lf 8174887770284044) (lf 30722629) (lf 30722629)) (lf 201041)))) (node (node (node (node (lf 9739) (lf 220075) (lf 9739) (lf 9739)) (node (lf 10280714512909316) (lf 33057816) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8036632798268098) (lf 16519547359296) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64872167) (lf 6625951021549582) (lf 64872167) (lf 64872167))) (node (node (lf 11279883) (lf 26213902366) (lf 11279883) (lf 11279883)) (node (lf 25412589197) (lf 12803062133790) (lf 25412589197) (lf 25412589197)) (node (lf 6020685853485732878) (lf 14525079255052) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16455422287022) (lf 13491071125540) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 10884489743) (lf 16521179750484) (lf 10884489743) (lf 10884489743)) (node (lf 10703754299202604) (lf 14179318136876) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 43603) (lf 14525089216562) (lf 43603) (lf 43603)) (node (lf 33353327) (lf 6274935689863210) (lf 33353327) (lf 33353327))) (node (node (lf 19253271209992) (lf 12801183085584) (lf 19253271209992) (lf 19253271209992)) (node (lf 8809175004832938) (lf 15420031537204) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 104091) (lf 6202226456402956) (lf 104091) (lf 104091)) (lf 198961))) (node (node (node (lf 5509637) (lf 205173) (lf 5509637) (lf 5509637)) (node (lf 43862665) (lf 14183613110296) (lf 43862665) (lf 43862665)) (node (lf 10890807817) (lf 32245342272) (lf 10890807817) (lf 10890807817)) (node (lf 119527) (lf 7331837491841038) (lf 119527) (lf 119527))) (node (node (lf 9434640309031940) (lf 26217610284) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8468585999) (lf 8458289310373918) (lf 8468585999) (lf 8468585999)) (node (lf 107089) (lf 14525081352212) (lf 107089) (lf 107089)) (node (lf 63296177) (lf 16378899782704) (lf 63296177) (lf 63296177))) (node (node (lf 28089589385) (lf 16512031141904) (lf 28089589385) (lf 28089589385)) (node (lf 5514450355327091730) (lf 7895890987624492) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 45591) (lf 5779876012365832) (lf 45591) (lf 45591)) (node (lf 206083) (lf 8388197054193706) (lf 206083) (lf 206083))) (node (node (lf 42284693) (lf 7895337473710096) (lf 42284693) (lf 42284693)) (node (lf 96955) (lf 32245342260) (lf 96955) (lf 96955)) (node (lf 30257295568) (lf 12116139466764) (lf 30257295568) (lf 30257295568)) (lf 215355))) (node (node (node (lf 43330181) (lf 51182627) (lf 43330181) (lf 43330181)) (node (lf 14373640747) (lf 6556134180149278) (lf 14373640747) (lf 14373640747)) (node (lf 8177645701663880) (lf 7895482965728332) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772939) (lf 6203876797598740) (lf 62772939) (lf 62772939))) (node (node (lf 10611335695) (lf 13770116599866) (lf 10611335695) (lf 10611335695)) (node (lf 32124526247) (lf 7471067179277356) (lf 32124526247) (lf 32124526247)) (node (lf 15187876369) (lf 15348377084964) (lf 15187876369) (lf 15187876369)) (node (lf 125683) (lf 7330053738222628) (lf 125683) (lf 125683))) (node (node (lf 7330465535302792) (lf 11839094151184) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 8201194005) (lf 12805193364526) (lf 8201194005) (lf 8201194005)) (node (lf 126663) (lf 12940772145160) (lf 126663) (lf 126663)) (node (lf 199957) (lf 6697973865543730) (lf 199957) (lf 199957))) (node (node (lf 4167839247) (lf 14039999593496) (lf 4167839247) (lf 4167839247)) (node (lf 8471207455) (lf 15421642156086) (lf 8471207455) (lf 8471207455)) (node (lf 117443) (lf 6626088192068620) (lf 117443) (lf 117443)) (lf 214345))) (node (node (node (lf 70153) (lf 14594739316752) (lf 70153) (lf 70153)) (node (lf 88621) (lf 14039999604766) (lf 88621) (lf 88621)) (node (lf 11686719445829644) (lf 14522662278152) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 17075330607) (lf 6697969839011860) (lf 17075330607) (lf 17075330607))) (node (node (lf 27824823947) (lf 14045667956808) (lf 27824823947) (lf 27824823947)) (node (lf 8385998717799566) (lf 13766999698476) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 30253882057) (lf 14525087119402) (lf 30253882057) (lf 30253882057)) (node (lf 125657) (lf 7331290688813092) (lf 125657) (lf 125657))) (node (node (lf 55913107) (lf 14175560034320) (lf 55913107) (lf 55913107)) (node (lf 8471209515) (lf 30089964596) (lf 8471209515) (lf 8471209515)) (node (lf 111305) (lf 7330599735944200) (lf 111305) (lf 111305)) (node (lf 198949) (lf 8388199470112828) (lf 198949) (lf 198949))) (node (node (lf 7824008820894862) (lf 23118501912) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17070641) (lf 7895343110854714) (lf 17070641) (lf 17070641)) (node (lf 61196997) (lf 6909074999375884) (lf 61196997) (lf 61196997)) (lf 218453)))) (node (node (node (node (lf 71301) (lf 207203) (lf 71301) (lf 71301)) (node (lf 30646815364) (lf 16517668303896) (lf 30646815364) (lf 30646815364)) (node (lf 8036632797480068) (lf 15420568410176) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60657319) (lf 6626363338413070) (lf 60657319) (lf 60657319))) (node (node (lf 53287563) (lf 14044987168798) (lf 53287563) (lf 53287563)) (node (lf 46488205) (lf 14589757521950) (lf 46488205) (lf 46488205)) (node (lf 32132931275) (lf 14522663851022) (lf 32132931275) (lf 32132931275)) (node (lf 29679185) (lf 12116950016038) (lf 29679185) (lf 29679185))) (node (node (lf 10884489737) (lf 32263437424) (lf 10884489737) (lf 10884489737)) (node (lf 46489233) (lf 23118512172) (lf 46489233) (lf 46489233)) (node (lf 108179) (lf 14527776202812) (lf 108179) (lf 108179)) (node (lf 33350209) (lf 8174891796815914) (lf 33350209) (lf 33350209))) (node (node (lf 15482395) (lf 14587878473744) (lf 15482395) (lf 15482395)) (node (lf 96829) (lf 15420568410164) (lf 96829) (lf 96829)) (node (lf 25475661) (lf 5780426305054732) (lf 25475661) (lf 25475661)) (lf 199987))) (node (node (node (lf 9705989) (lf 199555) (lf 9705989) (lf 9705989)) (node (lf 119463) (lf 27413485592) (lf 119463) (lf 119463)) (node (lf 5912387943877872648) (lf 8458294947518536) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61197001) (lf 12116141563924) (lf 61197001) (lf 61197001))) (node (node (lf 38083205) (lf 16518892544046) (lf 38083205) (lf 38083205)) (node (lf 6319525391) (lf 8458426749328414) (lf 6319525391) (lf 6319525391)) (node (lf 10892384785) (lf 28364587050) (lf 10892384785) (lf 10892384785)) (node (lf 30729779) (lf 16791485081650) (lf 30729779) (lf 30729779))) (node (node (lf 21647137417) (lf 10877018848272) (lf 21647137417) (lf 21647137417)) (node (lf 32664020627) (lf 15416281317420) (lf 32664020627) (lf 32664020627)) (node (lf 60951) (lf 11014210853896) (lf 60951) (lf 60951)) (node (lf 198921) (lf 6909079831214128) (lf 198921) (lf 198921))) (node (node (lf 49624725) (lf 7895474912664592) (lf 49624725) (lf 49624725)) (node (lf 8740697647) (lf 24997557302) (lf 8740697647) (lf 8740697647)) (node (lf 52837) (lf 14315162738700) (lf 52837) (lf 52837)) (lf 211265))) (node (node (node (lf 3936775) (lf 13423689620496) (lf 3936775) (lf 3936775)) (node (lf 5372024290913567754) (lf 7470927861274654) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 54368971) (lf 14595942557772) (lf 54368971) (lf 54368971)) (node (lf 123627) (lf 6696732888421396) (lf 123627) (lf 123627))) (node (node (lf 10615537167) (lf 15419384053818) (lf 10615537167) (lf 10615537167)) (node (lf 25681548967) (lf 23099631660) (lf 25681548967) (lf 25681548967)) (node (lf 15192072721) (lf 14527769911332) (lf 15192072721) (lf 15192072721)) (node (lf 125653) (lf 6626778608066596) (lf 125653) (lf 125653))) (node (node (lf 39660179) (lf 11839110404112) (lf 39660179) (lf 39660179)) (node (lf 10840916898629652) (lf 14179586572334) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 111193) (lf 7329637663262728) (lf 111193) (lf 111193)) (node (lf 211225) (lf 8597929972496434) (lf 211225) (lf 211225))) (node (node (lf 10069198377856014) (lf 21239446552) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17062194735) (lf 32245342262) (lf 17062194735) (lf 17062194735)) (node (lf 124651) (lf 6626363069977612) (lf 124651) (lf 124651)) (lf 212301))) (node (node (node (lf 9293624183622660) (lf 16518884679696) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 8199099941) (lf 21239457822) (lf 8199099941) (lf 8199099941)) (node (lf 53843653) (lf 14311929716744) (lf 53843653) (lf 53843653)) (node (lf 6597218146260130862) (lf 8597925945964564) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 6132957785691270) (lf 16519569137736) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 90673) (lf 15416273431596) (lf 90673) (lf 90673)) (node (lf 30253882001) (lf 15352405205034) (lf 30253882001) (lf 30253882001)) (node (lf 33355323) (lf 6909215659555876) (lf 33355323) (lf 33355323))) (node (node (lf 8139287) (lf 19360409616) (lf 8139287) (lf 8139287)) (node (lf 5660817894048289818) (lf 15418152481844) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 42523) (lf 6909211901459464) (lf 42523) (lf 42523)) (node (lf 207141) (lf 8176268870715454) (lf 207141) (lf 207141))) (node (node (lf 30241275537) (lf 14179586563096) (lf 30241275537) (lf 30241275537)) (node (lf 101059) (lf 8458430507424826) (lf 101059) (lf 101059)) (node (lf 64342725) (lf 8597924872222732) (lf 64342725) (lf 64342725)) (lf 214359)))) (node (node (node (node (lf 75399) (lf 209257) (lf 75399) (lf 75399)) (node (lf 10351220965000198) (lf 27669331992) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 60658375) (lf 15420836846656) (lf 60658375) (lf 60658375)) (node (lf 12674084653025352) (lf 7330463102296078) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 44906123) (lf 26213940254) (lf 44906123) (lf 44906123)) (node (lf 89647) (lf 7191377027829790) (lf 89647) (lf 89647)) (node (lf 27836386959) (lf 15349981936654) (lf 27836386959) (lf 27836386959)) (node (lf 15194169905) (lf 12942120613930) (lf 15194169905) (lf 15194169905))) (node (node (lf 9575653213215752) (lf 19341520912) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 63267501) (lf 7895066353897516) (lf 63267501) (lf 63267501)) (node (lf 6128138514200037396) (lf 16385215355964) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 197891) (lf 6909079025907754) (lf 197891) (lf 197891))) (node (node (lf 79507) (lf 7191375148781584) (lf 79507) (lf 79507)) (node (lf 8740170285) (lf 15420836846644) (lf 8740170285) (lf 8740170285)) (node (lf 65119) (lf 6273007517968396) (lf 65119) (lf 65119)) (lf 219445))) (node (node (node (lf 18106885) (lf 211867) (lf 18106885) (lf 18106885)) (node (lf 119461) (lf 16521157978136) (lf 119461) (lf 119461)) (node (lf 29180138181) (lf 8458432386473032) (lf 29180138181) (lf 29180138181)) (node (lf 119497) (lf 16789066016788) (lf 119497) (lf 119497))) (node (node (lf 45423237) (lf 51182644) (lf 45423237) (lf 45423237)) (node (lf 14914706983) (lf 14589768542238) (lf 14914706983) (lf 14914706983)) (node (lf 15192072783) (lf 28366684210) (lf 15192072783) (lf 15192072783)) (node (lf 8813030826419378) (lf 15968193531964) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 28093784717) (lf 7188488930737168) (lf 28093784717) (lf 28093784717)) (node (lf 32529540754) (lf 13767268132910) (lf 32529540754) (lf 32529540754)) (node (lf 111303) (lf 5780425768183816) (lf 111303) (lf 111303)) (node (lf 206093) (lf 8597929704060976) (lf 206093) (lf 206093))) (node (node (lf 49627789) (lf 14587889494032) (lf 49627789) (lf 49627789)) (node (lf 8740695583) (lf 30089969718) (lf 8740695583) (lf 8740695583)) (node (lf 54887) (lf 5992632050796556) (lf 54887) (lf 54887)) (lf 219457))) (node (node (node (lf 37556871) (lf 13425300239376) (lf 37556871) (lf 37556871)) (node (lf 25144153739) (lf 11978409008158) (lf 25144153739) (lf 25144153739)) (node (lf 54367883) (lf 8458845508642894) (lf 54367883) (lf 54367883)) (node (lf 123597) (lf 6626776460582932) (lf 123597) (lf 123597))) (node (node (lf 27821153931) (lf 26221280314) (lf 27821153931) (lf 27821153931)) (node (lf 32128196267) (lf 14041878652972) (lf 32128196267) (lf 32128196267)) (node (lf 32401366733) (lf 14522670142502) (lf 32401366733) (lf 32401366733)) (node (lf 31254071) (lf 8174890991509540) (lf 31254071) (lf 31254071))) (node (node (lf 7400970914441363) (lf 7471063421180944) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10915272581735462) (lf 23386947630) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 25473609) (lf 6696731277808648) (lf 25473609) (lf 25473609)) (node (lf 218393) (lf 7331431348993084) (lf 218393) (lf 218393))) (node (node (lf 21650812559) (lf 12804923349016) (lf 21650812559) (lf 21650812559)) (node (lf 25684434078) (lf 14593515618362) (lf 25684434078) (lf 25684434078)) (node (lf 117349) (lf 6274931663331340) (lf 117349) (lf 117349)) (lf 213327))) (node (node (node (lf 38081157) (lf 51145752) (lf 38081157) (lf 38081157)) (node (lf 6588484109) (lf 14589757516830) (lf 6588484109) (lf 6588484109)) (node (lf 54893197) (lf 29972568076) (lf 54893197) (lf 54893197)) (node (lf 32409243311) (lf 8598063384919060) (lf 32409243311) (lf 32409243311))) (node (node (lf 7259959083474566) (lf 15420594372684) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8737021457) (lf 7049679344792620) (lf 8737021457) (lf 8737021457)) (node (lf 32401363601) (lf 14525088692272) (lf 32401363601) (lf 32401363601)) (node (lf 65922747) (lf 6626366559638566) (lf 65922747) (lf 65922747))) (node (node (lf 41758355) (lf 15412515335184) (lf 41758355) (lf 41758355)) (node (lf 25416263323) (lf 27400372276) (lf 25416263323) (lf 25416263323)) (node (lf 6237280849675981850) (lf 8598061774306312) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 202023)) (node (node (lf 20003) (lf 27400366104) (lf 20003) (lf 20003)) (node (lf 11428729413) (lf 14593526638650) (lf 11428729413) (lf 11428729413)) (node (lf 29151847) (lf 8598062311177228) (lf 29151847) (lf 29151847)) (lf 212315))))) (node (node (node (node (node (lf 34309) (lf 215393) (lf 34309) (lf 34309)) (node (lf 13569907237) (lf 16804888) (lf 13569907237) (lf 13569907237)) (node (lf 30789702341) (lf 14183076237376) (lf 30789702341) (lf 30789702341)) (node (lf 64869095) (lf 12940773718030) (lf 64869095) (lf 64869095))) (node (node (lf 71179) (lf 30115938328) (lf 71179) (lf 71179)) (node (lf 25412589221) (lf 7190414955148318) (lf 25412589221) (lf 25412589221)) (node (lf 14918913551) (lf 15348102357004) (lf 14918913551) (lf 14918913551)) (node (lf 8460704723606702) (lf 12254120535076) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 10876100109) (lf 16520374444110) (lf 10876100109) (lf 10876100109)) (node (lf 15179471377) (lf 12804941181996) (lf 15179471377) (lf 15179471377)) (node (lf 8459670569719952) (lf 15352406777904) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 125629) (lf 7331290957248550) (lf 125629) (lf 125629))) (node (node (lf 19253271211028) (lf 7471888054907920) (lf 19253271211028) (lf 19253271211028)) (node (lf 25145726619) (lf 33062964) (lf 25145726619) (lf 25145726619)) (node (lf 128723) (lf 8599298724896776) (lf 128723) (lf 128723)) (lf 199979))) (node (node (node (lf 13351210519684) (lf 218023) (lf 13351210519684) (lf 13351210519684)) (node (lf 31050256007) (lf 14183076237336) (lf 31050256007) (lf 31050256007)) (node (lf 102985) (lf 28487231552) (lf 102985) (lf 102985)) (node (lf 32407670473) (lf 8386818906552334) (lf 32407670473) (lf 32407670473))) (node (node (lf 10346570253) (lf 15416273426467) (lf 10346570253) (lf 10346570253)) (node (lf 8468586023) (lf 13765134815262) (lf 8468586023) (lf 8468586023)) (node (lf 8389164252632206) (lf 15346493835284) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409244369) (lf 12255731147824) (lf 32409244369) (lf 32409244369))) (node (node (lf 28089589389) (lf 14175560019984) (lf 28089589389) (lf 28089589389)) (node (lf 7933291059) (lf 14041891772460) (lf 7933291059) (lf 7933291059)) (node (lf 16796599297172) (lf 5005819820644360) (lf 16796599297172) (lf 16796599297172)) (node (lf 203659) (lf 6909216464862250) (lf 203659) (lf 203659))) (node (node (lf 49102491) (lf 13763255767056) (lf 49102491) (lf 49102491)) (node (lf 21723960600620) (lf 28487231540) (lf 21723960600620) (lf 21723960600620)) (node (lf 115297) (lf 8595176093132812) (lf 115297) (lf 115297)) (lf 220471))) (node (node (node (lf 39131781) (lf 221567) (lf 39131781) (lf 39131781)) (node (lf 15966584522888) (lf 6133921711937566) (lf 15966584522888) (lf 15966584522888)) (node (lf 7614145052117128) (lf 8459669337063496) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 120523) (lf 6696320571557908) (lf 120523) (lf 120523))) (node (node (lf 4165213707) (lf 32263430198) (lf 4165213707) (lf 4165213707)) (node (lf 23802500751) (lf 6556273498151980) (lf 23802500751) (lf 23802500751)) (node (lf 10891858449) (lf 14523474927652) (lf 10891858449) (lf 10891858449)) (node (lf 25579378755636) (lf 6274522567693348) (lf 25579378755636) (lf 25579378755636))) (node (node (lf 6203464102779016) (lf 11839091005456) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 7126927893) (lf 12805191789614) (lf 7126927893) (lf 7126927893)) (node (lf 108183) (lf 11291504691208) (lf 108183) (lf 108183)) (node (lf 216337) (lf 7331842055243824) (lf 216337) (lf 216337))) (node (node (lf 25273378956) (lf 21220047896) (lf 25273378956) (lf 25273378956)) (node (lf 8471211567) (lf 16520084232246) (lf 8471211567) (lf 8471211567)) (node (lf 118501) (lf 7329638200133644) (lf 118501) (lf 118501)) (lf 204101))) (node (node (node (lf 43851399) (lf 14182422453264) (lf 43851399) (lf 43851399)) (node (lf 16103756617354) (lf 21220583454) (lf 16103756617354) (lf 16103756617354)) (node (lf 10891856397) (lf 15421650026580) (lf 10891856397) (lf 10891856397)) (node (lf 16524141238444) (lf 6697282644239380) (lf 16524141238444) (lf 16524141238444))) (node (node (lf 27824824975) (lf 30115938368) (lf 27824824975) (lf 27824824975)) (node (lf 32128196239) (lf 23118506028) (lf 32128196239) (lf 32128196239)) (node (lf 32405562063) (lf 14523476500522) (lf 32405562063) (lf 32405562063)) (node (lf 126697) (lf 8597240898675748) (lf 126697) (lf 126697))) (node (node (lf 11415071237) (lf 19344156688) (lf 11415071237) (lf 11415071237)) (node (lf 8471737899) (lf 15416549752878) (lf 8471737899) (lf 8471737899)) (node (lf 111317) (lf 6908249828777992) (lf 111317) (lf 111317)) (node (lf 217375) (lf 8176268602279996) (lf 217375) (lf 217375))) (node (node (lf 7821947101064334) (lf 14591636559896) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8740698673) (lf 7895068232945722) (lf 8740698673) (lf 8740698673)) (node (lf 30722597) (lf 8597100238495756) (lf 30722597) (lf 30722597)) (lf 211285)))) (node (node (node (node (lf 34315) (lf 221537) (lf 34315) (lf 34315)) (node (lf 10280715586651140) (lf 24981304344) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 7473132551373956) (lf 26876612672) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62770887) (lf 6696319766251534) (lf 62770887) (lf 62770887))) (node (node (lf 37558923) (lf 13425303909406) (lf 37558923) (lf 37558923)) (node (lf 49633963) (lf 13765120655390) (lf 49633963) (lf 49633963)) (node (lf 6020685853485730830) (lf 15349712975884) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 123505) (lf 14315704852516) (lf 123505) (lf 123505))) (node (node (lf 6581131785) (lf 28505341012) (lf 6581131785) (lf 6581131785)) (node (lf 10703752285149200) (lf 14591636570156) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 109267) (lf 15349722937394) (lf 109267) (lf 109267)) (node (lf 33349183) (lf 6626779413372970) (lf 33349183) (lf 33349183))) (node (node (lf 79387) (lf 13763241607184) (lf 79387) (lf 79387)) (node (lf 8809175004832922) (lf 16519547359284) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 128667) (lf 6624438924614668) (lf 128667) (lf 128667)) (lf 201009))) (node (node (node (lf 9703941) (lf 207221) (lf 9703941) (lf 9703941)) (node (lf 90791) (lf 14595931543576) (lf 90791) (lf 90791)) (node (lf 14112033289) (lf 7262026287585352) (lf 14112033289) (lf 14112033289)) (node (lf 61198025) (lf 8389842563551246) (lf 61198025) (lf 61198025))) (node (node (lf 38083211) (lf 26218096686) (lf 38083211) (lf 38083211)) (node (lf 14914708015) (lf 14040012724254) (lf 14914708015) (lf 14914708015)) (node (lf 10892384841) (lf 15349715073044) (lf 10892384841) (lf 10892384841)) (node (lf 63283889) (lf 16791216646192) (lf 63283889) (lf 63283889))) (node (node (lf 23798817423) (lf 19360395280) (lf 23798817423) (lf 23798817423)) (node (lf 5516420955310679586) (lf 8458840945240108) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 42567) (lf 6202088480577544) (lf 42567) (lf 42567)) (node (lf 207763) (lf 6697286402335792) (lf 207763) (lf 207763))) (node (node (lf 42284685) (lf 8458287431325712) (lf 42284685) (lf 42284685)) (node (lf 96941) (lf 24981304374) (lf 96941) (lf 96941)) (node (lf 30257295520) (lf 12253578421260) (lf 30257295520) (lf 30257295520)) (lf 198973))) (node (node (node (lf 51718789) (lf 19344928784) (lf 51718789) (lf 51718789)) (node (lf 5370334616419582986) (lf 11840973199390) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177645701662856) (lf 8458432923343948) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772907) (lf 6696458010512404) (lf 62772907) (lf 62772907))) (node (node (lf 10615529999) (lf 14044994508858) (lf 10615529999) (lf 10615529999)) (node (lf 25682075279) (lf 7893279647489068) (lf 25682075279) (lf 25682075279)) (node (lf 15192072777) (lf 14525085546532) (lf 15192072777) (lf 15192072777)) (node (lf 64349909) (lf 8174478674646052) (lf 64349909) (lf 64349909))) (node (node (lf 7330465535301768) (lf 7189451003418640) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 15719492133) (lf 7894104549651502) (lf 15719492133) (lf 15719492133)) (node (lf 102039) (lf 14315161690120) (lf 102039) (lf 102039)) (node (lf 202005) (lf 6909080099649586) (lf 202005) (lf 202005))) (node (node (lf 10069194215795726) (lf 14589757504536) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17062196783) (lf 16521157978166) (lf 17062196783) (lf 17062196783)) (node (lf 120551) (lf 6696456936770572) (lf 120551) (lf 120551)) (lf 216393))) (node (node (node (lf 9804452359) (lf 15412515325456) (lf 9804452359) (lf 9804452359)) (node (lf 6588487205) (lf 14589757515806) (lf 6588487205) (lf 6588487205)) (node (lf 11687544482993164) (lf 14525078206472) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 15195741743) (lf 6909076073117716) (lf 15195741743) (lf 15195741743))) (node (node (lf 23529856647) (lf 14183106911304) (lf 23529856647) (lf 23529856647)) (node (lf 8386960926004366) (lf 14041878653996) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 32401365705) (lf 15349720840234) (lf 32401365705) (lf 32401365705)) (node (lf 119513) (lf 8175715625236516) (lf 119513) (lf 119513))) (node (node (lf 55913093) (lf 14587878467600) (lf 55913093) (lf 55913093)) (node (lf 5658706694147429402) (lf 32241642548) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 47691) (lf 6697968228399112) (lf 47691) (lf 47691)) (node (lf 199973) (lf 8599305704218684) (lf 199973) (lf 199973))) (node (node (lf 7824008685366414) (lf 23368064024) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 21998972991536) (lf 8458293068470330) (lf 21998972991536) (lf 21998972991536)) (node (lf 125669) (lf 7331287467587596) (lf 125669) (lf 125669)) (lf 221525)))) (node (node (node (node (lf 75397) (lf 199017) (lf 75397) (lf 75397)) (node (lf 85543) (lf 24997557272) (lf 85543) (lf 85543)) (node (lf 101959) (lf 16520084232256) (lf 101959) (lf 101959)) (node (lf 8671741968485542) (lf 8174475721856014) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 40705675) (lf 14594742986782) (lf 40705675) (lf 40705675)) (node (lf 49633957) (lf 15414394388510) (lf 49633957) (lf 49633957)) (node (lf 28105873039) (lf 15348102881294) (lf 28105873039) (lf 28105873039)) (node (lf 29679153) (lf 12941583743014) (lf 29679153) (lf 29679153))) (node (node (lf 9573450028423176) (lf 10877012553744) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 63267503) (lf 7191378906877996) (lf 63267503) (lf 63267503)) (node (lf 109141) (lf 15352409923644) (lf 109141) (lf 109141)) (node (lf 33342017) (lf 8597104265027626) (lf 33342017) (lf 33342017))) (node (node (lf 15480339) (lf 15412515340304) (lf 15480339) (lf 15480339)) (node (lf 8740173365) (lf 16520084232244) (lf 8740173365) (lf 8740173365)) (node (lf 24422989) (lf 5850795049756684) (lf 24422989) (lf 24422989)) (lf 202035))) (node (node (node (lf 18094597) (lf 201607) (lf 18094597) (lf 18094597)) (node (lf 61165193) (lf 14596199980056) (lf 61165193) (lf 61165193)) (node (lf 5912387943877871624) (lf 14045649868872) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 63296201) (lf 12253580518420) (lf 63296201) (lf 63296201))) (node (node (lf 45425293) (lf 26218134574) (lf 45425293) (lf 45425293)) (node (lf 14910510631) (lf 14177451678750) (lf 14910510631) (lf 14910510631)) (node (lf 13040393801) (lf 29975199786) (lf 13040393801) (lf 13040393801)) (node (lf 64349875) (lf 13081975487548) (lf 64349875) (lf 64349875))) (node (node (lf 23794621065) (lf 6555170228419600) (lf 23794621065) (lf 23794621065)) (node (lf 48850578) (lf 16515792953388) (lf 48850578) (lf 48850578)) (node (lf 6165082517612825622) (lf 6202225919532040) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 200969) (lf 7331292299425840) (lf 200969) (lf 200969))) (node (node (lf 49624717) (lf 8458424870280208) (lf 49624717) (lf 49624717)) (node (lf 8740697631) (lf 26862452790) (lf 8740697631) (lf 8740697631)) (node (lf 54885) (lf 15964430192652) (lf 54885) (lf 54885)) (lf 213313))) (node (node (node (lf 10228231) (lf 19344943120) (lf 10228231) (lf 10228231)) (node (lf 5372024291182003210) (lf 7893140329486366) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 61709003) (lf 8459669873934412) (lf 61709003) (lf 61709003)) (node (lf 120525) (lf 6907839122527252) (lf 120525) (lf 120525))) (node (node (lf 4865508142411944966) (lf 16518895689786) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23533014671) (lf 12804923353132) (lf 23533014671) (lf 23533014671)) (node (lf 6056785156821784648) (lf 15352403632164) (lf 6056785156821784648) (lf 6056785156821784648)) (node (lf 64342741) (lf 6697147352768548) (lf 64342741) (lf 64342741))) (node (node (lf 47000211) (lf 11976529959952) (lf 47000211) (lf 47000211)) (node (lf 10844766129644564) (lf 14591905005614) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 25473621) (lf 6626087655197704) (lf 25473621) (lf 25473621)) (node (lf 213273) (lf 7331430006815794) (lf 213273) (lf 213273))) (node (node (lf 5155429569463331854) (lf 11980286482456) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062194719) (lf 13768878751802) (lf 17062194719) (lf 17062194719)) (node (lf 120515) (lf 6696731814679564) (lf 120515) (lf 120515)) (lf 216397))) (node (node (node (lf 38081159) (lf 19360417296) (lf 38081159) (lf 38081159)) (node (lf 6051088909) (lf 12803044305950) (lf 6051088909) (lf 6051088909)) (node (lf 53843597) (lf 15352396292104) (lf 53843597) (lf 53843597)) (node (lf 32409245391) (lf 6909213512072212) (lf 32409245391) (lf 32409245391))) (node (node (lf 7258857692533894) (lf 26894728264) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8737021485) (lf 16515789253676) (lf 8737021485) (lf 8737021485)) (node (lf 32401365649) (lf 15971283161130) (lf 32401365649) (lf 32401365649)) (node (lf 128755) (lf 7331428127767588) (lf 128755) (lf 128755))) (node (node (lf 14430743) (lf 12801165257744) (lf 14430743) (lf 14430743)) (node (lf 25685227187) (lf 16517668303924) (lf 25685227187) (lf 25685227187)) (node (lf 63051) (lf 7331424369671176) (lf 63051) (lf 63051)) (node (lf 208165) (lf 8598481338927166) (lf 208165) (lf 208165))) (node (node (lf 59064977) (lf 16516057685016) (lf 59064977) (lf 59064977)) (node (lf 102083) (lf 14181209775162) (lf 102083) (lf 102083)) (node (lf 64342693) (lf 6909212438330380) (lf 64342693) (lf 64342693)) (lf 218455)))) (node (node (node (node (lf 99975) (lf 197999) (lf 99975) (lf 99975)) (node (lf 5299825684776764422) (lf 28476211224) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 52792967) (lf 16520352668736) (lf 52792967) (lf 52792967)) (node (lf 24753131276360) (lf 8385994272825358) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 53302923) (lf 13425307579436) (lf 53302923) (lf 53302923)) (node (lf 6589011495) (lf 7261745772531742) (lf 6589011495) (lf 6589011495)) (node (lf 32132404879) (lf 15352397864974) (lf 32132404879) (lf 32132404879)) (node (lf 29663793) (lf 13491876431914) (lf 29663793) (lf 29663793))) (node (node (lf 9575653213214728) (lf 12801165242384) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 32392960657) (lf 13767013863468) (lf 32392960657) (lf 32392960657)) (node (lf 6128983214411523092) (lf 16385215880254) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 199555) (lf 7331291494119466) (lf 199555) (lf 199555))) (node (node (lf 79499) (lf 7261743893483536) (lf 79499) (lf 79499)) (node (lf 11122667829094444) (lf 16520352668724) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 48671) (lf 6695219986180108) (lf 48671) (lf 48671)) (lf 210231))) (node (node (node (lf 37032581) (lf 213375) (lf 37032581) (lf 37032581)) (node (lf 90761) (lf 28487231512) (lf 90761) (lf 90761)) (node (lf 31327621829) (lf 14183088823368) (lf 31327621829) (lf 31327621829)) (node (lf 120427) (lf 5992633124538388) (lf 120427) (lf 120427))) (node (node (lf 53811845) (lf 51150902) (lf 53811845) (lf 53811845)) (node (lf 14910508559) (lf 8459663699918878) (lf 14910508559) (lf 14910508559)) (node (lf 13040393745) (lf 28369305660) (lf 13040393745) (lf 13040393745)) (node (lf 125557) (lf 16380510395452) (lf 125557) (lf 125557))) (node (node (lf 28097979021) (lf 7469963909544976) (lf 28097979021) (lf 28097979021)) (node (lf 32529540754) (lf 14179586566190) (lf 32529540754) (lf 32529540754)) (node (lf 126681) (lf 5991532002289672) (lf 126681) (lf 126681)) (node (lf 197903) (lf 6909217270168624) (lf 197903) (lf 197903))) (node (node (lf 49621645) (lf 8459661820870672) (lf 49621645) (lf 49621645)) (node (lf 17062723127) (lf 32241647670) (lf 17062723127) (lf 17062723127)) (node (lf 58983) (lf 6203738284902412) (lf 58983) (lf 58983)) (lf 222127))) (node (node (node (lf 39654023) (lf 19344147984) (lf 39654023) (lf 39654023)) (node (lf 25144678027) (lf 11978409532446) (lf 25144678027) (lf 25144678027)) (node (lf 61707915) (lf 14596210993230) (lf 61707915) (lf 61707915)) (node (lf 123565) (lf 6908251439390740) (lf 123565) (lf 123565))) (node (node (lf 21378702983) (lf 26894700608) (lf 21378702983) (lf 21378702983)) (node (lf 32123999887) (lf 14179318130732) (lf 32123999887) (lf 32123999887)) (node (lf 28105874065) (lf 15348109172774) (lf 28105874065) (lf 28105874065)) (node (lf 33353271) (lf 8597103459721252) (lf 33353271) (lf 33353271))) (node (node (lf 76309) (lf 7893275889392656) (lf 76309) (lf 76309)) (node (lf 10915272581735446) (lf 8458291457857582) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 25473561) (lf 6907837511914504) (lf 25473561) (lf 25473561)) (node (lf 220441) (lf 8175856285416508) (lf 220441) (lf 220441))) (node (node (lf 25677872791) (lf 23102248984) (lf 25677872791) (lf 25677872791)) (node (lf 50164910) (lf 15418152484922) (lf 50164910) (lf 50164910)) (node (lf 30724709) (lf 6626775386841100) (lf 30724709) (lf 30724709)) (lf 215375))) (node (node (node (lf 27015844485) (lf 51150872) (lf 27015844485) (lf 27015844485)) (node (lf 8200149517) (lf 16513910205470) (lf 8200149517) (lf 8200149517)) (node (lf 53840525) (lf 14521858017292) (lf 53840525) (lf 53840525)) (node (lf 32409231023) (lf 7331838297147412) (lf 32409231023) (lf 32409231023))) (node (node (lf 7259959083209862) (lf 16520106008652) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 15183667759) (lf 7190416834196524) (lf 15183667759) (lf 15183667759)) (node (lf 32405562001) (lf 15349722413104) (lf 32405562001) (lf 32405562001)) (node (lf 65918651) (lf 6626778876502054) (lf 65918651) (lf 65918651))) (node (node (lf 41758343) (lf 16512031157264) (lf 41758343) (lf 41758343)) (node (lf 25416259227) (lf 27669332020) (lf 25416259227) (lf 25416259227)) (node (lf 114387) (lf 7331836686534664) (lf 114387) (lf 114387)) (lf 204071)) (node (node (lf 22051) (lf 27669325848) (lf 22051) (lf 22051)) (node (lf 13576213061) (lf 8459667458015290) (lf 13576213061) (lf 13576213061)) (node (lf 27577895) (lf 8599299261767692) (lf 27577895) (lf 27577895)) (lf 215387))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6998ebe1c384726b49a760a4820a4a3607b145a0897f6ce42008450f14386c61458be682552af35b9b0d143c51611e9b0611c9ad21439b0a3498ebe1c38d62572450f1439ada11e9b061159ab22ff83fa3af870e11c9ad281e9a7602d855210e8ef238f8f5e4ab85ba6bb9fda56b86f66b987ce1d05fdb69d870e11c9ad214484b2699829208292c94abdfda14492ad81ecc9e04c85be81e450f1159ab211e9b062ff850e38f8ef280785167f652af699870e11c9ad269d829208285524ab607f0f09a9d7f6cebe1c384726b49fda562450f1159ab281f86b26bb850e8138ebe1c3a00256b809a1bc87060e3450f3d78ebe1c3850e1d29ae581fe07e1159ab20fe870e197a03235a9a8a6c3809a2fb851610a607f1159ab211e9b062ff8f2a3918ef680784726b4a07e1159ab211e9b062ff8f2a3918ef68078ebe1c38516562601f0fe853a10d843a1ac80b66bb85b669d4ebf2f984da11c9ad23af9ae613fa01d3afc4da3af805210a60933829f093afcebe823da660de9a9d812c7ea80dc8fe20a4ebf1369f066a2a04213684726b484e66b08c923af8429417c8ea2c84ebf11c9ad21399ac2136870e00a80a281284d26bf9ada1b18a321008d6a0a9a0361994e670c58e5f3998ebd364cd920b58e5e4175feb1719aed416c7ea20a4f8f3e39046416474741b8f1d1c3e08e1d1870e1b1a0922fb842a00b809a7fa9a8a6b68686808609710a802a80360936c3a0968249ad9825e08e1a5a0066a2609382387461c386c67f4608f1d1870e8239ada81486c619c866e35b82ae6c386a26a2608f1d185161c39ac21b4875e6b9603f6b08472115847a6ac9f966c18bfe10da03e129608341a8ef11d1c3fa1159ab11c3c70e145a0821c39ac28158f0a38fa0921d1605b347a0591c3c70e6b6a0020269a8a1a1a08d824c4da800870e6b684726b480920269a666a284fe823c696811608b00aa001820c47282084567e5608714b8429820c53a11c9ad21159ab281fc5561549b0a69d8c9e04ca07b14584cd81dc09a81ccbee10a470f1c39a8a026a0728005f3b7ce9ac181cc70e6a284726b485166b0845611e9ab27e59b068158bfe7bf8f0a35b8e3e6c3902e2ef8d3630d47473d7852e1d19ae581bcc8a81acc8e2c8474711c87466b4605711ca0566b460673bc906a3c64d8b1fc8b211c3cd8a6b085161c38b922e58bee6c386a26b986f619ea05f01084d11c3c42a00a802e1c3867a2ea84d11c3c42a02482be1bd870e0e3604b0249a6600a84726b484fe6b990531bda00d362e05e11e9b0612484721159f962f9a0626c38bbe11c9ad210a802e02480a219d9a666bf8d668128a323c28e3e4148d89818cbee35b842a00b8675817c49211c845611e9f966c184da11c9ad214b85326b99a668128f0a38f8f1a34da05b1f686191d1c7da1d160578128532699605314b9ae5813c092800604b04584e612760476b9a0433839b0d80fcef680ed06e3c360373c98e3e3a582d580cc2a61964e573958f3180bcc92133602b0d0871d809c11613c873e127a00a3d760233839ae5807da66806c09210a60171fa80a22fc8821804c7ea0288bf2209600f32484d13a9c0a22fc8429397ce5e3a9600b41a8f09801c09a800cbe610a5fff3bd906e3ca5ffb09d9a9d7fdda660dc9a9d7fcdf720e34e7b4008e797fbcaca2934f8b39d90623e25feb35b86797f9d0623b85fe30979a9d7f7cca604f84d17cec6f66b94e076a298e663b9aaa7ee86a61a39b0e6b68d6e1bd867a01082b63819f3a1345fdb154855669d9b0a04c8c9e1335fd71bb9fd319b867200b8b9610a5fcf0ff80b615a84397f2ce867f1d07a3b05fc31d6980507ec34237d875a1c841f707d803607e5fbb6aa9ae61a69a897eddfc27ee9fb6262895e4db5fc37f09fb64d289664cf5fc37f0986a25a98797f0c99a260985d7efc33a0d086797eec9a626389766275fb74d4935e25c93397ecc0ae2ff84397ebdf7201382ae0e05fab29d8a720cf9fa704f8b217e8cbb633d8ccd7e7c13232484d57e6ca660c44f9f4138f9d7e5dab26b4853e6b05f9306f9f854fbc61217e93ed7e3cb422b58b5d7e2cb4226d88aa2525f870cd83cd7e0cb467d45f7f3258d057dedf360f7889f0d2804d224c89e29e8891326c7ea2908bea20a4c973268c962c85f7722d8b2232589557dcc33a0cf804d7dbd00a311d0723f44c433118b6a3105f6b22988d57d9c8ba2555f632b48b422708b597d7cb4620d88aa26c89497d6cdf67d5c4b21d587217d4c8362545f4f2d089da2d64d1732784d5344cd162e78d117d2c75e0e45f470c59f433b0907a3aa5f3f13184ce0d08ca27cecca62c846ff1bf871b04e84d11c5c71a2c787157cdc2fa0d183dd7ccc5ca1145f2f2e78b8e05c816e3335f2b32b8cc22ed5f2732c8cc62ed5f231d99f1f19386bd7c6c2d20c45f17193872e1ab5f131de9f0d0f4c3360f45f0f0bd83a17c2c12204a8b217c1c09a10a5f030ff85721b384a17bfc2ae19d5efb0fd8419) (ReplayFast.packedGroup 6 0xfd84a635c8c821b39fea6c2467f14e874e00d80421148ba219f474f14e874e114803a033867e69d8baa1518c7d1d3c53a2e78c221359b0a1529ac1153dad26ac874e14e85527e585561539a766c29aee04c8c9e1c084d51d3dad20019aaa0fd874e41a8eda63a9ae6414a0468098419811c0066aaa03f2f3a041414c0066aa84da13e84de6999ac2049905180dc0066aaa02701c9fd701a9a8a0df9a6563ac0066aa872a13d90426c38d6e0019aaa0fd8a421049efe7ee4a432f780066aa805201e807201a9afe6a29a661fa8a4280d50430fd8bce1a784151d3dab26b480066aa874e19b867635b9b0e41080066aa8bce1b183f63af9ac21c086f66bb9ae61f3869e38f84153afcf0a3bc84a21278b7a00484391d3cf0a6b480066aa83f600b804a0a882b60ab9a8a01c874e3af86722e58d7635b9b0e2f386a61078ee64118ea20019aaa1a9807263998ee0b58a2e28c96736bf882b4178829457c0066aa84da13784d26b04ebf0019aaa3af904313d84de7ce4ebf1b180066aa9a8a01c83f61289ac21c086f66bb9ae67ee87ce38f84111d3c0066aa82ae6a280723c28ef26ac9ad20fd8b6e2de843610e801202d9a761d386c635c9ac21c086f66bb9ae67ee84f61f3841e38fcee21cfd0623d8873d35cc3f6137849d1d3c0060ab9a8a0ac80426b486722e88d7235b9b0e1d3848d31fc4d66b0474f0019aaa1a98c7e63998ee1d384d66b08c826c28d42343894238f474f0019aaa01c83f62db841e3b890623d88c7e1d39ac232084de6c2849e1739aee1d987965c3474f16d84d26bb84da1479ae61f3874d3a5c03a19b4e630ac8675391cdd66c14e3f3778aa537ec4222f38dd66c34c9b0019aaa2e1c6821a4a0452dccc2a2a9470f0278c991b4cd6e7bf40071158005007c4a60078b89143c3560d4804d04bcc220339f31001c50e6b083fe3af870e11c9ad263a9ab27e5847a6c18bfe001864a2dc8b866b98dfa1f39aee04b958a56a9fd21b187b612894925738f0e0bd8dbe39186be3bd8f467f38e623b283a904bc5322e19ae611c9ad237e9a9e1f39aee3af850e6b09ab27e5847a6c18bfe2dca05238f8f1a04b83fe69981161298f0e3918ef6410843a7f380a669d83c21b49b0a349861e33a820224181ed1b4dab211e9b062ff850e6b084727e583fe3af8b7269981161298f0e3918ef67f39a766b48b866b98dfa1f39aee17386d137ecb866b98ebe1439ac26ac84727e5847a6c18bfe2dca05238f8f1a6b486161868d266c28e9614c9a661b4820a37e9a761739aed3a5cebe1c395b12e1cebe1439ac26ac84727e5847a6c18bfe2dca05238f8f1a6b4852e2e18e4f34d86192e1c0067f5850e3af870e2dc9ac20ff9aee6a78b8680f81160de9a652e1c77e5734b7314384727e58ebe1c39ad22dc958a8159aee1f595b12dcc50e6b08c826c28b860019ab211e9b062ff84727e583fe14b85326b99a6604586d237e9aee1739a7602d9fce3bda0b639182a20ab8e422dc4dfb14384727e59ac20ff870e37e9ad11b4c6d26b94dfb1b387ce80946d314384727e5870e6b487da59d40076ac847a6c18bfe14384727e59ac20ff870e6b680063c38f123918e4e3bd8f2e10d843a7f386b20059a766bb8dfa2e08c821999b0a1b485ce6b9852e8274dfb6ac9ada1439ac20ff84727e5847a6c18bfe0018f0e3918ef610d86b26bb9fce69d843a02990423c28e3e3c6812e3af9ad23a58dfa109850e11c9f966b083fe6ac847a6c18bfe6b680063c38e463bd843a029812e1c3852e4579ae601386d259c835282b4e9714384727e58ebe1c3958a6ac850e6b083fe11c9f9611e9b062ff80063c38e463bd84361ac9aee7f39a7610e80a64108f0a38f8f1a04b8ebe6b48dfb1739b0a349861e33a8202241a07e07b40076ac847a6c18bfe14384727e59ac20ff8ebe1c38dfa82286d21b6a09e6b99aee8258ef238f8e9681584a6001801a0459a66024837e10a9a8a2fc8bee0b5a05a6bf60571439ac23209b0a2f9a055825dab211e9b062ff850e11c9f966b083fe3af843a7f3801269d84a6173a0a9822c3fe128849e2e08012006843a7ff8665816ca326c3605710a85ce024a095814c3fe3bc8f0a10e80121294b7300880666a2412f8229ab2828850e11c9f9604b9ada37e8f123938f2e3c38e463bd8f0a38f902e8169ab26b083fe1c39ad210d843a7f386b20059a766bb81d611e85ce6c19b0a34987c21b186662dc8c3537ec50e6b083fe81586d2814412f82c804214384727e59ab26b098e663ba0b67f39a7619b867604d812e37e8b2182dc50e6b083fe3bd8e463c3a0b582cdab2828cbfe11e9b05816e0a2814a0b2828804214384727e59ac20ffa05a82de0561b1866d816c47a6c1850e11c9f961c38ebe6b48f0a38f8f1a8168d365a160b3828850e11c9f966b0870e6b6852e6b986d259c835682bcdf61c960ab3209b09829cbaa34260a314384727e5a09d38ece3a008609f3af870e562609b16b80ce1338b9e1146097)) (q (ReplayFast.packedGroup 6 0x3b69a7641a85ce31f9b09003df026b0801e6b680066aa83f61379ad216785a269d9b0a3208c067f38ef23bd906a41b8eda4099f963839b0e2f38d6a107800e2e25f970079ada0019aaa7cec6928105f030079ada0019aaa16285ba6b49b0a301a01e3bc906a3b69f0213e84f66999ae61bc98ed7c0c01e6b680066aa9aff2e184116a7da6663bcc92049852213458eb04e8b2159cc58a4abcc92132504304984cd105c53a161849e6b044130019aaa0fd8416104a0366b94c7f3208c7d3afcc8215d811a12944170019aaa0fd8ebd050c0b615a83f6410843a2da8b7a105814239350430fd8ef23bd906a41b8eda3c384162db8e4d3afd0421048a426c340cb07a80ca2a94e973028d09393c11a15a84a531fc56e301a05112ac13212a48bf2f78e11127c0066aa84ea0fd8c7e1279b0a04685a669d482b2de843d0addae60df9a89050e00a3b6401f3a581420d0801d056cd6e19d41430ad810f35d8675007ce9600780066aa98e663b8142231905e3a79afe6998bd201e810e05680066aa84ee1409f39056c0066aa83f60568e4e39d410f04381160449ac269d850a32484ab16384cd050c2b63a586c600780066aa8142136852614a9ae6699806a20a9b0612a8ee24188f621d280066aa869e4ab867520ac482007414363998ee0508c9220a9fa6133482b32482b6007862e20a466b8208ed9050ce960019aaa6b0814213a875a6b9414305080526b08e961b1801e0019aaa0fd866a1c888be1179ab259c8eda41a8f0a63a86463af856a7f89a7563ac0066aa83f614e85a282a84a159cc2b612a9b062f58cce2ea867522fc0066aa83f63568d4a6c19b0a12a8c823b6906a3c284a215b905119ac2b63a5801e1bb86766bb8b962ea98ea3338d4a6c28e1e18b95a5050dac20ad8e9600780066aa98e663b866a05086ee19d9aee2e58baa63a845e333a0923528b226999b0a04d8e1e13b85e656944ab0019aaa2f19ef9050c01e3a59ac219a86c67c09a6612a80066aa866a6b99ac213a801e3a59f02699806a04382b61b19a9e59c825e05088be20ac82a33356730019aaa0fd8646120853a6c1849e2f196717c0d8e663b9f0919adac2007866a6999ffa061466b19a8e961b1801e63998ee12a9f0281a8ccd7c0c2b620acb9619d44ab04580066aa806a6b984ea0fd8d4a32d8caa6c2882a32084aa59ccf12393d0623b8841919ac75a3a542b73a580066aa804200b82b60ab866a59c9ae61bd8e4e6b056731368e9600780066aa98e663b872a14084ea6999ac21c48e9e06182760e14e9f23b8b2120ac0066aa98e663b8bd22f19afe6c1905e3568ccd19ac0066aa82ae6a280723a5866a0ad82a2012802e1b1801e0fd98e663b9f026b99fba20a9b0e2f78df61d28f624188ee23a784220b58bd228b967120ac0066aa80720fd8bce1088ee64118ea20b58a2e28c882a6bf8c8a2f888262ed8ada1209f3320e88997c0c0066aa82ae6a280723a586c6007a0461bd86ee6b09aee63a9f021a9a0417c0c0066aa83f61088eda41a8f0a128849e320811a1499b0a69d85a6562482b63998ee28b8a326bf8be220a58eb15990531179ab1408c3766a74e973a5801e0019aaa0fd867219b8b962ec8d6e00b82a20ab9b0e6a28bce01c86a61088ede3b9906e41190323a882d628b8a326bf8826120845e2139b066ac8bfe30f4e970019aaa00787466b084ea6b98e4f13ba08d1d1c4da63998ee7f787466b98c9238286fe2c847470019aaa1409a660498c921d1474f02d843d1d1c50613446cf20f804d153c11605642b31f98a32201401f6b480066aa83f615382b21b18e9614e87466b084de39390521b39ae611aa0466c198ea3598d6e6c3874e3b6906a3c2902235c801e0469b0a1729a751d3c0066aa83f6105874e10658eb0019aaa137853a0fd9efe63a9a8a6c28072172841a69d8eda046906a3c2849d414c0066aa8ba23088c166c29b062f198e9393c6c6033905269d8d6e3939b0d1d1dad215382b23a5853a0019aaa16c85aa1bd9b0a6bb9ae613d8d2e1d14e971b180066aa8e96414845211a8c226c19b0a2f18d2663a9ac21bd87026b99aee13d855e1d158eb0019aaa0fd84de1528c821288f124188ee210680727bf9a89414c03a19d4e971b18ba22ea8d6e1149b0e00d80ce11a9a766c18e4e6b084ce1bd87021369ae66bb855a34d8745393c0066aa8bce0fd8546137811a1278f124188ee263a84161069ae61d3c6a67f542b315382b219fc6722e88e9611442b36b4854e19f80066aa83f663b846a6c18bc61d39ac2137867219b8d6635b82b60ac82ae6c39a8a01c86a61048eda3b7906a41b8f0a4088f1e0079b0a17185ca6bb83de69d811a35c8e4e1db8766533401f3208bfa00746cf0019aaa13798ea3b6906a3c286ce0469a767cc85c26c29aee31fcc827c0474f6c19ad2153874e19f80066aa85b216a9b0a6bb8d2631f9ae613d874531fc6722ea851e134474763a87ce3b78746186474f010866d1b3c0066aa84f6) (ReplayFast.packedGroup 6 0x3c6c07e0614f1741e8f3d3c4c8323c3d07a3f88a6d3c2c64a1af4eff1d6871d3becb4227c8ad22d64ef34218ee34138fc13b5c0e60c54ec327f8b613afcdee3844ebb27589513acc9e62d64e6b32a8bb5391c0e60c24e432ae89a22d44e3f3df8ed5381cb1e3844dfb3b286be35cd0663d14ce74038c9b4198eb131fcdc62e1cdc22ed4b8337d875a3844b7f29b8eaa41e8fe12ddc64a1c74b7341e8f3e1af46571958ec12dbcabe2cc832a1cf83a12dac57679d4b5f2878a4d290c80a291482b05c89be22a89011f3ca1e291474f40690151d1c3ee2d747430ab866d1cfdf420c346cb0ba84ad1abc3e20f446631939e99197c2ea196c2d2127465741e9005188c2fe7e4434b0d281b20f3449f2ad8a1a127461b3df8f4d185d016171d01a3de459b2868ab60ba82d20c38eaa3ab907a41c8ec23f483a22b88a3d165d07a41d458f2d08b5d146c83622644af2cf876e0ca83a1128c64e1ab449f28f830e10dcfd241c8ead10cc19a08e441b3668da62ed44174068ed1104cec241e8f690adcabe2d4414301e8419007caca292401b2028a49005c0ea3bc906a39a40133278d09003cdc62dc400b0079ada0019aaa0fd80126b4841600284fa13d9a666b9837e6a280721a382a6003841e3b6906a3c9866635aa041003c0126b480066aa800a13da03e6b9400b10580126b4853a0079ada0019aaa0fd814210c80166ac84123b6906a3c28f26002866600682a635c858e6a2400b10c80126b480066aa800a6c184123b7906e3c78eda41a903e3c98f0a0059ab205084160039aee14e801e6b683f62e08b7e1289ac216c85ae6c29a763498ce6082861a1df9a661f3a0320ad400b0049ad20508432127800e6bb84366b987ce0059ab2105853a0079ada0019aaa0fd84ae6a2851a00287423d7906a3c284a2163dac216b9a760829ff5002c3f62db8b82002451b0049ad210c800e6bb84366b987ce105873e3cb44af10c849e0019aaa0fd807237e449f10c800e6bb80126b484366b987ce1058e3d10fd01a3ae443710c84160049ad20039aee1f596e61d595b110cc01e3269ad9050c0126b4800e6bb87d605040170019aaa0079ada0039aee1ac841614e83f61048eda41a8ef23c984320058659050c4160049ad20039aee14e801e6b680066aa83f610d9a760509ab217285ae6c29ac232084a23c3906e3c78d2e18841431ac86163c89062127814110dc0126b4800e6bb853a0079ada0019aaa0fd84366ac86b202d8616819843110dc01e6b680066aa8b8610580126b4800e6bb853a0079ada0019aaa10f9b0a16c9ac20468d723c3906e3c78435002c422002866510fc3f634b8e1e1888f223c6906241a8ee23cb903e10f842200286662e08b7e339443f2da8b6e33944370049ad214e8615105c0126b4841610d9a660019aaa01a84fa0fd843e1068bc611a9b0510fc0126b4800e6bb801e6b686da6b0841616b9a7610d9a6608281120019aaa01a84fa16c9b0a1b29ae614e8ede3b8906e4188f1e39d861e0558d1e34988c6324851e6c18bd633344370039aee0079ada1b69ac21b198ed105c00e6bb801e6b686da6b086ca6b986c60049ad214e80066aa83f66ac86b21059a7616f9b0a30184363bc906a3b69a9e0019aaa0079ada13e9f3a10444170049ad20019aaa6ac801e6b6800e6bb86b21b29ae61b69ac21b1853a0fd818a02d85e210c8c9e3bc8ef641a906e3b68e421058412195843e699806a044841a2dd802110fc12614684d1105c0066aa84fa457812669940130039aee14e801e6b680066aa83f61059b0e1a48bce35a80121b186da6b0858e161859269d9ab26c280b61ac8c0610f8ef23bd906a41b8eda3ca86620028746108401341485966b0801e6b684166c38d6a0019aaa1a4800e6bb853a0fd86b21978f324118efe3c584ae69d85a66c28c82301801112bc11a02d882a12b45970079ada1059b0e35a80066aa86920039aee14e83f616385861649a766ac9b0a1ac80b6301865e7ff843d127cb6a0fd8efa10d44170019aaa12784162f18e45127c00e6bb853a0079ada0019aaa0fd8b7a1659ab21ac859a6c285921699ac269d86da02d843e3bd906e3c3849e808459b0079ada0039aee16686ca808459b14e80066aa83f61659ab22de801e6b6800e6bb86b23209ac21639a7602d843e3bd906e3ca850a2e0865e1a08e064089ae5165c586166a0aa6b0441710585966c2859a6ac8bfe39145972fe8e45105ca420039aee14e801e6b680066aa83f63839ae61a0841613a9ac2163858669d9ab202d86b210f8ef241a8eda10744170079ada0019aaa1a0800e6bb86ca14e83f61088eda41a8ef23c284a21059ac26ac858e1ac874e69d401310f801212b400f0079ada0019aaa0fd800e6ac859616a85c61709ad26b09b0a69d84de3af8f124188ee26bf41430fd8ee23be841a0008431003c1420039ae5050df026b0801e6b680066aa868213a8141003c01e6b680066aa800e7ce81437c09ac20019aaa1048142))) (q (q (ReplayFast.packedGroup 6 0x450cce639b4b8b3968b89421cad22d6507310d830941bcac62d65063381838d3bfcdf63bf49132298911413c2522524e6f7f593bd36bc09e2084d9f22a894921cc43628e48532398b21202cc7a224401b4ef83e20fb949e58882ea2af801a0a1880a587887221448af40b8c3d202d3be0fb96220f8949e0ba880a22b48b336a87cd22bd3be5858b2a7fe900e3268abe7e5480b00683ee202962121cd3be2af961e2c99ffa401900a4038c46326880a585887222b907258448af0c69fc64ef82ea0809146450884e2728ada31e8896586882e40a80aa0688e6e0c3487358793be1fd906d202c9ee7ce401b4ef83ee58883e252782ea006887220296162ca82b5202d3be0fb96220f8949e0ba8ace56c88ae2af914a05c880a09480ee03e81064138a4a24082da22c804d22bcabe3e88e5e6998309202c3ee58883e2527908631c864220248734ef83ee5888abe0f8949e0ba961e214cb267fe900e32688720c2401b4ef83ee5888abe0f8949e036908631c8642214961e2b3880a5858b2a7fe9006402900e3ea8c9a00688ae7c08a4922bd6125858ace1908c724ef82ea45287f67dd961a7c08b5e2fa8d9e4068d61006cace2268a9a006480b2b3914a05c880a1f38a4a2408d9e36b82de0b688ae22c842a2ed804e112848d202c29256c8ace4ef8abe0ba880a58495d64188eaa7de50630629fc641883aa58687a60749591214d3be2af88517e5d5b22b393be7deda660c35f7741881467da50870fb907b7ce962141ac37638450630c69fc620c9069214cb267fe90064029fc60c68c464189612214961641cc7fa41bc87228e48534ef906258480da0ba81724198a3a1fd885220a961a41ad02a06281aa0a4862a564506721c93bd418c0da4ef82ea0809146450884e2b68c7a7e4889a224961a20b87f640a8a3a06881a639bc05a0b180ea4008e6d415c836222504f58487f60228be2219882220b883223a894a586504b2f78be23788a9a2225047234891240ec31a3e9502b2cd9f95409ca1e421501b3219fa1007c3e20074ebb2d29f79166cb3e1664e4f2d19f75390cb463ae47472cc8e41050cbd205046672d08745129c3fa39343a72cf83a5100c402199443b0fe84390ffc3fe12948031f98801201c7e620144230fd8421245cb362454a3f2868a3d28dca1a28d43af2cf83ad0e7cb3e0e743ab2cf83a9388cb3a38849232cd8921247cb3624749132cd8911246cb36246441f0fd841d3f9d01a3f94e4b4188e493fdd06e3fd500341b9fd93ffd06e4154f8741b8f853a6d06e3a64edf41b8edd3ebd04e3eb4e8f4138e8d3fad0663fa4fef41c8fed3ead0723ea4f3741c8f353fcd07a3fc4f5341e8f513d9cf664124ffb3d990393e4cf663e44e834008e8139cd00239c4ea34118ea138ed06a38e4e7f41a8e7d2e2d02a2e24ff74098b892becffe2be4ff33fd8af93fbcffa2be4a6f3fc8a6d3facfea29b4fe73fb8a6d394cfe629b40233948021392ce4a0085fff0bd83a32cf83a17fecabe2d4cb322d45ff735b8e61290caca2905f132cf9f11457c9c645746232d286217e1cb4a7e15f672d19f65206c7ea20648271fa882535eca2635e42bb28a82b92d8cb422d84b5b2d08b59294ca1e2944a4b2878a49230c7f2230481f1fa881d208c7ea208494b2d189492d9cb422d9494f2d1894d251cb4625149532d18951255cb4625543db2d283d90f4cb4a0f443cf2d283cd0f5cb4a0f55f4f2b49f4d7cdcb4a7cd4ec32d083ee3b05fe30f99fe20c55fef0af83817fac1720e24a472b38a457cedf3a58943df2d283dd7f8c2ea52746af2d286ad7f5ceb20c35fbb20e8aa56bfcde235f849e21cc2d256c401f2d28622057824201382fa7e1401b2878abe7c0801a00796161fd9fba03688720c582e60ba9afe2a95fbb31b9f9258688a625888d17c0d14a0af82de0b6830e0b982ea5278b4a0f886227c05f970e78af22455f9320d89ca2264a4f00e82e10adcabe2cc831633982b5291ca1e36a8a4e2918de20b78bda7d4ccba2084b6f0ba8b6d699c2be0b49a657cece2658a5f0f2b68c6e3785f030d2804d3f0ca1e36c8fc16c2c16a0b783816c1c3860e282de0b69ad96bfcb4a5275adb057804d6b0cf263b1434b2d283493acc2ee57541bf2d08eb106cc1b206f804d6accb3e0ba83a16aacdf237b8bb53e6d0663e65a9f2ed841a69dcdc23784ed31f790160c54e6b32d8e69171ced217187dd457ccfe4575a67293961d0facb420fa8ec13e5c31a3e5515f2d281e67d44a3b2868a39421ca46290881233350772b38a4d414d02258a4e5b0089002396503f0ba830d408cb3e1eb9f0d3f6ccba5854f7f4068fd93a4cf7e3a44fb73268e890c6d07a3ed43070c68a5a0c150173268f71293ca1e2934a432878a413f8cb2232a8cba2304fd33718c4a3784fc32048a45293cdaa2934f5f32d8caa31f4f572719f813d3c8aa2c84f4705f838d3cfc2ea1274f330ca8f293cbca1e7fb4f2b1af86e63d08f2741c8f553c8ca1a1fe8a35) (ReplayFast.packedGroup 6 0xbf889d857c1b6070804d856c33e0cea15703e80ee013615304781f10adc9a20ad401f0a5829a05a801d853cc3a852cffa3bb61470d383d5850c846071894983ac16e7d24093024a0e9195c6567fe5ac36b086e56b6c16a6b6613f36f86bd3e4cf922005d670d19d6584ec67235d8d6e38461370be83d13cec3360e144a328f8f3a128613339c903584bc936283612b2298919849cdf61c743530d48675848c2ee0ba94cd419c2fe419611f07283d5846c6827334f132cd8f11845c9ea2d85fe72ea8ccd78cc33a2308b2178bc33a19b5a672cb87fa6994e3b02c8e391cfc2f61cf9ffd762dbce13b9e2d39ddfe639d5ba31e3849678c5b7b6dea1167629e1e1409ba1845c4de13e84f66ea5d9332f8cb610a5d8b13a84ee6ef5b7b6de9daa6df84f27625b7b8459b7a13f9d91845c4e61389b856edc4de13e9bb5844c2aa0c04a4f0098a4d843c02a01082e13cfcb263cf610b1e88b6d841c2ea1cf9ab1840c09e41642b703982b5304cb2e28f4c0f3048c0e2a960ff2c98a3d128c73612860fb3ea88dd7f5cb2e2379fd628f60f719392f983cccba32f818583acbe683a60ef2cb849d83ac53210a60e70bb830d838c7fa28e60df37da03a1c960db2738b6180ec52280b5e9f1b0857e3884f7f02382e13cecf7e3ce5b137328a327a74f1f80e8f1d69adb1269a821e7024b877c38fd22e160d7195a07d834cada31b8889833c02a042609b04ca099832c1e625560c71808239830c93628460bb31e8a1582ccd5e2d660ab0b4830d823ccfe26e894d822defe19d838e010802e06150231ec902181fcb262d44c673198c5a6aa60671e9902306583a931ac2ea0b4830e1278eaa2b89fc64084c5f3178c6a2ed60577f196257fbcc862ed4d0f1728d0d203c19a203891908cc19a08c5f6b066839d589c32a58953cf7da93ce2af96597dacab62ab93d13e4cf923bb5aff2f88821699ca367f588e158acb2e7da9fd628d503b40e88dd31dcc760e756237f183a5587ccba32d8821586c8362514ff32298ff1585cbb63708d79207c096207561320c891157dc1c601355d72f88825075c1d6077804d56ccc662ed53bf35f8b812fccbf2416529b2658b51452cee2404507b41e8a3d451ca3a41ecc4639bd00a2d44c7729989152dcc7920ca9ffd203caf20e7441720d8a0d0c2cc86333401b0c29f8e00693be699907a31c907636a8ace2e08de20af95b257d8e6e36d95d63aa962a0bb87961938b71006d6225878416006929a2b6a08a58444172c9801a4a6907a452914625689a2265897e58496165868c7620d88aa2228946105880e33b8cf62e15a670c293be2af9f8e588507b0c29f8e41e56271e89ab10c4c2ee0c4549f0258821422cd767bf50530519fed3f6cc9a81f4f5f04781853acc9c68154a4720c819a291a07d2d5d07228f4a473e688690c2ceb20c2914a2d5961e3d78a452d5c30a819895a45196222798b562cb96153f0ca660c54b570c28c7228693be3ac96122b0a066256801a4a68b5627383e6105961a5278db62cd883206682ea8234eb30c2a06627c8fd930ccaca3f0430b41e83e60c2486f31e8c6620844174ef8eb26bf430b0c2a06641e8b56105961e41d8daa0dd87ce82a8e11105d3be527801a0c29616819907a2d09626256929a2ad8b2e699961203987fa30c8a8a36d95d658a87ae7f895f60ca8dea4148eca1058f9a422886e3488e217f8c3421d68df682c4c334ef801a4a680e62ad949e0baa0662d5895a6bf8c3221b8fa23979fe1699c30a58593be0baa06641e9626256801a4a689c258688a606695d658a87ae335a0b90c2d07a0f9a06641e89da58489b658688324ef8ac2006929a0398b56256949e0ba819a81f8c9a0c29a6656c60bf02e810982ec3aa246a0b73b88ecd6bfdafe4ef60b33848b222f78c8e33360ab37c8be233360a310d8305827df0a061606780fa065825c082042608f3faa07f3b28fbe40a4e3b38e8ed9819c01a4a693be5888abe3f6961203989a281f96162ca87464038f9a326a08e819961d823c01a4a6a08b268914581fccba41e60672b3907636a82be1f3830a1fd8a66219605b01f818600d8109815c8362524fdb00696224a6914a41ea05658791462658fd9815cada3f0907636a8376814cfd2811daaa38460430bb8315807c8322454ff730d8ff640c401b006895a8078b620fba01d80fcad62d6603729e8b5980ccbe241660273828b21807d622006a0265898c7232e96162618962584a01e5866027267897a584961a808c1062b68c7a7e4601f0418ada7e45fdb2349fd73eb8fd5450c622093815e05a91417e8cac61635f9705a8391006c01a7decad619951437e190670be804d006d62241993be2af801a451961e4508ace7fe8b2a5858daa23c87cd419c2be41990765875f772fa8821564c7fa73f401b0068b625645f3b2bc89157c0c3421d68385564d5925885d670be82b9564c01a57595b2451961e36a90762e095f61d0864e759514756c93be2af8b260b48b52)) (q (ReplayFast.packedGroup 6 0x2c6838d8b0ce5a3c04dfb2128c2d1cfc2ea1cf9ffe1a18df98afc16e18d85358aee2ba5ef878a60062bb1db87a26154b1f2c7838d86ccba61fb8bae1fca1b18adc02606162b304780ba07a4bf30288bf12becfea2be62af2f888193edcfb608e62ab7a0a12e7a162a704781e97ddd96e7c24a4b2b18b5e7dd8a492b7c3662c848e304f84d5236c8da2b788e18a8c1961809c358a7c136230629b02682e120fc83e03d88952facbea02590598a5c2ea7da629329d8b21805cbde2f88a5157dc12606141bb06e95f53cbcf2e805628f33f81d2253628b04c85e18a1c98626592d17e0c9c67e06247271a2458a0c96260f42ff0cd83d20f5811e0bf627f463804d105c896105889189ecbe28406277253895620d8a15805e0162946273261934989bc32a5d950272b2902589adefe7f9cb967f962670d0816e1d4838987cc77a1db976985ce1f285c9519898ccde84a625f009802a07a625b229819a0e7a0b624561e71d7834237da1e5895c2da0b7804d3dfc3863df83897d5c3427d5433f0cf81620e262531fb8a222a95e330108a2a78c624f7369eb628c9ec585cc76e85c536b26689922599369892ca1a2cb8fed891ccfe58661471eda1453f8cb221fc8fe17e0ccfe7e061bf1d69f02870808e37d9f5a1c884be06161bb2c683cd838cb2e83842ff0bf82aa01361731d98772540514309e9141412cbd641259cb1df99c9844d85e86e606725ea1bd41ecb2641e46f30bda065149c5261bc40bf02fa111050c3f605051472ab8b264514a4b2b18a49188c3e21884847254894e211a171411c8a6411501326588e2404a07d831c0e683161c7229a1c5680c75e680611f0f8833684762432b387cd88fcac61f3623b2d1a22d86ccd0a2555bb386c9bb1815e0563f362371c18b2188cc98e699622f1fc8a2271b622b256a0d232ea227889896226191dd889d1f225b91d9888c7f228883362c861872ca8962229a18681f50133eb9011834c7ea1fba0d1674d9d2835ce2638c91d62ed43a383583a1674d9d22ed61cb1fa88b171bcdf6677c3422c859d34738e2a489599371b8692718598b1bb867922ec1ba22e8949274c9d20fb8b61415c9c641546e336a8b811b7c6e22bd86dd56ccc5a56c4c9f04c8c9e872596f664996e67784f6662596f138996d664d9fe66484ea674621f0098036061604b0258be28125a0f68399ad886ccfa33c8bb5885d9ae67ad9ea13a9a2d86bcb462d0a1ad884cb462d2802600a81fd883c72280ec12680e620b65d998213d99657ecc3fa7ec62032c18b022d2871e8808725683da0e13d9a2d65bc4de668590f6439965647c126131590f65d84de65b5673035804d1bcc6f259c5903882990e64784f6640620b882999213f99a1882c4fa14099fd881c32a6ac620316a87c9543c77254361ff39c8ee987ecb9e33341171398115113cba6113804d030c0c202e85d987bcb4a87ba1fa672992f64b953587ee1ee2d294f25e09a3f1e8975d685c26a0fc5a0305b8389650c7b25f1593b19aa1dd1aed94264e855e1ae593b64e9a01650d94268f855a68561f72ae9811363cd6a36361ef2d2a1ee87cc78a1df877253b61ef2d2a1ee5da876e54061ef2d287661de951987acb062c08b4a1f087ca879c4b21c959cb1eb879654159bf02ba1d564bc7925f146bb14e858215e992e1ae99bd64ec53a158855664e86ba6724f8b2d18b4a04782423e261e33498bfa30e61df02d857e87561db3028b463218d4234161d73018439874d00681fcaae81f61cf10e8c3a853cffa3c14f8b02e81ed1aecb462d2813203381fd1adc6ba29a86b5054c06e2008f8a0544f1f0179ef912acc9214284a90ffcbfa3c7411704583fd3c7cbc6853861d343cc863088d4624d8d0d187c06a7be43ff320854a1878f1e0ff61cb16f84cd871c83225b8915870c75a86061bb86e986a25b989d617c99261761bf2598972619585f25e899e61761bb258898661e48b32b388b186dccf6210894508cc96a08c5a672ac9a6578acbd62f78de1060c1820e35dbb0f89f01767cc922f985163335bcf76f85026f35bcb6f29e4277784de79c5bcb6f284e213d9d9d6f2ddba13a9e296e4db927779be213e9e716e4e1b66f284f66e461b714084fe76e61b386c9dda13b9bdd86cc4f213a9b8d6ecde3e6ec850276661af23e8a0d86ac35a2c861a77889dae13a9e6541ecaae41e61a33a4901d835caae835619f26d8b59786db5613a9b51763d68212596e96eecc9e1325b837639b821379bb9763c4ee1399da56e9dba678684fa763619b222848a2236197246a1932b78b51078c1e2076804d863c09a0288a49862c3420e3618783e90092b9cece3b88eca2cf819a20c8fea2b98915860c3420e2617f75e8d2675f617b1118c2d85dca9e0bf894a85cc8ba013616f254894e2a78b1a0f7616b32388c10aec2ba01361671549d31858c08e0258a497e5c2de7e55b070cd838906ce13606c508b1c8908a1c5489f2f5848d0f6df726c141b306ca1360f683d6) (ReplayFast.packedGroup 6 0x4bdc27609283cd4b7c05a2ef885e28c88068da8c3d0bfc08e0bf52bb4a9932949fc34e49f52a7037937238b9379452d14a2d45253273a03d037d37a49480de7e3527f1ed9f59494ce2a4dd50db2b590d70f9858d434c7761f784129184e5b1ed871d0b0c2aa0b840df0f9927e4ca80de4c38cba32f93564a98caa2e08efa4d092522b0927e0ba90da80f841a2738d463578d564de93661e282ca0b092ba07d8ce217b81aa70f42cb20c8ac20ba8b3e3aa8e5e7f1831a6ac96122ba8e1a29b42c30c383160af80da8bb8446024848d037cefa4d092522b082ea43490d60ca876e12b8eca3b38c9a35c8ee280f895a27989ce4b793564d9961220c88a6841831624582ca0b080de06a81a23968f024de99be1b092f5732c5c67ff4acb0b4a0a1294e0162948b5e23f8aca5274d972f28d953e3c4da3334d9728c82b23e38d95722c90a34a9c09705c68e1a59d21702d83e6308e2e631593b64e841d701dc06756a1667055c07701856215f9d29701dc0a1559c05721dc867aa9cca1a786827355c877219c8a77986967705c8b1a186a27735c877219c8a1a29c95732deaa732869273a5eab1a9869a1a39ea9737e46a01c807a737646b722807677561ff018a1fe03a64672f1841d918c1aa917c2f60ea4ed72b08ed5235cfaa31188d50d1c3460f3645b6848b21915c3e27e164530cd83dd828e0a2822644f90f841628560f74c4a0f64b8644b20e8895911c04600c8185910cc8a3238b220db8e1190fcada2b58a1587fe1fe05061a3868823590ec132131505335b8671235c7fa822905223564370cd8b4a90484c6905834a2a39f3d0bfc3720bf643302a805608180e9200cbc27ec88023e18ef590bdd121379d3990ac21e6a6628b132a28a1344ca332884d1900c97e900642725683a1888cb4a88864233248c8a1c8641f02d855210e43d70cd83d5906dd227188a3274646c336f86c1905cca213264130cd83e2680640f0c69fc631d4ff32cd8b2a3fc60c7269a0c58d8c9a28d84ef32a783cd299c3aa0e98a6629a8af22bd89223bc8e21296d006296640b2178801901c5168004ca732984cd70ec75a37d9c398d9d84e38998498d7d782389977d898ce326344a5b0ea83a6296a35d87cc31a7f1a365865cece8658ee2295891d85cc96689860ff87ca171412cada41260e32aba0fd28dcaae28d608b2aca0e1238cca62385f977efa0892b9c9762b943db7e583d985dc2fa85d4c6b2ad8c692d5cab62d5640326a89a261e63ff0e58b4e08083f18fec8f222563f73158de18fccdc66aa63ef3348e218fac2d240f61932aea1918f4ca623886193268819a864480f066897e81f90060c6880e1d48a668f463e736a8a418f7e3de8f8ce2e38c93858f7d33638993318f6ca963718dc288b9f298f5c71e1c985b61f2439f066839e246619320ca1918f4ce1e247475325f9f39060c3421d481818f3df3a3da63cb315883a22263c767492298f0c2d241e63bf01280320b863bb0aba29970edf3e1c85b236c8821e70e63b728a8a2619d63b338b8e325d663af1e0878a5a2639306aa3918eaccba5c38e265c2634b2108949203c97e7f1831a7ce8e1e20363478d2a346606634b267a3498e9cace2d763a331b8891681da062c85f3b0c69fc606683aa0e98a667ce639f0ba83a98e6dada7fc63970afa2ed8e4c7820ea638f05ba2f11e6c79a5d7638b1e085fa0659c35362ca22362638718182358e0da2a13a99e58dfc1d226fa37b22a894d8bcc3428bc4a372c98a353d3cb463d3608f22aa08d8ddcc9280e84ce8dce10e8bb636f23e88ee251636b3e19031203c97e2036367066880e299891d26cc8aa26c96198d8c0e608e61933b39fc63b8900686489154a6cb2a4a6635f2b88b5131dc19a31d635b4019ff9865cece7f18ee2401a1958d5c842390635332e96f98d3c2d23cf6347267a3458d2c97a6036283264a2818d1c96e60f63171dea3153d9c7321ce96f13c1cf663c163430bd877a0ea633f5c8873a58f61f31e2a1f18cec7821e293f18cdc75e0cf63330748cfe390632f20c895e219439f3f18e3e0e74d9f26f8d9d8cac79a5ae46ff32486fd8c9c2960a781b68c8c0ba01355d757589018c7c8f6207631b7f282398b4e2d20e963171e0968d8c4df0a230561325796118c3ca4e8254817205a23d588d6223da630b8c28982269944d8c2d24625c924d8c1c8328b75a3f1eb9a3d86fc34286f63031d483858bfcb1a2514b771af875a2dd62df06688a68b762fb136a09d8bdc70e2e062f31d4838d8bbc3421d6838d4fac19606693e941acac641a8b5d8bacfae2344fb3266814e3eca2d58b7c3aa82da2dd8b9cfb223762e332988c18b7c96a24562670fba2658b6cac62d761632b48836270888d1b3c7ee1b3423f263823d3ecc2363a48fb1130cdf61c89f5a1308ccd292cac68588a498b5c99a05388dd8b4dfca08d4a5f2cf88a6066896a896839e2979fa73fb8ec57cfdfa67cf62cf229a249005dfb202b80158b2e0b684a62c7)))) (q (q (q (ReplayFast.packedGroup 6 0x68e2a7e3a03e03795ee3be89fe27989ce576929257795e220c968e0f99495037df8e2e1801a38aa03e1d887b603789e60b240df0068e2a80f80de45692320b2c2ca52c523380f8efa27f89ce58c92a21b880e62b29651456d64a2739641037c2ee0068e2a80f895a037964a5298efa27f962e4a78ed67ce8ea9037c01a38aa03e03794b23be89fe52892621b880e62b294a9037c01a38a80de0b2cb821b88d7e31a965d037c2ee80f801a3be89fe2e086e235f8c6a03782ca58d4cf31d893b64f58efa27f89e627393c248c93c64f288322e187b64e282f68b7486f57393da7e3886e2e1c3e61f0486f1d887b652d8b821b88d7e16696610c9c01a569886e59a801a569886e57a93d25718e2a5998c7218b865236f8aaa0bb91561d8830e0c98eaa2568f1635886be33c8cfa32d864a1069aaa58546534f48ac24f3963a22c881232a86510c9ccba0c996452aac2be0b4907659646534f491562aa8ac24f3963a36a8b850c9cdbe0bb914e45487620c38eaa3ab9fc63c585963ea86c27c886be58186521ed94ae841a3422b88af22bd832602d88d22378e2201ba2c2875486f0068e3238b95ce59b93da57c8c7218b8abe0bb9d1a0c38c9a403886e3588cba256964e2ca9ff921bd5f24f682ee2af801a5739d1a0c38c9a4038eaa3c5915a33c8cfa33f841a5959c0252d8b4a1ed960e0cd9f2236d9f0e21b963e598896e81f5d1b0af82d241d9661700c3962e087c1569d28a38b95a51cfc73e3ca42cb0b28ed53c0c0aa21780ea84c8c413a0c56a02d9fce06b8e823c05b733218d4a3335b6f5ad96ca38b96d1365cffa310407701d8d950acc0760ac5b6b1368ea56d9cbfe02da1cd6c9cbfe5a45a930229afd568ca9a37852df23382224ce4f2f3cb9d061409d393cbc4f213b9d1119ee0060e440a3136a005019c4da19e80665689a8e2f98d6a7c180a202192de1399c6674f9a920878e0e7528a323cb92b94b7c67a01995a24b78e0e6dd52df19e80666a38d6a0219a560289b661368be67c19b2628c9c024ae8606183822a6da984a3518d566dc9b6e2fe92dd700cd7e2f99f063cb5a8f6a39b561379b516a3c4fa1399d05568d5a213f84e674e55a36d884e26d54d6b136a001019c67a0199d352e5e36a31040676d684ee74284f275484da2f99f060e0833a0d09c6a0198e0e10a9d5e0289d5628c8bca35a866e753467b13680926439dce2e595a20df836e19e9f9a81b8cce8248e0a38381863f88b22294807e025a0da7469a8e7579d0a1a98a325c0974638b974d6a3c4de9069a8e4ae821208a9c0224b9d1d568d5a2138a42d19ec67a2e5d972137996119ec4da0df9f9a2f89d1a2f78bba2e5875a824818600b867a80284de7578d92753600b7488d927435d1b74684de7555f9b71a84de7185dcf024990e74d9d0613684f674e837e719996a8248e0e0619d4a29480961a99d3e28c92ba181970135dcd7619e4d9328c807635ac2a635a86963645dc30758eb95eac6226b6507f0c1901740587dd393c76e0ca9ea929ad07e3b187b24088e4e3368a6a2bd8e215e9ce2a5d5579f89590755e5d0662a9578f36f8d723fa86c220b842e30b54bf0bd8dbe1eb94bd5e1c83225d891d5dfdf021ef57671de87925f040f303c80fe8e656df287907622c809e4179afd53fd5b237854177bf871d4bfc9b6240518f31e9cd540fcce23884e4f06587b20e944131f784121b24c670d0a069295d7aa5df9dce53f8e2e0ead77e1e297a60ea9f8e0d690765e79dc25b743ab5e99f7a4bf8c662a68a8a29f977e46383aa062819a5e58e4e2d694162708dc65e1841a2b08b825d986ca3b28c9a40f43ab5e99f9a0fb92fe505a00a5e3977e1e282ea0ea8eca3268c6629f8b5a3b5978627097965a38a5640fd03e5b7600b5df878a0ba83aa3198db629f9f4e86797865e58ac22b95f9b7e397a5773ddce43697a521bd07622c809e36a8ace2878de22f68c5a21b9aaa4174c6731997a6773ddce5df5eab0b4a105773ce2e5ea503f40f82be0b490765e74c675b790da53f977e5ea878a770979e2b1918e7e38daa41a8c663785dc3505859a0b48ab635fa1062e0a26d756c1ca8515d2b1e78ce237a8e2173ac7fa261a08a3f58fde3e78e5e7e68865735cada2265c3f24d8d112decbc290244a7820a00a7f38b7a129569310ea14e30d568f1e282ea8b755a374d9d5213a9d09567c98681f559b8ed9efe35d8b21565e3b62c8558f41d88b20b78821562dfde32498ea1344a432838a4228454ef289867952fcae60eb548f0d0a30104dc13607c53af6d682066a553774dd93ae53b876a52f53af1d98776530537b0cd91227dc53771dba3154dce3122c853677429d3613b9b591b6d69a53187925a446b31b685661ac968d4a2d3ae4a2959d4d5c3421c29f3d4d0cd7e166528b7e383e652382ea0fb928a006958a4d0958e1db84ae1cb8eca7f18c9a3da8ed61f795961848efa56853431b88b82569959a4cacd7e4c3c78a166514b5848aba2ca9149) (ReplayFast.packedGroup 6 0x44bd9d244d51134a59dae76584e66e2510b1fa88b244b5103473896e87491c9297cfa623449eb67491d1247c61a24790da448491f18690ce24790fe27a9f7a43149eb1fa88b24728b2e0ca89ea37a91d527ac2ea297491f0ca861a43389ea06691c206f90fe47482ea2609f6a3b38ee23a39f4e24749eb4708ad627a90c5247d1be20c80e62478d2e08e4a6f38f908e3b38ee233587a28f4891d186c61a29b90f943dd18a4444a6f433861a47890f629b832a2cd87ea22c910a4458b7237a8ec638a911206fa2ce44049eb27a8b5929bca6e186910d47cd9d248851e329b861a436910d462ce2a445511b38a913943dc61a43d4e4f38b911529bce2e445861b2eb8bb22e98b9a39390da674861a2af8e2e471922a88aa07e4038c9a29ba0e64644a6f0b49179186ce4e43691a22ec8b9a2eb8ba639390da67492222868ab648991e243391e620c8b3646292261dc82ee36f8a6e1869119478c7721fa87ee2b68c6e225918a03682ee36f83163aa8f16446d14e45d50a71fa88b24864a5b27ca0d1277c7ea22c89de47f8a5a47d49df1fa88b21fc89de4298cba05c921a9098901429c7ea22c90ea4ae8a5b88a83a1277d0ce011803e080897e0668a5a8ff81ee81f9c1247889de48643272588325393d11a43390a647190ce4298ab63939179446d0ce44e90a738b8e2a37a90a61b2832a3b18eca326911a4688ab63939175446ce2a2cd87ea2b5866644690ea22c91da48691ea7d3a2ce47f511b2cd87ea3be81be44691da43288a622ca24a4a951db0ba8ed5446cb361fa91da22c88a689291e1429c7ea44c913622c9f7a32e8efa44b90a644a91262e1911906fcad606f51df27ea0d1471c7ea22c921d468c7ea22c9215362cdf636251070f88385433d1c6433932a48250cf44191c61fa803200f8b424848e2a4838ec23be9f8e32ea22e22c90ce477810a0f991f2468920603987721fe87c26ba538b0d087c14cace2e4844d8b2d2834e36252ab2d0a22d4a8cbb22e68bae4a7cba66744b032c38b022a9429f03f829d4a5d29613e84ee78852976f084de6eb529306696c14a3e1a22d4528b5b3876a6004cdf6108cde5ae52631db9805291c2ea29142b32ef885e0ac50732ac907282252330829a553e5c11e8ada151245c8321fe88a68cb8f9624547ff8728ace1ff515b382a221454c3e27fa514f0bb9f1d405c5a61914fdb07287bd3edc19a52f4e472b08e453c7c19a25d88320ba8fda3b543af0ba81963c783ad150c542151855a7944543714854270b4f53863a071291cac20398a45221c8862854a5b066a1921d48a593cccb462a94f1f7f2a0c53adc3e21ee4b7b0188b790c0c03e01283028944e3b4058ed533cddfe70c856a7874bdb28a8a1e2c48f7d2ddc32a841408302082e12aacace22c8daa41d8de22f69f0e0b79f511cfc7ae36f82ee37a864e1cf47ff22c8daa2f8a051198c9c658643ab883a1c10c7d6221f740df1d98661006c01a0c78ad62d080de43586660ea87fe2dd94924e294aa0bb8ab60b4a0e62aa8eaa52d949a3c58dbe7c84b77037801a0c783aa2dd8cf24f695ce598960e36dcab63934cf32b586662d08aa92ddcad643586661ffa03e2d08e2a2aa8dbe0bd8b7627996024a5960a4ee8efa06f95fa57f8b870398ac9279cdbe0bd877a2794b774ec95ca4a395ae5708efa27396262ad95b62b995bd2aac34237d875a2e0871e366a3b67bf9f963a7a2ed1ffd5aa4ed95e65258ab639395d22e0932a57c43ab2b5801a4358b4e1ff95f252588b241d8e2a0ea809e3be961d1ffcad6435858e1ff8aaa38a95ce52d877a1b8907658387420dd872e1984aab57293d652c966e1b882ee1e28dbe58289e71cb8dea21bc64e3cc47ff2b58efa06f865322c8be2563431f00680de279831e38c8e2e2af95ce57c966e746a0e631c8eae31186521ff960d194ce2e7468abe8398c9a3dc8eae3cd8eaa3d48f160bb8e3259b87661cb9f221938b6e1b79f161f78db61ad94b635f853e7c38de2569963e2b3a11e59892aa2c982b50c7c01a2799152453966a57a95c62aa8b3a38a8dbe1df82ee59986520c796061cb9f221938dea3d08f4a3ca8f3610f8aea0cb83327c586aa0c48fe62f3805e38e8f1d0c7c01a38a966619489e657a877e36f95c62aa831e52b834e37d86e21d68cba2e087221c78d9a8dda11e7e5431f37d82ee839a1063aa831e3c58b751cfc32a1cf46170398fb63b542cb1f7861681f40df037853a0b2886e279c01a4f48e2e4f642cb00680de14e82ca38b8e2a1ef87ca37d834e43696662e086e21d68cba8dd8d9a1c99efe76e9f950b2c0de14e82ca21bdf8e0f987c90b2c2ca14e87be57c966a7468abe8398eae31187ff2e08d7e36aa0e259843272ca8b510b2d5ce006853a38b87ca43695c5037c76200683262d39f8e80f928a256886e38a8cf203795aa57282ee3be89fe27989ce56d928e56e95be2b088320398ed62298eaa3ad8f160c68f9e1b08912245a32e21a8c0602d87fe5a440df)) (q (ReplayFast.packedGroup 6 0x2ff9fb203a860230e48f7636805e1018d966738bce3ba8eee39c8ffa447912e67b8bc644090ca64a848e0ff891e87899f10ffd9ce10784da6418d0e67c8d260ff407b23188f601e99e144bd9ce44a90ba67c512b0178bce3b6a082449846a66e512715599bd447ca722d6510b34e88623104d97636841e120862611799ee66e8bfe0178bce3bb8ffa3ba8e722f18d961078a722d68c3634899f214a9906440a43270f9929440ca1e213885e67888f28ab4bcf10784da7be8bce2f199f637599ed433c52a64150bb302910142aca1e433441f1078d7e42e8a8a29c8f031208de10c3c85e0c34d9729ca0b1107d9f638399da2f790aa42e8a1e29c8dd667b8bc60068502641a04a6788f021078b5a35788fa1919b7211f845e14e99f263699ba2fe8d2202b9691107d0ba42a99f63758a1e38399da0068502641a04a11f99e267b8bc62a18a726368896217910a107971a5bd8eee38c8d95442d10a6764f03080827e092826e679992a6368d323c050bb673801a13e990642e99da13d8019442ca2a1a0869e675815a67d51032898a222f59fed43ec28a65a50cf213885e21899e28c799e5432c0aa08480e942ec37a65a50b32898a2a66250ab01c806a65499060dc9969426c07e2888a2a047a3213c1ca728a44ceb301a1de3c18ce941acb8e2e48d0940ac9a226a9869404ca1e2c84f232ac8f213ecc3c216787c93e4cf9226689924d14f934ce89aa6194ef721692dd24ecb462a1893a2c8470b1c2a235395ce5617e86125b24e574af85fe4df4dbb6a39365329d16e329920e4594ca73298d934948021329d16245a8e2a45b4bd32f491d245886024314bd32f4916a17e90e92f4c5fe18490a92f2c85e201491f047824e24d80ce24746db4dd86d9200c3e290d430f018880101ec07a0c34b532f28d912bacb2a4624abb090a2b1296e1b200846ff14786fd04fc13e8b849ff04f8ca51f8c60e3ec401f0f8801d18fcb2a404442b41a9fa1100c78a68f432372984ee6cd430f2f48f9205041ef258936d069ca8e2c841a30689d321529d25068c55614f9d45016dd2e754855675f4023016830e00881a2447402300892aa069830e46541a700890ce00c804a011803e06981ee89f8e2a46441ef46481be4618a5a4608ec242c88325a390f9069c0220c390ce0bd877a068a03e06981be29689fe467919a8c190b9069c30e46e8e2a46b41a34aa802300891ce008805a0c391aa0d080322ec804a2e68df688b875a45d86761c787261f2a1ea162915610aa20a1ce99026689a1e0dc868e657405b436830e0088b4a88b91a9008d0ce2eb8ba648281ee00890ca01681a60c881a234681a22e9803e11483e22ca896247791ee2ae81a245b8bae011914a2d490060c6a1c6062857615f9c06749863e13343232d38bae2ec8ba62e6a3c5069c30e46e405b0c3921648281ee00890ca4338e2e0168e2e3389162068c7b6847405b2ec8b9a2d38bae2e999d21fa91d222c91de46f96120c69101008d206008921244e4023433920a07b91de889910a2cd802246f91c2475917e20c8aba0bd87ae36f83264019fc63c38aea7ff402348281ee477a2260c390ce2cd87e238b920242691ee4648b2a20c8aba0bd877a2d490064039fc63c5831a326a39240a9ffe06981a22ba83223c38dba445a0e60c5805a40080223bd8e5687586b610082d2471510b477910a47b8e2e46f510b45290cb4808e2e4704d8b38b91ed08ccaba584831a47841ef4828d8a44b803e01181ee4328b4e0c390ce1fa87ee4428a062b68c6e22580da4428232449911d08cc7ea22c8232449c0320118b9a1d6a22e32f842a83c8d5e640801908cc97e46791a681f901e3a482320538cbe44f510b1fa88b225fa0d2442819a716993e88b919e46987fa466510b1fa912a447910a44987fa691a22d44bd0ce4328b4e2eb8bb22e98b9a486819a44b521b2d38a0e00f804607b90ce432897e0c38bae2ec8ba62e6993e674a22e46b4d8b362830e46e921738b919547dcada22550cb43291f648590e906ac1aa33887b28658a65485d0ce0c390ba25887ea22c92ba00c80462e08d7e83ca39641e521338b9121481cb4e2eb8bb22e98b9a6749205483ce2e458520b2ec8b9a2d38bae2e999d232e920748a8e2e47451f72eb8bb22e98b9a835517378f9e2613d9d99456ccbe0064fdb0ca82ea8964a6f0678919277cbae2ec8ba62e689e9247c5ca07c461b0668dea2608a6d0c3c30e247861a473430f18690fe27787ea22c90ce18691ca45c897e81f900e3268abe0b4830e0bb917d394c32a8a549df277861a47549df247861a47390fe4318abe277917e0bb8dbe44891ce43380322eb8bb22e98b9a00f83e24de8fda47099d247491de8898e513f6c3e24569fe9394cb361fa88a62ca8e2647488b24728a1a47791be20c88d639446af0f886ae3f69f85478d0060c949df18690fe24789de473518b2cb91a1277c2ea1e8832a0e5891e4338bae2ec8ba62e68abe6ac9fc6401832667489dd) (ReplayFast.packedGroup 6 0x2ac895e24554a30d18299526d49a5da876a5a5549b1dd87665a8549744787f28328021415cc6e41554932a08aa2378545f31b8ada41553df1e187725a753d738a93d54f6ce2a52153d738c96cd4f4cc1e7df53cf1df87dd4f2c7861df93dd4f1cc4682253c34028325040c10212352ef7cd8675147c51e4ab4b6b70c8b6a78752b34bb876a4ac53bb18980194edcada37853b30738d9d4dec0e625d82393b4c2ee1df8ed14ddc19e5e14fa3259a129399ce663e85367275a28d346c83a346532b01f88954b7ca0a2d652bf0749fde17752ab89d8a0d3efcb162c6871d3e6cb163844e531868e51291ccca006486b2698ac2039819a2918d2226988325e18fbe3f18f9a3a4886a34d82394a9c64a3fe521f487804d4a5c07e042521738b9579484d216484521b2558021485ce2e8d95213898984d483df468e752074819825482c3e62d8520762a92065548e2e43698a1481d2066288e2e62a520751792066298ad6163a03e3be83ee27398624ae8f1e625520738a98a939bcfaa39b51e32ca814e265a2e504dc0d22a18b2224e8135471cada042429b0f882993bcc0928558291390ccf68d5429b07389d63908ef235282993bcc1ce43389d6471429b0a6807e0a54e4307389d62538e422c68ef1471c1ce013a17686ea14146ad1aa47184f613e9be9471dbce79e51ab7799dbe13f9b95469d16a79e919f1379e4945cdd4a74884de757515772086a276f514b45c915613a9149455d156776519b1a99e613bbdb2a3bb9c81464d94a665869666c518b666994e1a599b5461db826e9518332d8cba22c8c7e0279f0e6bf516f2ef853545ac4ea13d869a7294a7f29e8a7e30b5167791856270a50cf1fc90cd458ccfa33d81fd455d1721389db5452de3e1379e6d451d13e45184ea13d9d35451dd0a1389d0544fdd1274e84de754512f1fb87f22518021313ccfa3138d6144ac126134512729e95a13c8cb2e3c84da337b8da238450cf1fb90ce008511f33f8022886510b2cda2cd314cc526aa51032c5a1b66aa50fb1549df935ece0e3828d79433c9d62524d7b35e8e69432c08680046bb7f7a43a1319bba1ae813a91650bb125879e7884f5371a84de71947cf3a98f521f34e973218d423a550ab6e584e67684ffb37a832a1e89ac25894fc34029ff93e0cc4a1064eef1399c7d2fbcbee8064eeb1fe89864514ee719c866e2eaa05d3a8c5ea08a82126c84e7b12c8019076c1da7d94d972e8a0a5043c7160438721354c3366c24d4f13389fe13283562c847a785f9d511e6d3761b6c6da1e6878e1e995051e6c79a53c4d3b0dd83d1349ca8a3258c7d343e23e36ba2d9219cac23e68c9a3f0886530ed34e61f819a5534bfb13b84f26674b8f2e3a1f92f3d80a6198e2e61b491f2d18d1123dcd9a35e43ff33283fd005c05600548172b6888d204e23e2058812282489f2ff8bc65a448272b88f2914dc0b62ff85525a4452f15a8576785442314d9b7a006441f2f9889d101ce3229542b328a94ed055e23a008407b16da43901cc516006405f01c805e2f9998501cc05e661807a01c80868214073017998611e805e661807a14b99ee017998601e8a8629c8ea62258e0e80199f665498da01799863a999e221780726738a1e28c82b258d8f82115a08260499ba17b9fb101ec15628a805e6618a1e8a68079055c05e024998501ecb120e340730178472661405f2878a2a0178072020995101cc05e11f805e055992a01c807a67b99ce2f38eda82088262ffa41d055c15667d805e107840623d909a10848f711f805d209c46666e442338385350ffc08a80c415710784da01c807a67b8bc61a98422017815667883fe66e847e01e99ee017808a3bb8ffa28799ce2f8882621388820998d3a67943ff119805d099cbc62ff8c39055c41e136807201e99ee2f186a61088ee63a88a2628a8a320b582a619d99d501ec48a017c07a673848263699ee017886244099e5017d9ee636805e2f38eee3fe8bc605599e60998bfa67c415705598da01e99ce10782224334267636805e2f38eea39c807a673841e2888a2a2a18a8e099992a90c990605e81621179671099c07a6738d5267b815608088f62a18a7224da12e8fe8a11055d8da0178bce3ba8e7239e807a67388f610784da24799e634399f20ff8d52636884e42a990634988c6055811264a82668304d2721390fa2854d0f636805e01e99ce2f18bce3ba8e723bb8ffa24799e64408bfb2fe8d2230e491f21883ff03a80ae11799b901ed8da0178bce3b68eee8208ffa01e99e60ff99f244999ba11a99ee2f1886287843ff636807a679805e2f38eee3fe90ba44299ed01ed8da01e91020ff90ba67b43ff636807a4408d2667b407b636805e2f38eea39c85ea432992a01e990608780ea02b99ba0ff8d0e365407b636805e2f38eea39c90ca64a88f6093891e67b807a3658d4e84b4d9767b98da349d12a67c407b10784da01e491f0178bce3ba8e72432992a3bb8ffa3b6a0822f1a1e267c891e66e80ae))) (q (q (ReplayFast.packedGroup 6 0x121cb4a0e5921a18984862f58c5a0469f2a662411b67098de64c805e68d9a2a3018216046490b75f9d2e74e890a75d463b3668ebd14bccce32392a904ddf0a1418c8e23b88c1043c10e30d862e04d863a006810e57799523ec83f20ec996a0e38e1e4228d59043c63a04d862e14b801a5778cba65483f20cd999a65a9f360438e1e356d49a5ae41376608d5e356862e18e811e44b8cba32a8cb683c8c7e3e5a21289791020cd8e1204d99b730b8419660cd5e356862e18e912e32e8caa32d8c7e66699b60fc998265f9d6e4f7879966dcb4a914a16e0f58a822a38de266cce02593599b1ef87ca2e0834e3669f9682b598b333835e81b598766799fa137805d65addd278d84ee6f5595f23ea44d242cc8234a890a70359533cb9b61653ccf21769865030c0ba030993f33c986515bddfe787856e79d592b3128f8281159075af898e6238c56636c41a81158ab38c89965af58a30e383360fc58676db93d74f598654e0ce2a4e0568f8f7937d588ce02378489f02d889d574d6226a650435749d51004cc2216c80112dad0422da454f153968e6b158271e798555b4d8a26a650fb43e9825160c5825b45623703821675d52b758892b5629c20a703568f5a39e6d459d1667544b972178b962de456762985666ea822278f58a77ae82226f54edb1298ed915fc57e6c958a36d8820670350fb43e9bde0819c4543ec2220859b1d33cd0fa33c40eb02b80e9625dff62a9586b6a69b620889d755b4ce1e5b4586327f8d120048c9e61858675ae8e265ac56bf62c982e38b98ad58cdb9a6ab82227834d1b2b69cd61468d190cfe1820cf4d1790f9632913433f0cf8d1540bd02e5af46b36ad9aae6b786b26b558633078949032d6560324f932698f91609dae6698820e69c57976c79c22712861e7064c532f58c515e3dbe66e6856e6ea55c714b8c3715c8fb2571461f2ff8bc630da14a18755c75719d2d15cd78e15c9e161599e455e3de367b0856e781457315e857277e576725591f628156df2108a0514bc52e7859dfa15d9c2114bd6de14b856e71356df791857e70a569314e85b25a49dfd5b3c85e01d56c301d9cb95a5dc3277f8cf25a4c0b66c952b74ad9bbd5a3c21670c567f09c848d59ccdda2a94007591800559bd9d248840037449d7a0009d2d59ac16e00656677749ebe0009e05598c7d65d99531597dea2776868e738565b7b59e0e7b28bc26c94ae72b9819a8e756572d29795594d0667e1564f8c4850543ed0fa70a853e708564b08285526e650fb15190f9591c22a0879bdd153c54e6b9821a69c51674599c0d590dfa2292c372292563f7619c1a777916e7795223474922a38b922158ec85e79a56370fba1151e4c2f61e440eb01580e958cc70e378562f60b984a6068eea6144edf3b79e161549c4d001da620898005588d622698820a69c5623084821e6c7561f07983f1585c33a0b8560f29e8de14b0c3c20fc51670849a99410d1661528546713502f4b089965b24edf1558562708466b877866a0504e772138821153c22a0849c45141c35e2c8443b4ab8df6353406b01a8e76187406b01a854d099c50641040032f18bfe099902e40ca0823b7843a0009ef9221cd56221533b4ce902b265902907bc1ee4d74153044820e054533b4ce899289c415321588ce2f081514ced35e2679339527cbe252749272498aa5582cab68fa560701f838d580d82a61187fa60555ff136818557ee06661d898a62655ef262935957ac2d22ad8c11238cc9223898ea135539f4e6939e1fe939549bc77249b4c772298c75543d50e557526357b95ea498985957cd53a49e80e64e64fef3fb98321db97e157bd532561877254555eb1e287a25f04fef1e287a25ec4fbb0ca9fa531dcb3e3fb8ec63ee8c75579d6fa1fe96f5578d81a1fe982d577dde26f984ee79155db1a586bd4a4c1964a44fa33358fa1574e42a6d855cf5738cda33596a9573d83e33896b5572d5ca5a18cd659f55cb3368ce25cf55c775f856e74e54bb8eb94ea1e194b91d5c7563819f59570c02207390ce29652b76b1820670c52b34ad92b156fc4da13784e6744a04e6d84c5f32c9f26317a44956ed5ba3b3484744b884552dca8252d4bcb2f08bc9525c7ee5254d530f88d5123dcdc223d48d72ce978d21bcb2e23547931e4886d4f7c34270e53af2ab9ce94a2cab67aa4fdb25a8fd93a0d3de4a2411b0468e8137fcbc66d94c6737f8c6548cda6a4eb821248c4ceb50b876e4ea490b242857e33a55bb3b891814adc7661dd92b54ddcce24dd51832299181525cb9a2ec949556dc75600655af18d8019486c7ee1fc921956ad61e22c55a71de9cc9554c76e55455a37609d161a49d61563ce2e5d655531719ab153bc6ee1d054bf2b38de1460c95e80743531c583521c848bb22c87ea41d8daa32a91810a6c8ba0a654ab41d8daa2878b4a0d38df652a8e121d5a06e460902552dcaa211a8de152cc94a00854af3128d6152acb4a0d38df65b749e3278a3c9529ce1e1f74917) (ReplayFast.packedGroup 6 0x688cce15b8c7e3018c2e2108e025628d4e143853a2c888e615f890a70684fa70c490b24284fa7789c8a776490b77f889e76a457f6f99b1e7229bdd068db920308bba2f791aa068880a77f9e7670c80b615f480b13e963d121c0fa03b98ee80e812609c8df6143a15628a811a8df880a3a7411b63b8c9231440c700080c62f985160248909031c07a0008c92155813a030922212380c604c80ba1218cc63328c7e0ffa43e046841a37843ff3248cc631f852222f979e82583fe2b6a19a378883a106448704c863a80ba00e16d8df612185e78bb85370d09415121c13280385e63e2909a23b9c6d031c07a3568002155813a03080c613685225e5820a6ef9b9a6e19be22f18535082c20a13441176ef821a6f740c701e800204e801a031a03a61989fe4ab990215c8ede1c28115031c07a18e801a000855604e8c9203092221238d5a17884866e487063309f2a31f8c2e031883a82588bd1c1c01a33396be2f7814e14bc1a246a448763b85e637d87b61c188fa0fc852e75d821a703413b121800212a921a142863a18aa02e4ab804204e8df619d871e1f294aa8439db9121c00212a850a01e85563248d5a11f8d2a18e921a43e848633088f23019f2a31f8dda9128c2e2108a11356d68e8f793824cb4d2b01e8002142855618e84aa4868c9263b8c5233088fa7ca88ee31fa37a30b880a2a19c6d314ccce2f78b8101ec00201e88771458be6024a4067c1802a30d407b32e80791eec036833466b77f9daa79d9c3219a9e69134ddfe76a861e79c42676299d51068dbbe6e6916e6c7407b15580023248cbe0068266358848e068807a0a1871901eccbe12381a215c99023588cb632487ba01e411b30b88765b7407b8a284d27f7807a00a80460468c7e21d99b67c341a306885e51eec48e179871a71b8c521ee83f1314c92e04f426732f800232487fe18b826680ba3724ab4c378bba00d26cc2260829c4524cd6be2659905202da3a68b9c8a64d471b0e2a1c21c647bb27f9fde1ed85e1179c1263c6457366799fa13e9919155c5562f580023248c5a15c857b2ec966d15ccbd63168dd6811456f3248cce18e966e7ca45570008c92355912e2f59929045ddfe79d857a799410f043811679b96466b9411708882266b1410f6ef964669840c3155856d000c00211d800202485e62f9811665380c2043842615c880a90487b9202c80a098a41286087c1202d12e90487ca1f0a15e0aba1e515cc5d615c9865043d94e0069f06043986617581ca1eee2ee1f040c3045800220280921798be603087ba3328cb291387ea2fc8c7e34590751eec0020248931045c00220280921798be63478cbe35889b20809f0604585da0988391045e2ee0e383361ee879a7b09e6678d81166f549b3000809232f89332f9890b7c188bf6288391030c006030968d202c47a00047a779a88ce79b45e711c800115bde763489e71155cd2e34d9ee114bd9fe67e8e9d001c0066b19bbe0889e6d043c56e5e384e61554003043842200081a214b994d05dc17610841a331c967e358417705d81a1155ddfa1559e4514bc246108816e06843b7605895e60e41a344f8019046c10a28180c625540d301fa0f1030c0c214b4003046810e65380d2000986615c856e4b081a1034c11a043994e10888fa32b8cc218e912e31f8bb656c8c2e123883a0349295030cd2a34f9e75000c10e175853a108811a653811e07784da4b083b612280c201f810a21387a6000452f79b8d2e7b643b74b0848e31e8a165279a9a74b9d1275c9d76754885a02b822a87f41df108801a061a44618e996e661807e1238dd691095b1046c10e1088cba32f8cb6046801a887a44600a996e661a09e3808c526aa848e3719f0e042411b043842283c807e31c848d043c10e190862a077410f043811a077d5c6619411b046859e189801a043863a07795de253996a38783b66ec852e239995212083f22d281e60ec802230d452f28381e60fc99510edcd2a5a3985a63598aa268897e62489b270241df043811a189811e07788fa2838a1690f818624c8c7a0259329077c11a04383b60fc912e047862618e859e07981de0ee83b214b8cae179912e18e817e2d29dc23018a2a3808e9d179d12e56c452f2d2863a2e381860bf809601f9f962029fb668a9eca7389ea281b8b521069edd0edc11a043859e14e84820ed852e23188fe11f9a9a74b9d720c39d7914be1be75b9d7e75d8d2a49843b744b82fe3ce411b189801a046894e179921a043863a14b88be12188e624283f22d283b630dcb223808c0732b8cc27ca8c7e2fed60e30b494f0178bfa646490b32b921a56c48bf0438626006811a5779bb234a968e11f90f914bc6260069952046c626043811a23e84874aa852e2c588bd046c90a0fc810e189863a242848617983b61ed8b4a0e5921a0dc9076812847e19c88920469d6681b894e330816605f9f2a31f8dfa013494f41da04a737921a2e3998a1068bba3849c862c5894e7ed9e0e7769eda64e9c45)) (q (ReplayFast.packedGroup 6 0x5af830a15f855610996627dc9f59005c0060598002005810603e847609c84220a18c8601b8cca1c6406f09c84220a18c866a488b21c69a02585a0e9005c3fa0018166031800212380163449c3e26f9d9e64f40170fe8166123809210780c60018002321801624d82623418ba201b8cca19e406f0088c860c285b62808dda36a8bf2317401714e83fa059848e02480c600182020008c8601e88c626f8cca23c8142341801a18ea0028018bf600a802e19d806e00584e630d9dfa78e830e6ad407b0fe8166123841e03180060008c8601ea0222b68d0616da44a36a8bf101ec16610780c60008c862808d020458166000841e32199d22ec98d9001c16600080063a580c601e9c3e0298c863428ba6356810e02e84761088c9e04c83fd01ec0a600080c60018d120598d5a4ad8476108807a3329f5e1eea02d01ec16602980c635692b600080063a58c863428c1a01e84761088d1224a906a247830a285a43e136884e3788e0202d93d618099fa67788e102dd79602d820a5929b9a6e18dfe6f840a700080c632180063428c1a3078ba63a5891e059a03a6198cf2047809212380ba01f909a0428ada032400705980c60008d5a02985be03d842211d8c86001893684b8d0628488f23028ada91240f702980c60598002321811e03d8cc6332a12e04080ba01f848a14b9222045810a5e78c1e2b6905a866411748898d9040c00203180a603d8cca84b85323318d5a0598c86123a1da3028c7a3778dce34181e60fc830275d8f9224c40f7029811e00085be0318166321801a02481de33088fe23e80f601f848a82f852e2b6888a30785a503dc5be1238c0a44f961e34140a70318d5a059800232180a64ad807a03d8cc6332888690f8a0e340857a6a740f705980c635680a601e92b60008c86006863a1228476108857264085ba0458cc2239866a2e98d023068a1204080f62b68de23808b221439589045c1660318d5a4ad800201e8476006848a6e48c860c2a43e28587062e68be278a883e040860e2a88eba6ef83f209940a70318d5a059800232180920a984da3318cca148856612280a690f8a0e2858d02213888204585a634d9dfe70c9e6a7878bfe1298bc222b45a74889a9d045de127129e423b68115029c0c60598d5a02482a6332856601f848a3318002321812214b8c7e0298ada3788daa106905a3078889029c07e14e8c8604298da52780a63409fb65964567123a0ba15342a702480c63568166000801a18e82a6122807e15988fa178830a046a05a061a0322ee8bde6f29f96213a10e72185a61839e6a5b09e79169d6961819709159c002031816635682a601f848a18e853a048852e15988fe7ca8c1e3409c0a1698ada86645a704280a6596a40225d988d159c30a412a0590a9c41e15388fa0c2416705984aa0a98636097824a006847265442a7000816603185a6344894270f8d9641a8e9612a901614a8cca11f9cd60a988be35696327bf8dae1c586b215980ae4f5902e59642a73568fb261a416700080c632181663428c1a3078d123a582a614a86363328d5a11f90fa168cd1622f42a70a98645059c0c6000862a18985921688d5a00681660fe847e11c90fa5b4894e0fc8b4a22fa4520cd8a822a88de23458e02214466b59b98d90fec0c618e80023218bd6302966e56c4167031862618a8d5a00085a2120847e0fe866a04895d20fca452059817e419466b3219b722e38bde3418f9a4498949187cea62408309178c30a30c8a1501bde72712811201b9c49005c01658e9ac514bc52e34f8d3279c45b70088a0231f93b514bde6e34d9ed5134d85e57e44b34ad916615388fa913a04a0dc90750fec8fa9138be20c242a73678b8d050db9a6f89a620c39bd9045ddde0509ecd01ec11626c807902dc4d26ef406f7849ece7a99ce60fe80b690787e601b82a68b043b36e49b7a12c91aa2028bbe5a49c31005ddfe6ef9e720059ac5031ccbe03140d36f69e0a775861e7b340c703180023528c9e034800232180c614b8be60249d92009802a00c809a0e498da0e383b245840d343284220478242034457f1e99bbd155deba6f588ce7ad452f3528d4212340c732f80c643280c60008d463529d92024809a0a488bd031c002351812203144b314b9b91121d9c66689a3222799350d1c2fa0d1425b0cd9389068c4de78e41231fb87f252c40c732f801a0008d42352848e32180c60688cbe0068cb6108996e6618c7e096807e32f8cba816a0f27c3812a048843b3808b21031ccb60318001045c1166c7425b09a913d068e03a04ec9fe4ab990215c9c6d031cc8633e98d901edc320839e6d016cc9210e40030008876031807a000855604e80c2123810603e81a23318cca5af8822121825209684b2016986512cc4da14e84b207485b60729c0a49896662579eb9121c4da19a8ede61984b2178a4121f041a3000855604e8c9212380c606882520908719068c07a18e801a000855604e8c920309222031848e03e80ee121990215c9b92) (ReplayFast.packedGroup 3 0x344852e488848e024829224f81c6073861e1f28cca10985166bf9ff27dc96be155908a1e6406f03181660fe801614b8a5648880060008c8601b810603e8476029807a3308c7e6368c1e05c8cca006852e14e848610885720ec85ba3768e0236a8aa656295d67fd8fbd029c5be090842101ec0c6000816600183fa005852e295806e0419a9222c847603e80ee14e9222121807a09a816e0078bda0469fe21f085d101ed6be488842215f85ba15587d67fc82be58b406f14b9222321841e12380920a485ce07081b607481ca3418c1e5e7918e804806e3328902801a2c501bd222))))) (ReplayFast.packedGroup 0 0x1ed06a))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,16385349602364),(1,15418439311420),(2,14317174956040),(3,8142874722520726),(4,32274994855),(5,15421263662140),(6,88108),(7,7331704637039246),(8,105667),(22,15283955259563),(23,55399466),(25,7189729393057837),(26,3523665805986317),(27,15418441681980),(28,44911148),(29,8049860569109),(30,78036224869421669532769553773563964),(32,28493292681),(36,84621),(40,43330093),(47,21246061193),(48,8389848754872892),(49,16591508032572),(52,561868901121943341596964908),(55,1755833661215256374837),(58,9293627272469001),(60,3627732807755309705),(67,3753621665379022865),(72,54625934),(75,62738063),(77,8811376985850509),(78,889431352826805468821549),(79,27702433451),(84,7226434788877),(85,100027),(86,64317074),(89,15418442206268),(93,1894184178628864057916),(96,27563743892),(104,1811173612167564122661),(105,17209718551703),(106,4475091802676767),(108,6838846402404996),(110,7296516234747524),(111,63292109),(117,6837815472627332),(118,16383070518923),(120,7296517979840132),(123,2217327442460668109328),(125,14179607584911),(126,49903274),(140,7572182309449),(143,4902630614198654984),(150,97947),(166,4348802641728185489),(167,3754079064902932613),(172,55407795),(173,3419216088935441),(174,1792546166805637958788),(176,28493818500),(178,1750392833345878064),(191,13357121612429),(193,37587527688),(194,16524812327084),(195,3699591022661129),(196,9857678887364616),(198,211791),(199,1173121463805031438),(200,1626381143147302636052),(201,24202298039885),(207,4312067886172422284),(209,21516592782),(210,11016496292491),(212,8812748686325418),(231,1016014860589587770385),(232,1750392832935080982),(233,19662099985422),(234,4510297602473410714),(235,1043558275920834343441),(237,4042487003575786048),(243,11016497343630),(244,25543392918),(245,25543392910),(246,7507628108358278),(247,13078081645710),(250,32405536401),(254,16041752218684),(256,24997821983),(257,32237716022),(260,1173121465285885465),(261,1135511821040401456898184),(262,32944803010),(263,30782082184),(264,12942928595084),(266,33618510549),(268,4902736579635454472),(269,174873),(270,16866123289754),(271,219929),(275,8139638313653380),(295,4087720769235988),(296,548644650502071791147540),(298,46487183),(299,19662509981206),(300,581382051867293300987820049),(304,2217723762399196831386),(308,7895482993009233),(321,8811376984801933),(326,8177645703238280),(327,25415998635),(329,25685222059),(331,8177093254898236),(333,8812748686325397),(336,4186037186293948975),(339,3753621665647458321),(347,4331563746010945707),(348,3807664864129742893),(351,1921998832549043140656),(352,8456221551787535),(355,59093152),(357,211839),(358,4087236653235737),(360,595927015071191663049250952),(369,19731230259248),(377,8812748686325388),(389,1443723641817145870),(390,5174608563396165137),(392,41755271),(398,124604),(399,3418735600738828),(404,55941320),(405,19735533101081),(406,4087720776577558),(407,4087720776580633),(408,16593392080073),(409,59093137),(415,25011510439),(427,25006255249),(429,21311373730854),(430,605361878162926736074367023),(432,10915891057019926),(434,19662509981209),(435,13839362495620),(436,64317077),(438,12805218009151),(439,11052161512006698),(440,109243),(444,19661164658193),(447,49632923),(450,7825388855981739),(451,32936921749),(454,8246085460770956),(463,2290928897293041177),(464,48850581),(465,24202299085329),(467,220001),(468,14537822081400337),(469,16793102802605),(484,2201912505165179423),(486,25010191423),(499,29046954149),(504,2038869295147262478),(511,63285948),(512,12805221465745),(513,11406619797654020),(515,4475092473757201),(516,2254834305346574851216),(517,14320680929416),(518,15696548434117),(519,14595962014349),(521,577218746335069132842006),(522,27836909713),(529,8388202029718660),(532,8811376986659482),(537,14818128023269896),(538,3981272690733585),(539,3849033867375173473353),(540,9893142582298644),(548,15970888681608),(556,109252),(558,123605),(559,15418434592908),(560,16108059989642),(565,521768674109606529341637291542),(566,22825623914508),(573,65660594),(580,11759150178277958),(581,2996110820121608),(582,11759150178276366),(584,11759150042745870),(585,2272956331818947024534),(590,17207704499343),(593,16383207118022),(594,14321487285390),(595,3807664451812882477),(596,16383207115918),(597,16383071587470),(628,59088529),(631,32271074880),(632,8142460926920849),(633,4472889954560543),(634,2236387737540340319808),(639,27291900075),(653,23380216818244),(654,11969020535539732),(655,11970670340647444),(656,4403972907420982416),(657,105004),(658,7931148401459853),(659,55650951),(660,32805038221),(661,62971958),(662,32263462030),(663,14502294250099780),(665,5156593958729039374),(666,14645441341439505),(667,6020684891277516305),(671,16386434642598),(682,33080847042),(686,11978432912009),(690,2995972839059976),(695,8811376984795789),(697,558052327428067541920785),(698,30115936845),(702,295536007888346133676176406),(704,17281662946454),(711,33738008716),(724,15721588245),(725,2092913033848825864),(726,59093200),(727,32805857940),(728,59089056),(729,30255718560),(730,4294053624691587119),(731,3417152627159572),(732,38401764895),(733,3100493278360084),(734,22279223282185),(735,5066204208534424598),(736,125115),(737,2995972839059985),(738,276136600307031751799606276),(739,32272914604),(741,7710694214153),(754,11406963394220548),(755,15420595673160),(756,16518892560433),(758,55408800),(762,16864779537037),(763,32928516749),(764,28507736741),(766,8672155090931366),(771,8213862748890262),(772,11970669802986004),(782,3718013844408799247),(784,48347796040),(785,213845),(787,8495335842603183),(793,31599469755),(794,2291915846417923609),(797,576978741138354081641489),(799,33213237442),(805,16455554409626),(806,215833),(807,32123213455),(808,17273598334602),(809,51207214),(823,7259954780364352),(825,181017),(826,6555167814352408),(828,3392911073898690607),(835,8600685085300936),(836,32275012782),(838,4313690357723651208),(841,8706994520818842),(846,13082109488277),(851,4511848054394542251),(852,28630131333),(854,32271048720),(858,43321389),(860,215863),(861,33737500306),(862,8671947848776370),(866,13770093269057),(867,25579375061043),(868,63292099),(869,32677945006),(872,63810236),(875,15695473642133),(877,2995146326294041),(878,6204153852401709),(897,64059547),(904,13449173917031486),(910,674479280154202090513),(911,221983),(912,16592452526734),(913,9856644067895313),(914,7154040715702963204),(915,26197918232),(916,2291809881515897361),(917,4331348918165078577),(918,4510227163802058394),(919,221977),(920,63530647),(921,22620525571080),(922,32543984834),(923,22896629035088),(924,207625),(925,15695472822345),(926,25144677932),(927,199439),(928,7894104549655103),(931,217873),(932,221969),(934,201493),(935,8811376985584781),(936,7328126363509257),(940,16589230019214),(941,13150430249617),(944,63292049),(948,1172955806864139891208),(949,19251257945105),(952,217935),(953,25011509419),(954,6677217972756),(955,1626381706659359901716),(956,1921962380784468040842),(957,3681984076846471689),(958,63292105),(959,25550480538),(960,33081634993),(961,33611420826),(962,10919471987846678),(963,7444104811786046486),(964,7444104398663094806),(965,211767),(967,5438644695569),(968,23380213668425),(969,213819),(970,577218187818277337052182),(971,6626366317419021),(972,8670227180915862),(973,213813),(974,25274957460),(975,4088064368194068),(977,14112766109829),(979,17208109275802),(980,3176526495916247572),(981,16593392079502),(983,7189451021032068),(985,12798751177261),(991,14593804022930),(992,16868679733954),(993,201541),(995,16524141238317),(996,4042416641282449937),(998,64067260),(999,217929),(1000,11760322838567438),(1002,213837),(1003,217933),(1005,1172956300338697876497),(1006,2649308844859670951455),(1008,28600345600025),(1012,32812420824),(1014,1425851497190273553),(1016,4512094345007543434),(1017,7732335187937758230),(1018,7588219999861902358),(1019,14043757706783),(1020,7444245754626742810),(1021,1053485761607209354274),(1022,4472546355854873),(1023,201589),(1024,7081983121665035268),(1028,17209721459866),(1030,4367909200101213356),(1032,10071464107322385),(1033,8601510926979756),(1034,8458294943588881),(1038,11793097599259660),(1039,6885977045511994415),(1040,3392910383212689425),(1041,1984826306456751172),(1043,3754291962946331273),(1044,64320691),(1045,16590439289540),(1047,8811376985606810),(1048,32798484620),(1049,13352958760068),(1050,32275024558),(1051,59091664),(1052,1533938089839831048),(1053,109204),(1054,7984500744212),(1055,1173121463803455496),(1057,59089097),(1065,32263430228),(1066,2253571004612508670500),(1068,28370107059),(1070,1755617211218636332589),(1075,32397664910),(1076,1425428596998037023),(1077,59093151),(1078,115359),(1085,32263406104),(1089,12940642691217),(1090,14680278366460442),(1092,3428939870648695853),(1094,13421534020126),(1095,16662522611887),(1097,64082119),(1098,16105367230093),(1099,62496963),(1103,3392911073634973741),(1104,14388450632333),(1105,6626779440693293),(1106,3753621669412905005),(1107,5588619562386745881),(1108,14112767423633),(1109,2253679091545940451364),(1110,123436),(1111,16589229743775),(1112,4349895001157473414),(1114,3176525659607685669),(1116,4401717390165993517),(1120,22962928652814),(1121,3212767088534905901),(1122,4403371605406804516),(1124,4402949392941738532),(1126,2253715536025596480021),(1127,2253895473235128244773),(1128,30115938388),(1129,1153994592288789119654437),(1137,14931489787012),(1142,19251259519505),(1143,32399263377),(1144,1750110943766127118),(1148,2236387737540340319840),(1149,15969948371080),(1153,28507678796),(1154,59089055),(1155,1587450633568918536),(1156,32267878996),(1157,7469957601329694),(1158,62490254),(1159,3824198903642782804),(1160,32271074928),(1164,6203463699599377),(1172,63292111),(1176,16517680390207),(1179,1718398549105181473808),(1183,25144679071),(1186,2994939356787737),(1187,896327513966534466572),(1188,7259954758820367),(1190,24202298038801),(1191,8530729063515761),(1192,58820209),(1193,6306738045992473),(1194,2217904611379554885774),(1195,25010198699),(1196,6556269741899280),(1197,3392909146262108177),(1198,28491950096),(1199,1125836124555338112129169),(1200,15418840653967),(1207,4331386997105070224),(1211,16655661743758),(1213,6238580965450381),(1215,7930736219359372),(1219,2291915847760100889),(1230,8458294955917905),(1232,8626020652695065),(1237,4006598337808128171),(1241,16589230005905),(1242,7895474917122637),(1244,2310066203854308979853),(1245,11760318273576465),(1246,4902700982944932366),(1255,3826243861036153880),(1259,1750392628251469832),(1260,14252498304657),(1262,46489132),(1263,95861),(1264,28600344550989),(1265,28667450528276),(1266,11974251675160),(1267,11267735181880880),(1268,4331879991168568986),(1270,15408354591256),(1271,7825387244313772),(1274,7259942006301199),(1275,8456215227281425),(1303,32400839364),(1315,25144148116),(1316,64082071),(1317,32397680287),(1318,12805209621055),(1320,2226567281819565497482),(1321,11267741357209648),(1323,16593398374576),(1325,64048791),(1326,11978412424756),(1327,33081643221),(1339,25685223061),(1343,8672155628318914),(1347,3681492457037790750),(1364,1173051026341377049),(1378,8811376980613291),(1379,16507732263476),(1380,1921997418912634147348),(1381,17209718564506),(1382,15282882819221),(1383,24202297252425),(1384,4402210521131023413),(1385,2291114748952090),(1386,32402411652),(1387,46473772),(1388,32542151362),(1389,49641004),(1390,19733113246222),(1391,6625665134909995),(1392,26218151569),(1394,8458428900761140),(1395,8458428900761152),(1398,2861375151288637205525),(1400,4330647013131848256),(1401,7191367228096564),(1402,11970669398223385),(1403,2069715347879191941648),(1404,3681985047376706569),(1405,7189454645172868),(1407,7187526471714861),(1408,4042698398648797760),(1409,12939970024069),(1410,19252875902489),(1412,22967089928777),(1413,28494867076),(1414,16383207118025),(1416,33753256152),(1417,19670831480345),(1418,1071499419523797518348),(1421,59087505),(1424,15490524221581),(1427,2310066203854308983437),(1428,6836784679425156),(1429,2272848033494997996676),(1431,1921854364693687203893),(1434,38083116),(1435,4367944799883477187),(1436,8672221657140374),(1455,16522792722508),(1459,4123796354116105),(1497,295191730671680670038128401544),(1503,25681281172),(1505,11759150042456590),(1509,561830919239092720423163918),(1511,28639302790),(1513,15408354591284),(1514,13352957452941),(1545,7887905024144943),(1560,8460701219248299),(1561,32271064110),(1573,4440177489264348339),(1590,16111287502012),(1594,8811376984807051),(1595,48846477),(1600,7859057902819373),(1603,7858232463802413),(1607,12805221734029),(1611,6555167814090295),(1616,6548699725979167),(1620,3392699554543466541),(1623,2217796524987409046152),(1626,1755833386554246068269),(1627,7859057904404525),(1633,3807664864941340717),(1636,3212344186721561108),(1644,2263949343670035104397),(1650,12803062398519),(1658,4024542159108594213),(1664,23261688977),(1665,2309849326418641061936),(1667,4024542159935938605),(1669,15414813334153),(1689,4087239075467788),(1693,32812945624),(1700,27432946313),(1703,8249116917346498),(1706,33749059778),(1708,19662099985433),(1718,13351212358278),(1727,27432946308),(1729,25274957452),(1732,1811173899147758827570),(1736,1921636923615767436297),(1737,3947878652857862),(1754,51726893),(1756,16454610150060),(1758,6626779440683053),(1768,1755653235342194531885),(1772,3753621256284446765),(1773,4401504215877573157),(1778,4185967233640484909),(1797,8596278272615957),(1819,29851489467),(1825,8597929985124405),(1866,13449173369910831),(1878,12874072276625),(1881,23932512403),(1890,2253679302109797833253),(1891,4041781529419995691),(1895,32265819813),(1902,25140471953),(1926,3068228997557279244),(1930,64604888),(1931,48850587),(1932,8812203230206099),(1959,925084433365427602113440783),(1983,63530645),(1984,49102996),(1987,33081647817),(1988,19662508932634),(1990,5047133655674399752),(1992,5588619768545176086),(1993,32541082797),(1994,32541088450),(1995,32272884365),(1996,8178677569393288),(1997,25543124622),(1998,14536653850295825),(1999,4511425012463392410),(2000,147225),(2001,19734307548168),(2002,23261685900),(2003,59087561),(2005,17205419663021),(2008,59088585),(2011,181077),(2012,26078940292),(2013,1182531921756224436377133),(2014,115345),(2016,16589229743758),(2017,21516594318),(2018,15489719176334),(2019,115360),(2020,8177645567419016),(2021,8528662098696336),(2023,25010198159),(2024,59091616),(2026,33611404939),(2027,3501102327386410116),(2030,4439684908055106198),(2031,63530651),(2032,16518074654778),(2033,211743),(2036,25011509413),(2037,1071499419523528271884),(2038,12004203831792708),(2039,27295045803),(2040,8459533264451244),(2041,32677927084),(2042,14112767685777),(2044,6838707347852420),(2045,64317079),(2046,24202299088921),(2047,19662106279450),(2051,25009673866),(2054,30646815373),(2056,54366865),(2057,15283962608282),(2058,17205419931314),(2059,23399061130),(2060,28507736708),(2061,59089095),(2062,45700749),(2063,115408),(2064,19253279076872),(2065,16798482269372),(2066,55675533),(2069,23450402700825),(2072,32930355365),(2075,31599469722),(2077,32928516757),(2078,44911243),(2079,47270111824),(2082,23376050819604),(2083,16589230792334),(2085,13763931607686),(2086,23130361487),(2087,2309849608442834131588),(2090,9857682921239062),(2091,12944407090330),(2093,171807),(2103,3393298652824410762),(2104,23380216818196),(2105,19253279076884),(2106,23261685905),(2107,4087238659157012),(2108,16580758279300),(2109,7894100523116048),(2110,14678216110543884),(2111,25005949503),(2112,15696548432533),(2114,4475088971510292),(2115,55650955),(2116,8458432946422353),(2118,1755652461492973095444),(2120,21220045335),(2121,13081982624922),(2125,25543392915),(2126,49378483),(2127,10915891057026070),(2130,185125),(2132,7259957204163206),(2134,26078945929),(2136,15489718126728),(2138,27702433418),(2140,11759356201950734),(2142,8671741968485551),(2145,6677218499084),(2146,25282029708),(2151,30255718093),(2153,1755833598076016681005),(2154,8811376984801941),(2155,16522659831949),(2157,16592452820682),(2160,49102988),(2162,109251),(2169,25145466541),(2170,15350128272557),(2171,58553407),(2172,14538715573272081),(2173,7472843820673088),(2176,15349725357223),(2177,19662107328025),(2178,7859057902829613),(2181,4024542159130632237),(2184,65635999),(2188,4087238671737356),(2191,32808217284),(2192,64072388),(2193,16589230019247),(2194,7516303142908367898),(2195,2254040297070268808252),(2197,14663325914246),(2201,30248098449),(2202,16520101845141),(2206,28507736725),(2208,8458418553920064),(2209,7046783062809140),(2210,2199384611858842474150),(2214,28497488530),(2215,16108059989647),(2216,1755616225094547553809),(2217,6132957785692806),(2218,297648173314057422785008925744),(2219,28507738309),(2222,15418152484383),(2223,12942525941905),(2226,10105484690102798),(2228,738988346639628114956),(2229,5984762471740103185),(2234,14959691087254596),(2235,49096844),(2236,25144141964),(2237,27432154773),(2238,2309849608439075244077),(2239,16383207115931),(2242,7261743902663192),(2243,14595411746953),(2246,10103418794548232),(2249,984044739314453565479044),(2250,6130748004005407),(2251,5911824375046506504),(2252,16589228957329),(2253,45432971),(2254,11965929635352),(2255,7048711098106429),(2256,19662508932622),(2257,8458432382542400),(2258,15902170780814),(2259,4088064373964313),(2260,32366428212),(2262,28325467693081),(2263,32237715510),(2264,4903334301642531342),(2267,16383072373901),(2272,3808369376994810405),(2273,4902735617156455436),(2274,3428937933191396881),(2275,25144141969),(2279,19662099984910),(2280,16589363972232),(2281,64072340),(2282,27540095028),(2284,32237716020),(2285,108211),(2286,28501166741),(2287,55674517),(2288,4088064381053465),(2291,11299691618123281),(2292,13449173914914366),(2293,4510227163797599375),(2294,64854715),(2296,16512027230736),(2297,55941833),(2298,9857682921242137),(2299,13456871170567230),(2300,33753516226),(2301,16937801068745),(2305,44911236),(2307,7442766772962079761),(2308,45432465),(2309,17273598859435),(2310,4402420664750877220),(2312,16174627780250),(2321,14044990873741),(2322,8178677567555720),(2323,2217796524988496421000),(2324,25543126158),(2325,21380014734),(2327,19662106279438),(2329,20080193718788)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27363,get4 s27363 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27363 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xff943280f8ad606f89b6435939250e819a511944a33597863f18e3e299875a04643ff0cf872a10c875a10090da1848e2a51d93aa50b8cea0ff44330cf872a1d6875e100801a18181be43694724e9926250a83ff066832a0c743538f387dd0cfdf4e0d483fe0cf84021d69f8e0dd907610c80e611082ea21a98425ed96fe60d96267d082a5110cac2549953654a8b3620c8a1a53c82ee36f8b7e810443354797ae6078e5260344032d089b622aa19e2d88a720d8a0250ffc352436a03e2b589b6163837638a83fe38a872a1d69076100886a5fb974236d98bd100c61254682ba54043ff2b5858e0dd9f4e553875a41d97d65c88db662243fb55297d20eec32a55443b70ba877a38e43530cf9f4e80f8ad606f895a26d858e0dd835260695323c7983d0d4c75a49883520ed95850d4c72a1d7907600686060ee83fa0d497ea5cf8db662e435306683020d443fb5c783c76218db65f443bb552957653980e60b4907d0edd8923c798c50ece0fe04b43533a193790cfd20a435833629c8b42239a0250c0e1f23879f390aec2ee1d98e390a9cab67c641df0cd81de915426b0ca95a5099e14a30f425337a86e9093d90a13b998d082cd0285e41df0e082fa02041c3260843106dc99a2699809068dbfe6c3821e7a541771e8879e531416f7059d6a1a99d0d059d5ce33741532ac832a3ed41435078796503412f040992e5e0412b4cd80b702d9271040c402040411b507810f1e89391040d9ca53c40f71e2926d034c78a54340cf26980e600286466b440cb50194e658996ed031d2864c680c34ba8db64ae40b71e89301014c21a0899a4d001c2226c64003031800211980f631c80c20008006115812e35880ce1148ba23478cba32f87fe006a09a6619bca65b8422034811e093a2a6812a0f207c810203283367e58052023892e3108bc22c890323808f863ff9c8602d8bca3639b1103dc00211980f600080c200180ce1148c2630a8ba62e8846a04b8456046810e80e811e854a2a68db82fe0cd979e2e38386812817a0ee995e029894619c8b160d4410f00080063568422043a09a33285a1046cd5a03384522e887ca4b087be0f1904280ea0ae7bf9f0103dc002030800603384522e884567cb842203d9f9e37d85e503dc0c200187ca0f09b05030c00211980f6000844600185ae115842204780c283c8cb632a803263640c3001800216b8456108811e172846a03080f611180ce488979e812995e224811a006863a45281027ca933a623411b3318141045d96e81b40f7000800616b80f6090845a10840f7000800617281d200885ae033846a11580c2108824e0918d6205d816e0f6801a812914a224806d029c1627dc83720ae4007000846600140630d08721001c00211780020458cb632a800632e8cbe03da4466368c2230a8c7e1ffa04a02480a680e8c720068d1e0408b6a0349bca661996e0328d6231080622f08b965d9903204a8f9a3e188c235f8dda2018f562a98b2e59e93e60b9865903dc002117811632f801a00080a611580f5045c11600180021178151029c00211780a5040c0d26f2885e03240a700084660008446046800605980a6358921a32d8cba32a88ba0409a9e29e8ada8ab9765029c1660008446351812202941670468006054c4b2356414332c98d904ec1ee4df4117000846e118800631e8d5a04592b5046c46a00040d30349ac5045c54e041c8fa28541031068f9903ecdbe37a879103dc13a108400700180c7117800102dde7a4679de5001c00603d90ce02da03a000844663b8caa1068b8102dc00200180b611a8d6203d827a031801a115913d03dc0c6006800602d800211a8d6227589ee11590ce6de813e000801a115990215c9b7a32d9c6e016958a1119aa903bc3b6261896260340d36ad84de6a840cb77581a279a40c732f800502dc00600090ce30880a73218cb663640135789849001c0020048a5a029800680e8b6a6194007000801229680a66198b6a32480c602d84ca80b8b8e37d802a0108e12056a4068808005031c0020048a5a029986611a80c2031a4121f240c70319c32713855e71040c70319e761609e65031c5621569ec1029cc86308906a3658bb5004c0021108446029801a004921a02d80920318c923238c8a65b99860059ad9031c00211180a600480b6486841a52d8b821ab98ee1f085dd02dd21a18e9f2a1158422324856e10695b22f880b63e68466255829247d8a01004c0021118c8618e80122e6966d004c0021118c8634180a60048456108863a006841a2ed8f9a02d894a09e913d02dca7a2a69e29029c16e0008446029842232485b2486841a331a045029c456000407b25a899660e406f844988e62b895e63040170ce8b21001c422332801a15c8d4d000c00232180c605980060fe801601b8d12342a022307807a11d80a633288aa4ec801a618894a2ae9b79029d8663218d0a14b9a925af8b8e13680a609482420cf8421029c52e33ca03a15f80d25e585527849b9a0549e0d) (ReplayFast.packedGroup 6 0x1359006379879e165854a3348e2236f917d152d0c62af929a4078e9200887ea00c87f200f921a198818a04291be03987fa8d89abe1529b0120ac6262af861e38b90c632e91c24a690067f196260559195189c61e00890fe4948e4e443461f18790f643f461f21c8ad643587ea0088872187a16218990c646f80e644882ea1fa802285891be2b091d605591967d19625189c62621c861e20a8e2a43c482b1fa8022858911a20a8e2a47b482b0ba80222d187f22888e2a3b58eaa7f186ca71b91b9189d0ea1fa802221c861e85891ea03991d220a86263298bd27e383e680f913625681961e086b9189e03e18990a600889b647f87ea85891ea03980b61fe9ae21f69acd215c8566bc461f2b5802200c803e04289c231e861d21dc2d20c148734a8922120acbae2ec8ba62e6882a02d89ea20a80b62eb8bb22e98b9a47c887220a8b9a02d8bae2ec929d20ac01a2eb8b9a333882a23ea03e27781564a8886a46b482b2eb8b9a333a1ca20aa3be22f487338b922921ac732000483f02d838920cc7da000475f1d7801920ac0221fa87f24bf48230ec95a1204c02226e8cfe44b480b7699dbe1a59c81048c02229689ba048456b7889e0215a9c35201d7ba5eb87fa5ec47e374e95be75447d71f594c25a8878a5a647d71f5878265047d7546878654147230f887211eec33644147a727ea3a11e4c2ee82a472335481b10f6c6220f6471713c9e210bec2fa22547073cb9e1a65443570d584ba82b46eb1fa882a0084553154933a4d195ee4df455340a85511aee31a8e746b35f697ce3c897f1154c552623898e62b42cf0668fa10b1c2ce0b18e491abcd7e160467b1eca2a119ac31a4dd46372cf8fba881461f1fb87ea22245e710d8e45158cada15845e35a793120659511177cb2a2c99205172ccb27c98c7e8fd45777889e8615d9c3516dc09e6bf45b38ed989516bcab628f45a7774868e7a645a380ea2ed160d59e7db8f2115fcc96346457b389970d15bd15e5bf456725f983d158cdc67ee42fb0a188890a6c9d61588a9e0be8299158c1ce0d294a1157cdbe1ea903d156cb4e5af8e2660c455738997c5104c632104411b2598119134c96a11641673478165007c12200740f725780f501bc4d201b45530808f91005ca2a005454f2b689e114bcdee23d424309c8242048816a05783e259445170488ef1143e4161ae44cb2a58d2512cdbb642a40df1cb80dd129c81229041d707980220754487389953511ace2651244671f09e7d0a7c9fa18c829e8c9445325f982110ccc2235841771dc81750a7c9fa0a7441333f92be4d943fb0f887be0f5433f1fda44909acaae87d4153111848d04bc9a22659809046c60e053819a22982361f88e862b8a40d040c5c61bc40f71fe8b2e10c40b72b5866602d40d322988322578f0e29740b72b580d27e390d61d6875e0dd837a006907602d80f651293365c3984e05382d21f0812e6cf40f77e3837641d875a2b590d603d80c649740f77e3837641d875e006837a1d68ad6435872a053860603da0fe1f09b3e04093aa50b826a506410383f82d253a84125bc40f751f957a0ee97f902ddf8e0dd90761d68ad643580d204092ba03d924249c92ce4c080b611440f741d92ba04680f638a831d03dd0764aea03e3be89ce1f0a2ae03d923648b923e279923903dc0f62cb8a1a2ad833e0b481521fe9ced0cfcb3a49992da4b492ca4b1a1220ca88a620c8dea36f8af90c7c33e496415349d8db64c141031d7801a7e3837a0dd83621d68ad643580d20468b4205383fa0548d1e04087c26489b3e3839fe681b9bfa19c8cce6f48be22d49bed054c14e41da03e04087c26cf84663be89ce0c7815250f952a60497ba5dd8ac21cf41530b49392507943250e815250344675c2846361282d2511431f4fd94d25bd831e5bf43fb1d7801a034814e7e3837641d837a1d68ad6435a03e1ca860683f87c26cf8e2a1188466295846a1f78f7611b8e8e08f83f911bd3a6279942911ad71e53983b6501446705386063579bc1118c95a3be89c211884661f782d23da93a67ce9471119d4e603296ee5cf832a3b18dea442446351e957610497f5116c19a7ce8e86053a385110cac2399a32d100cac2100431f03988320668fda24597b9034cad6046872a80f8442435875a1d79436492946a4e69422034801a38a832a1819466273945a066831d110df8e2b5811a1ca90d60dd875a1d7907600692061109832557973236d97e1110c44254896fa5ec8fee114c32a4a2444380f8e2a03484523be89ce110930a49e8db64b544432ad860611082d21f78f72326a3ea57c8305114d72e5568db65f744434b597125368f1e5c9443320c9045100cb2e0b487fa21ca3e908fc0e608f43ff80d8951046d63604641bf0bb8659046c11a06f92422b590d616392720dd875a41d93024b392ba04ac32a04a928906fc11a06f83fe4968e2a49743ff2b5858e0dd90d606f811a1d690764ae833e38a80c50cfd3164b98db64a0411b7d3833e)) (q (ReplayFast.packedGroup 6 0x28bc4da81d4a231369f95284c4da7f84a0b1369fdd238c4da23849ef136a061278c4da7f4490732c801914cc53200644271098019144c512006452b14a8019148c522006417b05e8019142c50a00644b712d8019224df4a00641630588019131c4da13146471368645133c4da1334847331801912ec4ba00645cb37b8e0226c44a741b8ac602d907636a88b236884a61e1809e37c88f26bf85ca40946372248019129cbe236ca23d10ac8a2237431f055831e7de90da4a0431f0c79f7a4e1431f7de93321e2a03e10a831e4ae88f222c431f49688460e5831d10ae03e4cc925a4d7842a4db89c24d286524ae8402012442b4d7a03e2b580b624188a628286364ae8daa1298da210a85ca37c902518dc78a4968a1a2cb86364c588472e09342012463737a863506ec1ba21149bf8a285d526ec4e61379bd60249dd126cccc6172415726c97fe01289e2055985126cd85226e804a295985226f801a49f89b21b898c926ec9ba55f49e31d789bf61489e226f800127ac77e84f49e719c905269d49e31d68a5601297fe1ca9482614876619382ee6358dbe7c88f423c986de3c58f6a3cd89de13786aa0af82d241d98c9277c73a1f741031dd810126fc73a01245c71db85c612b49bb01286e2632875a00087d22e08d7e166948126cd4820b48ab65b2877626c83e28398e563ab8c9a3118f721f7872e1ce97fe0068b823328d7e30498ad26cd6ca1dd94820bb82d22ad833626e8e568398c9a3dc87de1ca872e0e189b25ff49bb5b2877652089ba5ff872e193a41200684961b78f5a35c914e36f98d526edf0252082ee0b4833626ccb8235f875a28b948284386d282ba02e332a0ee62b43ab0d0875a37d83a91c8c05e1c884e2137999d1c8d9fa13a998d008c0221c8497700897a90f6c0220f645cb00885c9078c022078429f008829d029c02202949670089a9d257c022595494b0089651251c0223e049430088d7924fc02231f44cb00884c924dc02239a49330088aa906ec02206e40f300880f1247c022419491b008979d245c0226b6490b008a1590bfc0220bf490300895b106cc02206c48ff008914123dc0226aa441b0088419238c02240648d70089fad233c0227fc48af0089f71227c0227ca48930089f25221c0222ed404f008804d21cd15676a483f05da32a54d482b8d1981660e897261448137cd81591fcc02241983d11fbdc7e1399b29061c2b2061a09e0108d751fadcb213b9b4d07bd9aa66b8b2104ec7ea07b813a25a897e62b413b04e87eb4da87ea25e89824d647eb4da935226a989907bd8c207b8996627478702d8e111c7dd6607546eb008856210644b312c9d8a76f4663383862300894fd0d2c022188834a8954627904801916cc72e0ee41571cb8001048ce2a01240cb3698155012c04a53981224369751012d4065c285b24b9804a0ba81225d4975a1e2839680f895a18980ca5c79f627d3973e5cb819a11688a68e7801a3b28ece35c8ee224695ca29587c23c2a1e5032c62604897522b5970a16c92e60ba975a1e28ac2032972e8678ae65cf40cb16c92e60ba80ca3b28c9a3b540cb5c281225d4a03e256975a1e283960329ab22e086e22b88af235f974a195c7fa7f68f21189d75a36f8a5516cc1227de9751130c2ea483404b130812201244c35d6878a04897520fb92e602d84c23318be23308bde006a23e5cb8b825d2814e5bb873289383726f544c3008975a1e281225d494060ba83ee4b9839602d86261958e022b5a03e366895a19883421c7a4222ed85b23aa9fc67ce90225cf968686784c116cc1225d48ad62d085b23b5883a5c7466300881225d494060e583ee4b982ea5d686261958daa5d28ab62868d9a380878a02d8b425bb80ca37a8eca38f908e198841a7ca9f26323972e006814e1cc9bd66888505198cc5a2958dbe8fb88d5195c02250181225d480b62e08e120329aaa3b28c9a2b58de23158ed65c7462700881225d480b6372a3f2384461f7d58019152c0b60f98f39055ce023a78ccd048d58e5c2404b7e39751011e0ea006403f37da41500cc3360f9883d008c02200f8871008c032274802100fc0224948122012804600f87ee00880328cc8ca6433818a57086ea473912247087b22ba8986195a39d048c03e475404b00f90fd011c03e00c91de46f403f00c91de00f8d8a479403f00f911600f8e2e443403f1fb802200ca332570803e38b91321ba91fa468840245d403f1fb802200ca33232990ce06295c2489913a1ba87828e792027f18aea261a35900cc02200c803e1878626152810a011804a05591e647380e61e189ba2048122489912e3298d4a1984787187854a0118156479804a47e86264688b8645d466317e87866a592c26b24157364861d012c046187802249490e5011c15643c8626187815632e854a1fa8032012804600f88b248791ee4808b8645e415738b8155152c0221fa945d055c82a1898abe18787ea2eb8046431912252588b232e8ca647291c2055929a8889196) (ReplayFast.packedGroup 6 0x3da8af67f18f161659e9e8d040e30e580b636f872a0bd802238a815603e877a08086064f38f6a3db9fc63c58c468d086be066875a062802202d85e25f988ba7e0a08e5fc97ce1ac97da1a5a089008c1d602d940207580b600894e25c1872a052804a0388121052c1d602d802253897061ca875a1d788ba5ba97461b2832a0ee8ec617b86065a092e232e97561f0972a37a84124429739048c75a0ee96e9038c0b60759706182875d008c75e02d81d65c1940200892e25b682ee1ca80e2048973a079968217e87761f78f723268ed65c68ada3dd8e8e06281ce34789c631b9056146808a03681e20c1822e08e83160a8814e05289ae2ad82d63a68fc9048c0b6075970604881d602d970650096da0bb8b3600892e21ca97561df8dbe1d696ea1d788ba18197460ae87de2868ab65c68f6a3c38ed22b68c6e3c5859620b80da22586c274a9b6a10b968218b848d077ce0e37840e307580b65b6875e03881de0f540e30de80e2077c72a07580b65c1940200892e21d696ea1d986061f78f763a38f6a16582ba5c682ee07397561ef8b3a36f8dea7e08e225ce88ba5d18cba2868ab65ca8f0e25a814e2438235038c72a07580b65c1940200892e21d696ea1d986061f78f7232682ba5c682ee073a4522a889325d18ab60c580e207742535e99705077cc7a09482066fc9bc211c845e6e281de6e7425370d9c5211c845e7079c26077cbc69198bfe09941cf02d81d60489705008c0b6075970600881235e98049008c0b6075812291583e20d189760b9940232e8022116972a5d1973a07389fa5c687fa11080da190828d073c6420a5412307580b65c197561d6812202d81d60729682073973a5d58ce207580b65c18cba5a083e21d7880276385ee74d9d4632d8bb9075c75a07581de5c081d65c388ba0ad41df09581de075970e1e88dea0ca8b321ca857e5be8e26012875e21b96fe2948f268928252228849659da2464d9a2860e882ea4fd4a530ca8ec66ac93f521bcaae44293c115fc1d68ea42b73898049095c25601281d615e42570758a524fd875e0ad83e20cd81de008845a32e97025bf96fa177896222982565bd886e3f0425711696fe0cd8b4a31b89fa5c384ca18c967620083fa1258ce20179e5a095857d132c9fa31b8d623838cb61329f0d0adc1d65c38e260ad804925fccba80c42df4a6a3510b6c97e3388a6d0adc1d64fd88ba5c08b264b396d60bb81d632d8e0e32a82b624f9f0e5bd41df5b981d78ec88ba32e875a0758e2e5bc41d70b68e2e5cc82de4ba81d6261a0225c841d70758a521d68bb65d3832a07742df075875a2ed8e2e5d397321d7860630a42db32e8e2e075875a2ed8a525bc974e5d097320ca8962077c3a20bd96e1075c75a38c804a077907624c83760b682de2a89f860758af9077ce2e1d696f207787665b841df38c804a38b81de32e9731077ce2e1d781de5d38e32012872a30a92ea116974225882c930ac72a26582c9077c5ea18185ee4ba968a0f881ca0d18976077828d2edca521dbc78a1db96f12becaa21ef83d1294c0b653894d238b94e926fc75a01849b73a89b220819bc50d3c34e38388d3056a0ad1f6c34e1eda125198c3e20e043cb30b88850d2de666f584e678d4023008837e3838a51008cd5200889fa56a402300883e20cd83820d283ca00786321d680220f8834a0f283f911bdd9a6e384e676d445b0f882990e9d55e38b95210d4c52e198433f522944638b815680f895a0c7846e2e08c2a4e9878a375833e11683a626d8a4651c86060d4445b11b8b825118dd60cf8e2e055a03e2568b420c78df630a93a61e29f4e270946651c845a7ce89063da9e321f793ee0568a650cfd44638b815680f895a11b8b820128daa51e8ad6366831e30a93a61e287da1ce89be18d94662cb83a62709472229819a7ce8e863e9823a23480da0cf43a7511846e2e08daa51e94662cb8e2e055a03e2568afa0fb8b4235f831e1d6834230a93a61e294528ab87fa88c8f220518fce3f5838e7f18fae8c388d22bc88a20e99c6e08198e111bcc2a5118a5611b80492bed4467e38e2e05543ab0f89d5a0cd8b4a297875a76e83aa2f69fea2be8bb682b4c2b5118e2e4368155309cdc23718635308c73a307c7365f049bf1ce8a45172c6d282b401b1728019136c4da26f4c1b8af8019304e3360064c0b136912900fc4da00f41871368185032c4da03243570d5801926cc9b20064c071368f5d104c4da10440cf13680cd029c0a6006405b13680591c6c4da1c647571d58019143c4da1434b8f1368b8d2fbc4da2fb47cf13687cd2fdc4da3b94bd313695892f2c4da6474bc3136a00d0c2c4da0c24bbb1369b712edc4da4d54bb3136a0192ebd48e0064ba71368ca12e6c4da90549ff13689fd2e5c4da4f7418306080192dfe38e0064b6b8bc80192bec4da89a4aeb136a33d2b9e2660064abb1369f3d2aac4da4ab4a9f1369fe52a6c4da57d4a678798019297da020064a5b87a8019290c4da3274a3f136a02d))) (q (q (ReplayFast.packedGroup 6 0x80e82be22f424703d803203494ea4ba925280f940a5d089f23c7972103dc6e61ad86b219880223b094020ba87fe32e8b8236697465ca8d7e24d8b2e1278c4a0afa2ee1759f021b08bea091827635887a63908cd25c680f65ce46e71ac86620088b4e38b94ea50287fe32e8b823668caa24d974e5cc8d7e25185823cf97220af89fa2b6883a17588991b0e2ee09e9f011afccf633b84191adc6621af46b31ad86b11afd4ea03494e11adc0223b080021cc91591acd6f20348e2e5ba466311686621ac8e2e00885ee0f883365bc97425cc8962189838a1cc88fe75d46b319880223b096ea0008732189466300883db0f89d5a2f683da0cd8b4a1899dba37d8f7e2ae82ae82b410b02e8109194c3e26c145e359d85e2194804a38a9689195c0921c846530349689178c5e25a045fb0e1838a0238a9917bc33645445e359d8e2e5a245d77c09a168bb45d341d9881171d07662d406b13b8069152cdc62fe450f13889b9086c77608644c32ad87910f6c3e20f6435756d8355033cd1e033431725a8c750c0c53a14340a705e80a508fd5ba8e740d30c080d208f878a3be8ec232e86524ae831615f93424b5431708f80d20c0878a32e8ec23be925219492ba0c588a62cba03e256857e35f859a19592d10c5d33e4d484024b6430380f895a49480d208f878a3be8cba0c08652481831615f93425c943172ad819a7ce84c23aa80e658297110c0c23e034878a0c0854a3be8cba19480e62b092520ba857e35f83163ab8c9a3118f723c897364568606277457f2b587863f4856737b8935152d2523be8cba19498725c58db616693be5f2430308f878a1349159034d15a3be8cba194a2ae80f895a2b5925208f878a3b0854a1ce8cb632a8d5e3558d4624f8de235f80d215986061f78f6a3db8302311944e5168f2251b45674ae924a1fe9245034d25208f8efa3b08b3a32e80b66899e6a7b4860638692ba49292464938ab22cb923a0bd80d1152d2364fe84d24ff423f3be8ec200c8cba02d823e48ba03e194939e8ab938e45686061ce8d5e79a423f3be8ec232e854a08f86524ae423f4568efa32e8652181854a1598ec200c8cba4819252053956208f94de3a18e8e1ce831a3dd94a6584454b1598ec200c915a15f80e6181854a171898e1fe814e08f88663a245c732e94d9152d15a3b08032159857e18180e62b0873a3b4854915fcac232e927a49982d2822926a3f78e5e1e445673be8ec200c8cba49d939654e925280f865254f895a55088a65358ab60b4856654287721cb915a2cb860605387de83e8f6d159d15a2e0814e35f9fd5152cefa3b0803232e865253d94fa2e194cd124e10e2524033152803202383e632e858e2a09f863019159110d69a06797b510cc0a26de4217035804d083cc1610c4053001800a083805269b40070858005042e096581810910bcc0e221441372b84e66d044070b492110f5da0a68140533a880510e8dcaa79586a676543474ae931e1fe9321086c78e1ea97c5083c21a0839a5d085c21626d40076c8822a00141771f5883e05d876a03194c9095c80a0959cb61a49cc5095c68e466423b095823905bc16e6649c79077ca7207742d726298150b2c33619842b72b689b10a8dffa33987910a7c6fa78b42971bb87c1099c3b21f09ef673c86a677b42570959df61a59dc5095c6a61a39eb108edcce723869273e423708d932e266815508dc996264933108bc1e21599331007c1ca00741e3078983a260932d078c9aa25e9325075c0b620a80c60758156552896e55a41d702d81e2075897255141e3267897a54f41d702d95660319839074c0b655580c660a41cf0ac9962651868e65e41231bd8bf5038c15e092816a25240c703888ba04880c610140e304880e2031802238b97a236d9419052d96665d84fa63e412303880c600880b650485b236d979a02d875e22e860a05541033708dc624d40e31d680b603880c65d840e31d680c638b9769031c75e1d683961f080c6038802238b8e32040980622e8cba5fe97e204880fa5f5840250b41230388e2e0e587c2040877a0318e326018cba5f888ba5fe872a5a885ee43482ca5fb898680897d5040c0e238b80c600882f61de872a193832a1718b7217a85ee3b18eca3b38f363c98d723b886de1b99f221ad84921378aee298842e1aa82be41d81025b18db64fc410300885d2175818a0748cd224898be36d9475031c0e21de802204889de3da9fc68d0818a3de874e3dc8c9a1ca95a62b88e2e07380c604087521d1814a4fc94767e09455073c0e2048872a38b82f61718e327f0414b2af9ffa085a041048c0e218180c70e5a3e238b925e22e875a03140e303880221de80b6048860a055875a600832a521928a22e98cd048c0e20bd80b61ca875a171980103ec6322b68c6e27e8c4e32d8caa25940e304880b61ca802238a815603e80e21d6969e4c488ba18c8cba5fc97da05297ce13283620db833a0a7414b00880b61009425048cdbe0bd877a1ca85ee4f395a6) (ReplayFast.packedGroup 6 0x336875e2118a4660a874e3848dee0ad981636ba242611a08a3f385963888dbe5de474f291982a0af8d7e36a98465c194422ad874757a8fde397a0e65de47175ef952e291982a36a98465c18d7e615944281595e91c2cd1e37d86aa1b7c7ca1b4a0291aae2ee7c0852a09d8645032c75a0d084221c8996e31980c91a7d7be1f183030c090b9006c01a384468b799868a797463f18f9df61a29dc518fc69e1a09eb118cc63e65a45fb7939aba2179e5115cdcda7a69ec62d49eb5140d9a613a9a21128c60e1828245102c5fa6f1434737d8ba50ccc6760ac432f602896a60343131f48001096c25a0e342ff849858a82b42f30bf83b1091c0564cd40eb217903240d8f8639c8b7a05380e9044c11206bc1ae655869a66541af1a1868265240ff01680fe04ac63215c84fe140998d044da1a667868e65640bb015928502cc05649740ab02e804d015c70a0158d5a02a8e2e43792fa1df811200080221d7875a83d931222e92ba4958dea36f8ab60bb882602c4113456873a09140ab0158d5a22e92424b392ba0b480564cb8b2602a8d7e16b8fde39792424b384c24bc40ab0158d5a4ae92424b382d202a40b30b48a1a2ce8dbe1e5864e0bb84a24538f2a3618d823d08f4a35c832e0cc8f363c9843e3f990821aa86de0c48e221028c8202c8c022e240ab4cb8cb632e8caa4c8893e7c38eea4c740570158b4e0c78e2a4908b4e015831e38a92ce2b590d60158b4e0c78e2a12992ba49c80aa2d380560c78e2a49c84a64ae812a4c040ab2e08d7e31a92f1015c0d232e932242f8d1e02d8b4e1c2a03e3be857e1ff8e3625689ce4c78d7e4ae834642490964c98ab23c8962a2868e7e3f38fd60c68f9e46096128cb80aa0448e1a338805640081ae0bc8f111c2d0ee1c28e2e430470b4388ad61c290d6428470b43890c2427870a12992ba1c590b636d90ad1c5d0e2430909e1c284a64ae8b8242b8d7e4c390ed1c2d0e243080d243b46f71c286f62878a462fc470b6da86f71c2808635a86f519dcb122c38a2628a86761c9470b29c8a861becc7a22546f70248b121ad875e0e346e763c99261a599111adca2a287a2991abc4ea63f463f1ab9d96140863d18cc63215c46b32c7a2ee0e38b122f446af65a84f218f44e31388715198c34a1389bc118fd96a6eb84ea6e2463364284f663f45fb79b850276d45d76dd9b521a49b5d15bc16e00844e313f84e26eb423308c87e1157c13a143430b41a8309146c51a25c899e5ce451b5c6897a5c5450f7509d7613a9d1d085ca8e2a18a2a08544c729e8a82035445b4a4956e06794c90ffcc8e3e68bde3e3439b27f870a0e643fb35784210f6cf062d6439b27f8b9a63a84c50c9c092028a2ed0b7c04200b95fd08cc23213f84f61389d060249b5508cdd3613c84ea6d6809274241db14384f676540ff81e8a3d03ecdf6565a12503dc0f64fd80fa03f96f603981da5c189a208c900e00887fe32e9702579886503fc0f65c380fe5bf8022022d45e31b89c62b6851a02287fe25f40ff08c9006165831a03d81da5c180fe17880fa0b68aee15796d508cc0f607697064fd8abe0b780f9076c0f603e820200c92525348efa5bf93f63c796f503fc0fa08080f600880fe5c18cba00c96fa5348efa4fd96f6039898e0768f1e5bf41db3be89ce33f8b5a00283fe29ea2fe04240ff03d80fe53480fa008970e45687fe5c081da20396fd076cb262ab80fa03d8cba5be8996053929a4028faa10aa246579863d03fc02203f862e06ac1aa1278c4a33e820e15241ab3668da624d911e52b40ff18b80f600887fe5c0915a25680fa0808b4e03f88be0afa10e10c907a4ef8bc103fc0f600887fe5c093f605180fe05f80f65be80fa18fa18615b95e503fc14625680f600887fe5c0a07e4018a1a5c38abe2cc80fa08096d636f82ee3c3882e32ea0f235196fa076a1865bf40fb03d802217580fa53480fe18c801e0f888fe6c140ff03d80fa53485d600883ea5c1845a0f885ee1899b065bf96fa0f6816a23f8bca25883fa35a824a45240fb03d85fa5c18396175802203e96fe275970e1ff8cba03f97025be96f68ab95e626181aa17887b27b987c61ab8b8106ac9d618c936633f8d6222d89463e640fb03d85fa5c180221ff970e5c08a1a2ab8cba5be80fa5bd832608c90063858e1a0c68f123fc839a46040fb03d85fa5c185d632e96fa258970e03e81aa17840ff31b8ada1ff8cba7e4945e03fa03117ecec2175c0f64b345672e785d5134c13228f449f1598e1103dd15a03d82462d380220008e2e3d940f700887fe0918b4e03d834232e8b823668a2282b85fa0fc87da28fa03a84388bd091c0f600882465d592e212794e21e2915a21a96ea1ff834237d8cba2e097465ca8d7e36684d20538936288973a88c8cf68f58f565c645d72ea8935127d15a12780f6091802200087325ba87da32e8b8235b8a21127d15a09180221ff974600094020cd80f61cc96ea37d8cba2e0972a35f8d9a2cb96da28882ee1c9849e)) (q (ReplayFast.packedGroup 6 0x3f80b632e8f4e23981e211b41a735788522a7411f417a03102ac07e04780a9061c36e3828e9e06141231d786fe1d68e0a2828bc20698122404a10d048c75a2f081223829faa3838a963c041a71d681221478e0a1498a0a12a813263b86fe02d838218a83f1052c62a02d83f2208802104ccb4a0cd81a5048ce0e0d680222e08a0a1bf8bc2382802a90181320528b22048825646284fa63d868e645414b00882b246486e613e825504cc35a2e08a0a1bf8bc204c802a901814a01083ad052ce0a3c18b5e404837605243af0dd808212480b90d6ce0e2e098ed069c1a60f74347447893e85e888507ad2b2091409f0b8808202791f5032c04a38a8e325d5a03e7de807643692ea53a81ea0d194ba1db80ca1d541eb0128e2a38c975643694ea50282ea7de92ea18480f6129974e01da03e00881ea1db96f279984ae0ca8ec63b28c9a3b5a13a5c89e5e27689c21b59732442974107ac02207e834239e852212e838e1788a4e07aa3890d1c3465bc850a07e434750282ea01284ae0ca8ece3b893ba17883ae065972227689c25cca1725d0407701d85660d1a03e2d098ee0ff88fa2a28a110d1c076324a03e7e3856612983463698f8e2398e0202d8b421ac80a20d6a10e5668b222f08a3e0bf81290d1c07615984a602d8b421e1834684386b10ffe03e0ff8da632488fa3e343ff80f8ad61e188fa78a8b8e23d4077172857e15980b618e9f8e129867201d809281290da0dc83fe0ec87c215c81db076a1a501ddf8e15f85ca15980b618e867212990da0dc83b21f083fe11ca04a721848211f857214084ea72a85fa7958076793450377a9c8e77d9df25b39aa50ffc5ca43687c20ec857e7e3a03e15980b62d08bee23e8e020ff8506140805d172e03e7e3857e09e80b637d878623e82de0d788d115fc0b615fa2ee0d085ca2e0457f436857e02d83b21f0847218c457f02d843217d456702d857e80f856617583fa28b847217de18a09690da0ec8349175c56615f8ad680f858e02d8b421ac80a204fc9ce32e813e02d8b4235786b2380812a86a456780f8cba2b5858e175857e3698bb215989ce03d837202d8b42056811266c45d732e8ec20b743930e496160e2423b175875e0d883e20dd8e0e008862a05d847208e8e0a0ac8f4e2a78671175c62a3ad41cf073802103acbbe03a4487121952d16fc3b21f0823916dc5b616f86a67bb9bfa3bd9ef516fddea6e28ef677b45b76a986a66be43a30e89d1516bc5ae6bb9ee62179ef116bc5ae6ba88627ba45af2168855168c8da23788a660d87fa60344e38828ade658997213d997d0d2c34a1388661146d8ee1c48e9d137c51a01242af7ef83860ab8f7d125c6a672e43a371c86a676043030c083a10f2c4fa1379b310a3c0b612541d729e8ada07542270a393ca526421f0879a8a0899a51087c22a0879b4508bca8628983c901ec07a60a41e308b81e2055458b7058ff90b5c9920b541d725481d5161ce825ac98265ef41ff07f893a3cc44e7008816e0df85d5125d44203193a1105c02205d87c6568404b03d80490eac3aa734869a77243ab1a1868272443a31a983210c0c4fa13786a66cc42b712c825646186921a587ed0a3d3e2507879e51240eb2178bfe03a8c3d093d07a48442370b480b102ec28e48c824603180b903fc05e09384de13998fd032ca6614a86d22da409b0268d1e0d0875a2e080fe07ea0ae1ed80ca1b4a2ee7c082760fc40ff3478b82369875a0d0809a324893e1068f8e03f859216282fe161823603e86d223ba2ed08dca923758c2d03fc0fe54b8b8235f86e26119706615977a31a944103fcd1e2e08da63248f8e1d6863a37d834202698562d287b61f685ee4bb824607985be183983a0788cd67a49a12214409b34783a202682362d283360ad875a032a03a03f40cb2e0875a82b89ee03242b75ac809a17d83a26158cda5ef87be0c042375ac809a17d83a26158cda1a781af1d68b8237d87ca1b785a207e409b0e896b2615809a54b8a4660a81ae1f2823506bc1ae2e08df6026875e1b78b7d06bd8565ac809a54b87b21d783a25ef87c6291982a08d966a06b906238482be37b82b6510981616da2068908ec64f1984508dc7b23368d1e0918236180a2aa19e41af1c5809b5ac98560ea97be1e78d1e1898246180875e00083a2291982a08d809a3848dee0ad8a161ef9e81026c626291982a08d89062d2875e35f8daa380841a6119706125809a051a04a14c816205e9a6624798162b68c56158841628a82b202081ad026d82a36a98462cb8d7e0cd8b4a108838e02682be0b882c251086b616b80161ba8fd622896028ba44970cda03a135a10e0e343ab1b88b8229197066118d7e60a94422ad82d21d143a334783aa1d783a214283422e085ca1aa43ab34786465c1849600087365ef8b820ea8709125c75a0e8c3a21d7852a1d390620e383361c543a35ac98565ef879e2aa84965c187360008e0e11c977a1ef864e0e887426e8474f0af96b261597be1e78dea) (ReplayFast.packedGroup 6 0x15440bb01b81ba15440b700784ea07b835e14340af0078b422d18a0201b8bb288540a32a480161b340870dc806501ac3f2019c01e451402f007816a057966a23f8336252891e4bd81ca28f80924524023000801f007806a1d78e0e6daa24211d875a02480a211e845600883b207487c273e9b3e73d9a8673b80ea727402301a875a1d7801e278852e11e81de1158e0a2f980a211d802e3838b4a0cda06e3e38886231854a09c853a02180220199cc26a0830e7264023021806a02d875e007847a0778e0a0cd8b4a2f9a06e3e388523d380a202482ca3569b6a11d802e383912647da24202b80228c2828e0689e8e28c9211008c0ae021806a02d875e007847a0778e0a0cd8b4a2f9a06e3e3885202880920b28d5a6da8476383912647da24200882d2033921217440af00780b601a875e3839b6a8908212008408701a80b61d7801e11e81de38283362d28be681b8f8e21480a202482ca3568e0e6daa24211d802218184a2118821d01ace0a32a8cba007875e35a808600a802600b8e0e2f9809231c893e115875a07789e2378852e2508a7615288e23f883360d8916202e4067007875e6da80a2024802e048841272f402f11c801f00b806618a875a00787c603f40671d68066051806a38384e602b8caa3838e0a0ac806600b81720db80c631c89e6123912629d867e8cc937102bc06600b966a05c8e0e2a78672047406705d829e01a814a0e0401f019802e01a814a0b2816a23f81b2007977d019c02e01a814a03882c900bc75e01a802e1d68e0e019848252483d20ec80ad019c75a383806a05281220198dba05f816d00bc02e05dce0e047c06a052856d00bc06a0a590b21bb866e2d2803a010802e06188d503fc17602bc06a052802238383a101ac75e02b814a08a837a03f81ce0cd8b4a03180b60f8848211781de3828e0e1d6823604781d61918d5a14e814e01a82220698852285406b05280c6048802269e9a7e1038069069da8a73f9d020c39ca1047c14a04880c602d8cba18b8d5e1ef823a16181ea089814e2f380e62689a8902bc14a08a837a03f81ce0cd8b4a1209b4a052845e6cb8bfe0319a5202b80226ca840e0fd81226cc98f23828e0e41d875a0f786926ce866e19c802e35981a60479b466d08d321f99b261268ff508ac24203f85ea073814a00880b61ca90761d683e208a825609981560a382d2611979a62082ba5fc428f02d93da510426700892120b4833e38c8469095c1ce0cd8b4a03f83e212081de80988a23839492008814a41d822a1d682420de85ea03180b632d8cba18b8d5e20687be16da452161822606282d24789205090c0fe07383362d280c61208e0e08dcada0779126378a06e2258be224f42130cf840605540ff04882420de80fe07383362d2814a00880b6383a06e80984b241d83e208a821205382360b48a32095943651a8e2e518425705281220088e0e12c830223a82561819db108dc022090814a41d81ce0f8822a0cd837a0488b4a03fa06e80982120538e0e12c830238280b64818cba3d3885248485c611b8982055422b08d92b9084c0c605281220088e0e12c83026969b7e08a860608483ae0959b1624ba29d090c14a048837a3bb83ca0c8423b0909ca9074c022074823a48482d20cf424372384ee6cf423b00881d24848e3238982d251241cf0de814a0488022073875e38382b60a591121d683b1075cbe21d7836281b905e3e341cf38380b60fc828a097875a0528022073823a120862a16f826634481d627941cf02d86420fc414b0dd81ce090875a1f08e0e1d6814909cc30a3d38d11052c2420528742105414b090874205241cf073875d090c75a09041df2a281dd090c2420dd836a0df8b4a0318e0e53b87be14b82720a38a8e2a8a06e188428f2d2875e03181220f385c216780fe107848e81b842d09cca8237783ce170859e12342432d2836a34e8a8e81b8aa22a0837684d875a19b8351073c1220df8db9031c0c604883760df875e11f8db9031ce0e1d7875a12280c611f824201f816f048802205b990e0738185090c12236e875d031c75e11f80c5074c02202d828e0b484ae61140c712283fe03680221ca849209ca3a609080c6074952a613943e1d697ba4a9816d074e3a603181720db802202d81d20e99522121939254c82d213293ae54743a700881220e9944a0b48f5271843a705c836e8e9875a0e984ca20784aa12e943650c898656444bb842880671d43a738980221ca92620cf97c21628b6d074c02202d828e54b875a0b48ab68ae8b765ef40c705c836e00880b603184ae0e981d20a3958238a81561328aca55143a7031802238c8e2e0e995864ea84ca0b493ae55344af03180b6485957112ac0221a9a419124c12236e848b04880220de848a0a0875e0ad875a0f882960ec9111122c37a04880221d7847e0ad848a1d6866e279803a00b91c50ffc1220ff837a1d7847e12c43ff11f812245c875d0f7c7ea72543af6e386a66ff435b266899605542570488e0a)))) (q (q (q (ReplayFast.packedGroup 6 0x36a828a366863659a803656b86263168dc62e78d7e0388a022d180f261987c602584d6079842638082520a182620a7804e005892a15d81d61508d3605582960cf429f112856a13181d602f403700d802a843811d0a5d84a8d395310a3deae1a09ded0a2c02209f82831ce80e109fc06609cc0e203fc0fe00840672e083423698f8e0198c928bb81131b4817502fcb460178d9a18d8842028cdaa35f80e200880a2484855a02f8a36311900a044825e60641130b5a07d02fd2121fe8012389981d028cdaa8ab8dd6372815660a96020b580a22c08aa62c28b126909a4a2858d36297828a0f540a360a8d7e36a98462cb80e20b9865a510405f0388b4609d8da60178daa028405f0088736017815602697bd028cdca366827220d8b4618d8b9e090809e1ba9ff609f817a0588bea25788961f083b211d80be028409f28a86f60ac809e044427f20d827e069889202d89ca7e48b1a413427f0aa809d090cd9a18d8b9e09c834209086ea7fd8efe05d8a6614887ca0efa1c1090ca2a1bd809e8bb81121488241017c27a2848f8e1bd8066324805d09ec7361558c2109dc0220068b8203fc0fe30842732f58dd6315826f23d8115099c41a045425f16086a23ba40eb0d080b60218b8101ac0ea3488069096dc563489c51007c01e0fe425700782ad094c01e0e44243007833108ec01e0964237007831108cc01e3d1422f0078e59044c01e044422b0078675089c01e1a2401b0078019088c01e0bf421f00786dd085c01e80a408b007808906ac01e06a40fb00780f9042c01e04242130078431082c01e19441ef00785ed07ac01e12741e70078c19077c01e1c841db0078349075c01e20c41d300787b9073c01e84e41bb007863906cc01e41841a700788bd068c01e6c141870078e0505dc01e82b40df00780dd05cc01e721416f0078b1d052c01e683413f007996d04ec01e296412b0079bb1049c01e1084123007a0dd047c01e23341170078e11041c01e7ad40eb0079c4d033c01e0e240b7007838d02bc01e0e1406b0079c49018c01e1c94003007806203a8a4658d817200084221ce8cba18e806a22780b6097828a6ec80ae20a8ada3159f3102bc8aa8d2406b00782822429fe9018ca4603a80ce02b8cba01a864601d801e38480020188c21033c01e01a8a4602b8cba1918e1203a80d60008106018c0ce1ed806102bca4601d801e02b8df603a8a4600081071ce80ff1cd85565ef40af03a8a460078df632e8076308800101ac01e03a8a4610880fe45288ee32e806a37d80ae34f8076007800220c8c1d02bc01e3808422041837208c406b007872265b8b2200784220cd80ae01a41070078872469916a12540ff00788fa108405f007805e25384f21ab40f32108209038c0e201240eb01280d6038c0e238c8579038c25201240d701d8a45033c01e0d0a0ae35b86e20fc82ad031c01e08c40b70078705028c01e02885a673640ab08593d203540a30289c8e1a19dc5028c69a846408f02c824600c80d24a18efa4d38cba4d8a03e02392ba10080f5023c01e3578cb64568efa32e8ac67e8964234387ce04f8421021c01e28b808604a8e0202399021088bd20d0905e3d38852324871a32e805a02aa03e007800202881e21ce80ca1ed83f102ac01e58d8002106854e028882a1ce84dd028c01e10284f613f9b8d023c01e28b8086108990204a805a3808bd212f8c922f78f8e71ba16a02380a227581a9028c01e10892520fc8719023c01e1f687b60798811021cbde021808e0198f8d023c01e3808a2e23b837213840870238a2e021408f0238c92106408f0078a2e02380a21c881aa80e40a30238e0228b94ae0078cba2e78cfa33da03a65b83664dc408f32e8e020238a2e2f78d4635580a200780aa0499f7502ac01e3558d462e88b9e02395fe0d989d64dc8a962a4996e30b8c0a80e85aa14d40a30078b9e2a28a2a1c8822e049844e80e409700783121b6407f00781d9019c0b62c48b06322890632b80668be809601f80a232a80760418c7a9134067324890602a80a209f809201940b700780a22418c922e480b609f80c681b8bb265b40c700780a202d827e2418c9219540b700780aa0e1808e3228c8e3c180a232b89063218caa301858e4aa40ab0288cae32389063218caa322827a0d782de86b8f0681b901281280b602a80764aa40ab2a180aa1be40b709e807628540a33238c8a02880af2d8835e0f640a30078cae32389063218c9232a8b9202b961a2ec80b6028855d02ec01e0ea965d028c01e32b8c8e02b80ba0ce836603c816a322815e028907680c881502ec01e32a890632b8c8e32180ae5868b922ec80b62f6816a322815e0288c923c1838681b996e09b888e1c38e1102dc01e324835e02d813a09d872204540b70078c8e3248c8a07b80b667aa06d02dc01e8e040af024801e32b80020078c8a3238b9232a8c9224180ae0058c8602e80b6017850614340b72e48c8a32a8c862418c8e32480ae00580b602ec07602e816a) (ReplayFast.packedGroup 6 0x1b80d212983c5026c02e005803a025802e1e280d237d84a61e19342621409700b809a01c802e184809601ec3ee02c407300b8e2a01c802e01b80d20f9807a5528a561298b82012988635f8c6901cc02e01c802e027803a0289549027c02e029809e00b800638a807a16c8049029c02e028c0d2005409f38a97d1026c07a025ce2e013407b034833d01cc3e6005406f005802d019c02e03483e638a9549017cd7e00e988a61b8b2e5c8865e5154053436954d00ece2a00bc03a001802e22e981100bd6f600e804e001802e4c7805e2ab8b2650c82a25db402f00e800601483e200b405f32e812d014c03a5bd80525eb80220018736456405306b803a00d800500bc1a200e81ee00b980a0a680ed00ecad600e86664c7403b60780d6602805200e9432436951e0ba832e01796a600d805203582022b592dd017c19a4088ce28b24053607805236f976d014d0da54780525eb832a035980a50c981e5898ec62cf8dea1e8925260684a6604a24a2288ab6286a2ae274931e06d8e3e4238eca0ba8e223fa8cd23368d2e20b96a6255818a8b4814e23293ba119405301d8b8235f80d66029432436951e0ba915a129981200296f5013c0166054047456800500ed80e00e987661f80d238a987900ed80e2d3801500dc036351862e06a403731c810200d8dda29ea17a07a403718b8c7278a8de2358803645685660218cba32a8d9a24d834603c884a1118a9220e9e3228189161b0823a136403731c9621006c07a2658451005c0060088282456401300e8021001c006291801a0048ace2b68a7629c80e200180221ce80fe37d8b820d08f4e3a78d7e20a80b60af824d004c02200d801209c873238c8e2e601401300d8012005403700880e21ce8036026815500dc036389804600880e21ce804e26786e24848b2609a944a0a8a35d00dc6e2484804600880e21ce81ba001889e32b8b8235fa3da0d0833e0b4a0e2311900a0148066375805e85e8035019c84220aa07d014c1ba37d8cae2e08d7e0d086e2017a34e00d8a4254c85ba4bb822d011c02200680461ce8e32012404700680068f981ba00880e209d827a0d0a3da2278cae315883a017803685e8d02011859201480860789f2e02d4037133a03a00d405f00089ee05d40530d08df616485ba021821608c80b61468d6a23e8149011c3422bf8b0a1bd800216e80f9006c156004809a005c0fe5c140130a08021001c022005801a0558e2a00187320199801001c016006815638a8006008803a6004007006801608d80062e086e235f8d9a18d883a03880122d28241006c046006801638b8e3200898b20cf811635f8daa48480e21cea3c2189835a35640470058e2e38c802237d980600ec72e038401b0058e2e38c8236561833e0458d7e36a921216680e1005c27e00580062b6801a36a92120018ada005855a0068d7e3668636315883a017a28281f907a40282be3118a361fd888a28382fa0114017001982a2b6803a2d2944209f801a0058daa36682e603886361588c5620e8242027403b54b94420ba800660a827e005cada0068d7e36a9846038800b2cb8659001c28a0028df62e0800626f821614886d28bb40130558e2a560948616698cd003ce3238b9891001c28a0028b820d080064ee850a04486a9001c28a0028b8236686361b8800609587020038b7e8ee81e5003cd9a39887022418da624f8df60fc8b4a0d3822a78c884259c40070a2800a2e08d9a18d890624083421b88df605d8a661488072870a2ee087813a18983be0f08d5a1548a168c3800612398e6376800d002c28a038801604589062118dee23d893e24094be4498672025800a1f087be189844685e8d5a28585ce00484768c38171004c48e0248051002c28a03880160458dee241890219c8096211893e52fa2ae23d8022002863e109845611d9d9e024825200480f2619803a075804e16b85fa2858262151853e709403b0899e89004c06e2808011002c0160458dee0a28906240949206182360ec804e00e86269148d5a1548a16042800a0398142512409700884724ee87be18f823600ed866161821a8d7401700e801628585520a28d9a038802219c809614c80ba0bc828d025cd9a19c8dda00e801628585520a286362e78daa038802200d81a6293809611c93ba380828e08d83b202f88c207c8131025cdaa005828a366863600d8dda00e8a161548c5a2e7801208d83b287b80be02883362308a8610e403b0058a161548d5a0a28d9a18d8c5a3718b9e36a80e21f0833619c87be4ee844603c803a06980ce8c392c2014403b2d28daa05e803a0b88e0278c403b058817a24793ba0cd8b4a02e80ae1c7847614480a602a85d9005c28a18987c20a28d9a18d8dc63168daa005803a03c806e56b86260ec80138ab9ef27a09ee634d81d6004403b36a8d9a18d966a00d95ae1898c5a3718b9e13581e61098e02025803a212844a1458c2e0718d11025c03604788ae1ad82c2376847607f8291013d81a6078e266054017)) (q (ReplayFast.packedGroup 6 0x2940cf18486025aa40c302c80c1014c0d203a4033033805238a80325da40cf014803201280020349769014d75e00cc0ce0148032000405303b95060ec800203b80ce0388cba49480d601497b25ed819a08f40ef03380e200080d200c925203580525468f1e5fb40cf03b80ce01280be38a951903bc0ce02f9505033c00203583961f083b201280e280f895a03b861238a91b646c801a00f80ae5f897fa03380165fb9f3a3aa960a03240cf0bb80e610086160ed90720638192033874903be03e03883960ec97c600f80ae5ec97ba03b97b600580e62b296e503bc19a0b3a0b691740c301b80c103ace2a01240e3013941e38a942d035c0b27e340cf0b18f61031cb1202d404f0138049030c0762d9404b01280bf436800102ec20207d400b59a800902cc3ee00240af22e84a502ac01a29940a70068355028c01a241409f0068845026c84e206400f21f800d024c882003408b315800d021cc62003407f21e800d017c83a00340570068635012c04a004831d012c0860cf82ea0178056000804a3798df65f092620caa2063b184a6612803e60b910a60f9f623b5800d012c086015833e01f80023f3801a1298786291984a35f982e57a804901fd85a0cf82ea0069fc63c5962640897c25ad8df6299861e295864a1d8a13d017c0863aa9fc629582f63c5805600686f22dc96b65f0985a2998dbe1eb8f09015c086015926229587c201780020cf801a2b584a65fd804a073859a14b8d7e2418c26188405f01f8049015c086000833e0068df61e18d7e2958056299805e0068a461b8804a02298d1017c01a0008df61e186d28bb816219282ea2b9800a2418a462d089ea3d2843e476800e7d8a3b6017405737d801a08787ca015a2ed022c2ea166865a1e28b2e62c4087006833e00084a655d80862918b82012955a35f8b2e06f8a55021c04a545953229587c201fc1ce037406339e806101dc00e27d8009016c9f2003404f006915900fc01a2914037276800d00bcbf2008c8ba1298001007cb42000401b01d8001005c9c200340132d38001001cac21798a39000c0122e0800645680120058002190808600d809280e81de04f9dba1f28b95004c0160018002190802245698ee004808600d80920748019004c006004801d005c0120018016007cfd207a40170018002190801e456808600d81d22aa8015007c006000864203a9159004c00600086420088a7229d915a00480ea190820a456803601680171e687c6076401332e8caa190801200598ee024915a00d801b1e687c601f401729d8a721908df62e083420999372374804e275820d000c00645680060008cba22e801600d800a0458d9a24d801e0d08326006984e61192065ab85de053899617c803e09a808a2d186be210809a00ba1b62c8895635784d2077409b39b9845022c00e168983619a8fa500fc03622e96ae481808a60d943e0678abe026401b00081160018d7e32e801603d800a00f982a053a232003808a006983a51088a60b48ab67f5403f00081160018cba00580f6002803e027812e0228019027cd7e8f0943500fcd7e03d814e265a232003808a861a3c250e401f000811635f800632e80f6008873622e801600d800a5ef97ba5a697c65ec8b26053899688c800e02297b6229903a0b6400300180f6008873622e801600d800a2c58df600f97be5ee809e0008cba5ec899611c801d027c00603d80221cd88ba0058df65ee97be00d803e2c5800a000821205b400303d87365a685f22ab814600097b2026825e06284423ac800d000c00205f8d69026c9962ca928d004c3e200440970d08061009c026246408f225800d01edf62003404757a843621d4013057816a59a8b4a25287f225d81ca0928a2a0e680c5002c0122e0800a0118c120048342870807a299812101ec0120d0800a1b480ad015c52207e4047004834200280ae011805601e86461b4822101ec0120d08046002808602b4057091808e00540472e08011002c2460028076005400b291801245680460f9807a1298b824ae8d7e01592864d892ea0ba8009004c056025931a0048245025c096015931a02c808e09184a6030409701590da4a1406f2b4800d019d086003405f2309c6d014cefa003404f33d8a7d007c01e04a403b36a811500bc42a0539159003c02e005804e003803a624404f159804d00cc3ea00c404f003803a4569891003c03a019800e013945601782be01481822da8bae292988a0b49721014c03a01b934e00b861251580520e597d61f0807316c80c901bc00e7de804d017c02e00e800e0139456014978a1de806634784a66228ab62dd97d6291805e2e0405300e800e014804d019c02e005802e00e8aea00e9f7a4d3802e019954e515978a1de860a0ee87de5f58f6a3db834237d9fc63eaa3427c4818a2b88af230ea2d661b9f8a2a18f4d019c00e436804d003cd1e003802d00ec03a00b9f8e005403b00e807200b806e0fb804a18492d100ec02e00e8066005403b026803a025802e) (ReplayFast.packedGroup 5 0x1780b20f98b422b5a03e00388b201a803601280d202780a2366893e01f807254a80665ab806202980328ed8e6202d803e1414073008805e02c8ad6006a03e003807e01a80d235f804a00d80ee0f98b422cb80720ba80662d582be0b480b617881460189a668ed801604d407f03680e60154073008801a80f800e2b594d20b4808a57a80563f780da397830501ac01a80f800e22c805e02c83e601a8072534808a005807e021408b2e18021021c02201783e601c94d280f801a00388b201a8dea02c80ee54981220218eaa0c685968f48911021c4c253c407380f801a00388b201a8ad601780b20ba96263b2813a32691da00580565bf80da0a9406b01780b20f9952a0ba96263b2813a32698363b58015017df8e000402302f805e03a802203f80fa0448ab6017810203d873e31a8d7e034406701980c606587b21ae405f0008072035400b00280b201a405701580430108086022826d015c08e449805e3668055038cb2200fcb0a249803d01cc00201c80aa2b590d60454073047877a02a80e202b80fe01c80d235f859a04240730e5812a00a8071047c0aa047404f096804d00fc03e85a411b046804d050c1c2013413f00f964d04ec61a013413329a804d04bc03e78c4053014804d04ac612013412734b804d048ccd6013411f00f9791045c03e557411300f9831042c03e5cc410300f96f903fc03e48140fb00f952103dc03e5dc40f3262804d03bc99a01340eb00f9435038c03e51a40cf17f804d031c60201340ab38a804d019c00201389a62568065010cd9a022805500cc04200c40a70298031018c06200c40970258031026c21e00c40931b181cd01fc6c60ec407702a803101ae1c200c40533478d11012cdf600c40370d0803100bc6c61f1402b1b187c1009e2ee00c400f0088002012802600da27a00a800e024802e01493ba049405b028893d014c4b614281b20548419012c026000803601280162d0807e81280c67e8404b2f88a1e812809900ac026000802a0168016344402b0098002005807601f90d602e805a012800e00a8166014845a01a87d21f2825900ac002009807e435801601d80ba016804a003802a34d860218480ce717819a531402b0098002005807601f90d602e803602480e200a86e281240e31e687c67a1852a03840c7812837204d8e022d7409b287a102031402b8bd8b69009cbe223c809a39d802a00940e36bd9bf60819c5500bc03e00b40d32e08031029c6d20184043010815a))) (q (q (ReplayFast.packedGroup 4 0x4fa8042013402b006800a80f800e00a80120e5802e22c808651f8072041803e502402b006a03e00388b2018800a0e5804a0348d7e004947e01d81460268025002c03200e839600a8092029800900ec0125064017005819600e86b9008c046008400b032800902de23200840ab16c8009029c0de002408f1b28009021e33a0024077699802101cc7fa008406b2cb8021019c12a002406303c802100fc72e002403b1e08009005c0ce002401302a800b00880027e380b2002944a80f8012610801643695360ba80ae6138b2e1fe80060b4970d004c022000800a51290da54d82ea004832a7e380b280f895a2b588a6046839e903800e0498e8600dc07e0504013004800a00680367e3985500dc012012802200298565c38ad643680ae80f80b21e1944a54d984e0038d7e0ba8b2e0b4807e2d5400b008805e0028dea00f80020f980b204393920caa03e02b943e2868b2e0c5943a005940e36f82f67ff8ec63b28c4635ca08a3c895da4fd400b002803301d804a00d8002034a03e2d08ad602780a236680328ed893e39880e1002c002008803e4f8801a002804a034803a436a03e35f943e4e4813206587b23118f22005804201480ba013c7ca013403f000801a) (ReplayFast.packedGroup 3 0x1805e02ca03e2b580ae003957a01f801601094ea0088d7e378809e01640170028002001801201780b202b957a02294e9001c0060058002006801e01e804a028812e01b8b5a003858e22c80560208026148813e8ed8095005c002006800a001806e2d6800e03080660238ece3a38036000800a00180c201980aa01e80125d0400700280020ba805e02c801601a807200182be00a808e3b28c9a476402b034802635f814602d4017000800a006a03e00388b2018805e02c80e6005806600496c65d380aa00c400b02f800a00493a9002c0020e5800a021802a030807a02e8052)) (ReplayFast.packedGroup 0 0xbe002801a0008012))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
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
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z735:=zu 14 0 [12,10,6] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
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
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  intro h16 h64 h78 h81 h84 h90 h92 h96 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u124 (R u92 (R u84 (zu 27 1 [26,19,59] (by decide)) 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 (zu 27 1 [19,11,59] (by decide)) 84) 92) 124)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27363 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1754,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1754,Z1754⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R u84 Z183 84),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1112,(R (R (zp true [14,26,62] [] 0 0 (by decide)) u91 91) u127 127),Z1112,Z1112⟩,⟨(R Z1991 u110 110),(zp false [5,17] [46] 0 1 (by decide)),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2832,(zp false [9,39,51] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z353,(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),Z353,Z353⟩,⟨Z1211,(zp true [21,28,41] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨Z2096,(zp false [23,30] [46] 0 1 (by decide)),Z2096,Z2096⟩,⟨(R u126 (R u118 Z3189 118) 126),(zp false [18,23,30] [] 0 0 (by decide)),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1503,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1503,Z1503⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,33,54] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 54 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z968 84),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u76 76) u96 96),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u96 96) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R (R Z2653 u20 20) u60 60),(zp false [6,29,30] [] 0 0 (by decide)),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z244,(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),Z244,Z244⟩,⟨Z1150,(zp true [14,35,41] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2041,(zp false [6,54] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨(R u118 Z2867 118),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z380,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u76 76) u96 96),Z380,Z380⟩,⟨(R u84 Z1246 84),(zp true [21,37,38] [] 0 0 (by decide)),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2201,(zp false [33,39] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z3319,(zp false [20,29,51] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [7,35,41] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1541 u62 62),(R (R (zp true [25,38,62] [] 0 0 (by decide)) u90 90) u127 127),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,9,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 62 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1876,(zp true [35,41,47] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.2.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z293 78),(R (zp true [26,35] [32] 0 1 (by decide)) u91 91),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1168,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1168,Z1168⟩,⟨Z2059,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z2059,Z2059⟩,⟨Z2956,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z2956,Z2956⟩⟩,⟨⟨Z396,(zp true [7,14,55] [] 0 0 (by decide)),Z396,Z396⟩,⟨Z1312,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1312,Z1312⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,9,23] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3388,(zp false [23,30,39] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (zp true [7,47,62] [] 0 0 (by decide)) u127 127),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1580,(R (R (R (zp true [26,31,62] [] 0 0 (by decide)) u91 91) u96 96) u127 127),Z1580,Z1580⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1083,(zp true [14,22,28] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1939,(zp true [38,47,55] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u126 (R u118 Z2777 118) 126),(zp false [9,23,51] [] 0 0 (by decide)),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z332,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z332,Z332⟩,⟨Z1191,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1191,Z1191⟩,⟨Z2080,(zp false [18,29] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [17,24,29] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z462,(zp true [7,22,55] [] 0 0 (by decide)),Z462,Z462⟩,⟨(R Z1385 u28 28),(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3460,(zp false [29,30,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z758,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z758,Z758⟩,⟨(R (R (R Z1621 u91 91) u96 96) u127 127),(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),(R (R (R Z1621 u91 91) u96 96) u127 127),(R (R (R Z1621 u91 91) u96 96) u127 127)⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,23,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 47 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z904 u20 20),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u91 91),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1771,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1771,Z1771⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1127,(zp true [14,28,47] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z2017,(zp false [5,24] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2837 u127 127),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z359,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),Z359,Z359⟩,⟨Z1221,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1221,Z1221⟩,⟨Z2100,(zp false [23,54] [40] 1 0 (by decide)),Z2100,Z2100⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(zp false [18,29,51] [] 0 0 (by decide)),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z589 u28 28),(zp true [7,28,47] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1510,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1510,Z1510⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 57 0 (by decide)),Z35,Z35⟩,⟨(R (R Z988 u81 81) u91 91),(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z1841,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),Z1841,Z1841⟩,⟨(R u84 Z2661 84),(zp false [6,30,51] [] 0 0 (by decide)),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z269 u14 14),(zp true [21,47] [32] 0 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1154,(zp true [14,37,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2047,(zp false [9,20] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2876,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2876,Z2876⟩⟩,⟨⟨Z384,(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),Z384,Z384⟩,⟨Z1257,(zp true [21,38,41] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨(R Z2206 u110 110),(zp false [3,5,9] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3323,(zp false [20,30,51] [] 0 0 (by decide)),Z3323,Z3323⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,37,38] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u78 Z1553 78),(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R Z2457 u16 16),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 63 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1042,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1042,Z1042⟩,⟨Z1886,(R (zp true [35,55,62] [] 0 0 (by decide)) u127 127),Z1886,Z1886⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [9,17,39] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨Z305,(R (R (zp true [26,62] [32] 0 1 (by decide)) u91 91) u127 127),Z305,Z305⟩,⟨Z1178,(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),Z1178,Z1178⟩,⟨Z2063,(zp false [17,23] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨(R Z2971 u62 62),(zp false [17,20,29] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z402,(R (zp true [7,21,26] [] 0 0 (by decide)) u91 91),Z402,Z402⟩,⟨Z1316,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1316,Z1316⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3399,(zp false [23,39,54] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R (R u78 Z723 78) u110 110),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u76 76) u96 96),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨Z1584,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u91 91) u127 127),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,41] [16] 0 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1093 u81 81),(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1964 u54 54),(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2787,(zp false [9,24,39] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z336,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),Z336,Z336⟩,⟨Z1195,(R (zp true [21,26,28] [] 0 0 (by decide)) u91 91),Z1195,Z1195⟩,⟨Z2084,(zp false [20,23] [46] 0 1 (by decide)),Z2084,Z2084⟩,⟨(R u124 Z3092 124),(zp false [17,29,30] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z475,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z475,Z475⟩,⟨Z1471,(R (zp true [22,55,62] [] 0 0 (by decide)) u127 127),Z1471,Z1471⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3465,(zp false [29,33,54] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z773,(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),Z773,Z773⟩,⟨(R u64 Z1629 64),(zp true [28,35,55] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,24,30] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 48 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z908,Z908⟩,⟨Z1780,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1780,Z1780⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u118 Z1131 118),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2022,(zp false [5,30] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R u64 Z2845 64),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z366,(zp true [47,55] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1225,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z1225,Z1225⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [29,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3237,(zp false [20,23,30] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1516,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u90 90) u127 127),Z1516,Z1516⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [5,6,39] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z1022 84),(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1856,(zp true [35,37,41] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u124 Z2668 124),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 Z281 78),(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1158,(zp true [14,38,41] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2051,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2051,Z2051⟩,⟨(R Z2891 u128 128),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z388,(zp true [7,14,21] [] 0 0 (by decide)),Z388,Z388⟩,⟨Z1278,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z1278,Z1278⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3333,(zp false [23,24,57] [] 0 0 (by decide)),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z700 78),(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1572,(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),Z1572,Z1572⟩,⟨(R (R Z2485 u110 110) u128 128),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,14] [32] 0 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1064,(zp true [14,21,35] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1890,(zp true [37,41,47] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,18,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z315,(zp true [28,38] [32] 0 1 (by decide)),Z315,Z315⟩,⟨Z1183,(zp true [21,22,55] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z2067,(zp false [17,29] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨(R u126 Z2978 126),(zp false [17,20,57] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z406,(zp true [7,21,38] [] 0 0 (by decide)),Z406,Z406⟩,⟨Z1326,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1326,Z1326⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3417,(zp false [24,29,39] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1588,(R (R (zp true [26,41,62] [] 0 0 (by decide)) u91 91) u127 127),Z1588,Z1588⟩,⟨bk113.1.1.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 35 5 (by decide))⟩⟩,⟨⟨⟨Z152,(zp true [7,47] [32] 0 0 (by decide)),Z152,Z152⟩,⟨Z1097,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1097,Z1097⟩,⟨(R Z1969 u54 54),(zp false [3,33] [40] 1 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2807,(zp false [9,29,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z344,(zp true [35,41] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1199,(R (zp true [21,26,38] [] 0 0 (by decide)) u91 91),Z1199,Z1199⟩,⟨Z2088,(zp false [20,33] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨(R (R u124 Z3099 124) u128 128),(zp false [17,29,54] [] 0 0 (by decide)),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1488,(R (R (R (zp true [25,26,62] [] 0 0 (by decide)) u90 90) u91 91) u127 127),Z1488,Z1488⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3491,(zp false [29,51,54] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z805 78),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u76 76) u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1678,(R (zp true [28,37,62] [] 0 0 (by decide)) u127 127),Z1678,Z1678⟩,⟨(R u118 bk113.1.2.2.2.1 118),(zp false [5,29,51] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩,(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z957 u20 20),(R (R (zp true [11,31,35] [] 0 0 (by decide)) u76 76) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u127 127),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2628,(zp false [6,23,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u118 Z1140 118),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2029,(zp false [6,29] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R u64 Z2857 64),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [7,11,21] [] 0 0 (by decide)) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1237,(zp true [21,35,38] [] 0 0 (by decide)),Z1237,Z1237⟩,⟨Z2175,(zp false [29,51] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R u64 Z3284 64),(zp false [20,24,30] [] 0 0 (by decide)),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1521,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u90 90) u127 127),Z1521,Z1521⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [5,9,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 7 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1867,(zp true [35,38,41] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1163,(zp true [14,41,47] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2055,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z2055,Z2055⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z392,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z392,Z392⟩,⟨(R (R (R Z1302 u81 81) u90 90) u91 91),(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),(R (R (R Z1302 u81 81) u90 90) u91 91),(R (R (R Z1302 u81 81) u90 90) u91 91)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3357,(zp false [23,29,51] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z708 78),(zp true [7,41,47] [] 0 0 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1576,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u91 91) u96 96),Z1576,Z1576⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R (zp true [7,26] [32] 0 1 (by decide)) u91 91),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1070,(zp true [14,21,55] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨bk109.1.1.2.1.2,(R (zp true [37,55,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u126 (R u118 Z2769 118) 126),(zp false [9,20,57] [] 0 0 (by decide)),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z328,(R (zp true [28,62] [16] 0 0 (by decide)) u127 127),Z328,Z328⟩,⟨Z1187,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1187,Z1187⟩,⟨Z2076,(zp false [17,57] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨(R u126 Z2989 126),(zp false [17,23,33] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,22,26] [] 0 0 (by decide)) u91 91),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1371,(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),Z1371,Z1371⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3434,(zp false [24,30,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z752,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u76 76) u90 90),Z752,Z752⟩,⟨Z1592,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1592,Z1592⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,20,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 37 5 (by decide))⟩⟩,⟨⟨⟨Z174,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),Z174,Z174⟩,⟨Z1103,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1103,Z1103⟩,⟨(R u118 Z1981 118),(zp false [5,9] [40] 1 0 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2817,(zp false [9,30,39] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z349,(zp true [37,38] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1204,(R (R (zp true [21,26,62] [] 0 0 (by decide)) u91 91) u127 127),Z1204,Z1204⟩,⟨Z2092,(zp false [20,54] [40] 1 0 (by decide)),Z2092,Z2092⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [17,30,51] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u91 91) u96 96),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1494,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u90 90) u127 127),Z1494,Z1494⟩,⟨bk45.1.2.1.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3498,(zp false [30,39,51] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (R (zp true [11,22,62] [] 0 0 (by decide)) u76 76) u127 127),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 47 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z883,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u76 76) u90 90),Z883,Z883⟩,⟨Z1755,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),Z1755,Z1755⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u84 Z186 84),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1124,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1124,Z1124⟩,⟨Z1996,(zp false [5,20] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2834 u127 127),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z354,(zp true [38,41] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1215,(zp true [21,28,47] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2097,(zp false [23,33] [40] 1 0 (by decide)),Z2097,Z2097⟩,⟨(R u126 Z3191 126),(zp false [18,29,30] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [7,28,35] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1506,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96),Z1506,Z1506⟩,⟨bk109.2.1.1.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u84 Z969 84),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u76 76) u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R (R Z2654 u20 20) u60 60),(zp false [6,29,39] [] 0 0 (by decide)),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z247,(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),Z247,Z247⟩,⟨Z1151,(zp true [14,35,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2043,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z2043,Z2043⟩,⟨(R u118 Z2869 118),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z381,(R (zp true [7,11,35] [] 0 0 (by decide)) u76 76),Z381,Z381⟩,⟨(R Z1251 u96 96),(zp true [21,37,47] [] 0 0 (by decide)),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R Z2202 u110 110),(zp false [33,39] [46] 0 1 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3320,(zp false [20,29,54] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,35,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R Z1543 u14 14) u62 62),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,9,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 62 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1034 84),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1882,(zp true [35,41,55] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [9,17,24] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨Z296,(R (zp true [26,37] [32] 0 1 (by decide)) u91 91),Z296,Z296⟩,⟨Z1175,(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),Z1175,Z1175⟩,⟨Z2060,(zp false [17,20] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2966,(zp false [17,18,29] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨Z397,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z397,Z397⟩,⟨Z1313,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z1313,Z1313⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,9,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3392,(zp false [23,30,54] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R (zp true [7,55,62] [] 0 0 (by decide)) u127 127),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1581,(R (zp true [26,35,55] [] 0 0 (by decide)) u91 91),Z1581,Z1581⟩,⟨bk49.1.1.2.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1089 u81 81),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1943,(R (zp true [38,55,62] [] 0 0 (by decide)) u127 127),Z1943,Z1943⟩,⟨(R u126 (R u118 Z2778 118) 126),(zp false [9,23,57] [] 0 0 (by decide)),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z333,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z333,Z333⟩,⟨Z1192,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1192,Z1192⟩,⟨Z2081,(zp false [18,29] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,24,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z463,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u90 90) u91 91),Z463,Z463⟩,⟨Z1466,(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),Z1466,Z1466⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3462,(zp false [29,30,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨Z764,(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),Z764,Z764⟩,⟨(R (R Z1622 u96 96) u127 127),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨bk49.1.2.1.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 47 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z905 u20 20),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u76 76) u91 91),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1774,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z1774,Z1774⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [11,62] [32] 0 1 (by decide)) u76 76) u127 127),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u118 Z1128 118),(zp true [14,28,55] [] 0 0 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2018,(zp false [5,24] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R Z2838 u127 127),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z360,(zp true [41,47] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R Z1222 u20 20),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2101,(zp false [23,54] [46] 0 1 (by decide)),Z2101,Z2101⟩,⟨(R u64 Z3213 64),(zp false [18,29,54] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [7,28,55] [] 0 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1513,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1513,Z1513⟩,⟨bk109.1.2.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 57 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (zp true [11,35,62] [] 0 0 (by decide)) u76 76) u127 127),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1849,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u127 127),Z1849,Z1849⟩,⟨(R u124 Z2662 124),(zp false [6,30,54] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z270,(zp true [21,47] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1155,(zp true [14,37,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2048,(zp false [9,24] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R u118 Z2878 118),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z385,(R (zp true [7,11,47] [] 0 0 (by decide)) u76 76),Z385,Z385⟩,⟨Z1260,(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),Z1260,Z1260⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3324,(zp false [20,30,57] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,37,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u126 Z1554 126),(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u127 127),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨Z2479,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 63 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1044,(R (zp true [14,21,26] [] 0 0 (by decide)) u91 91),Z1044,Z1044⟩,⟨Z1887,(zp true [37,38,41] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z308,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z308,Z308⟩,⟨Z1179,(zp true [21,22,35] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z2064,(zp false [17,24] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨(R (R Z2972 u60 60) u62 62),(zp false [17,20,30] [] 0 0 (by decide)),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z403,(zp true [7,21,28] [] 0 0 (by decide)),Z403,Z403⟩,⟨Z1317,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u91 91) u127 127),Z1317,Z1317⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3412,(zp false [23,39,57] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z724,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z724,Z724⟩,⟨Z1585,(R (zp true [26,38,55] [] 0 0 (by decide)) u91 91),Z1585,Z1585⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [7,41] [32] 0 0 (by decide)),Z139,Z139⟩,⟨(R Z1094 u81 81),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1965,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),Z1965,Z1965⟩,⟨Z2795,(zp false [9,24,57] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z340,(R (R (zp true [31,62] [32] 0 1 (by decide)) u96 96) u127 127),Z340,Z340⟩,⟨Z1196,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1196,Z1196⟩,⟨Z2085,(zp false [20,24] [40] 1 0 (by decide)),Z2085,Z2085⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [17,29,33] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1473,(R (R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u91 91) u96 96),Z1473,Z1473⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [3,24,29] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z3467,(zp false [29,39,51] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z774,(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),Z774,Z774⟩,⟨(R u64 Z1634 64),(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u118 bk113.1.2.2.1.1 118),(zp false [5,29,30] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 48 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u84 Z921 84),(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1781,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,18,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u118 Z1136 118),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z2023,(zp false [5,57] [40] 1 0 (by decide)),Z2023,Z2023⟩,⟨Z2847,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2847,Z2847⟩⟩,⟨⟨Z369,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z369,Z369⟩,⟨(R u84 Z1228 84),(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,33] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z3272 64),(zp false [20,23,39] [] 0 0 (by decide)),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1517,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),Z1517,Z1517⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 8 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1859,(zp true [35,37,47] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u78 Z282 78),(zp true [22,47] [32] 0 1 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1159,(zp true [14,38,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2052,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2052,Z2052⟩,⟨Z2893,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩,⟨⟨Z389,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z389,Z389⟩,⟨Z1279,(zp true [21,47,55] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3339,(zp false [23,29,30] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z702 78),(zp true [7,38,41] [] 0 0 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1573,(R (zp true [26,28,55] [] 0 0 (by decide)) u91 91),Z1573,Z1573⟩,⟨(R Z2486 u128 128),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [7,14] [32] 0 1 (by decide)),Z88,Z88⟩,⟨Z1065,(zp true [14,21,37] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨bk45.1.1.2.2.1,(zp true [37,41,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z318,(zp true [28,41] [32] 0 1 (by decide)),Z318,Z318⟩,⟨Z1184,(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),Z1184,Z1184⟩,⟨Z2068,(zp false [17,30] [40] 1 0 (by decide)),Z2068,Z2068⟩,⟨(R u126 (R u124 Z2983 124) 126),(zp false [17,23,24] [] 0 0 (by decide)),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,21,41] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1327,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),Z1327,Z1327⟩,⟨(R u107 Z2241 107),(zp false [3,17,30] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3418,(zp false [24,29,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1589,(R (zp true [26,47,55] [] 0 0 (by decide)) u91 91),Z1589,Z1589⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [7,47] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1098,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1098,Z1098⟩,⟨(R u118 Z1972 118),(zp false [3,39] [40] 1 0 (by decide)),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2809,(zp false [9,29,51] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z346,(zp true [35,47] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1200,(R (zp true [21,26,41] [] 0 0 (by decide)) u91 91),Z1200,Z1200⟩,⟨Z2089,(zp false [20,39] [40] 1 0 (by decide)),Z2089,Z2089⟩,⟨Z3105,(zp false [17,29,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z512,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z512,Z512⟩,⟨Z1489,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u96 96),Z1489,Z1489⟩,⟨bk45.1.2.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3493,(zp false [30,33,39] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,38,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [5,29,54] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩,(zb 42 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 51 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z958 u20 20),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u76 76) u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R Z2650 u20 20) u60 60),(zp false [6,23,30] [] 0 0 (by decide)),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,55] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1142,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1142,Z1142⟩,⟨Z2032,(zp false [6,29] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R u64 Z2858 64),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [7,11,25] [] 0 0 (by decide)) u76 76) u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1239 84),(zp true [21,35,41] [] 0 0 (by decide)),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2176,(zp false [29,54] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨(R u64 (R (R Z3290 u60 60) u62 62) 64),(zp false [20,29,30] [] 0 0 (by decide)),(R u64 (R (R Z3290 u60 60) u62 62) 64),(R u64 (R (R Z3290 u60 60) u62 62) 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1524,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1524,Z1524⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,9,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 62 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R (zp true [11,38,62] [] 0 0 (by decide)) u76 76) u127 127),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1870,(zp true [35,38,47] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u84 Z2673 84),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z289,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z289,Z289⟩,⟨Z1164,(zp true [14,41,55] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2056,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z2056,Z2056⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z393,(zp true [7,14,35] [] 0 0 (by decide)),Z393,Z393⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R (zp true [22,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R (R Z1304 u81 81) u90 90) u91 91)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3375,(zp false [23,29,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z709 78),(zp true [7,41,55] [] 0 0 (by decide)),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1577,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u91 91) u96 96),Z1577,Z1577⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,28] [32] 0 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1072,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z1072,Z1072⟩,⟨bk109.1.1.2.2.2.2,(zp true [38,41,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u126 (R u118 Z2771 118) 126),(zp false [9,23,24] [] 0 0 (by decide)),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨Z329,(R (zp true [28,62] [32] 0 0 (by decide)) u127 127),Z329,Z329⟩,⟨Z1188,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1188,Z1188⟩,⟨Z2077,(zp false [17,57] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨Z2999,(zp false [17,23,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,22,28] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1381 u28 28),(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk43.2.1.2.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3436,(zp false [29,30,33] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨Z753,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u76 76) u91 91),Z753,Z753⟩,⟨Z1612,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1612,Z1612⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [5,20,57] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1106,(R (zp true [14,26,37] [] 0 0 (by decide)) u91 91),Z1106,Z1106⟩,⟨Z1982,(zp false [5,9] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨Z2819,(zp false [9,30,51] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z350,(zp true [37,41] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1205,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1205,Z1205⟩,⟨Z2093,(zp false [20,57] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [17,30,57] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,26,41] [] 0 0 (by decide)) u91 91),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1497,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),Z1497,Z1497⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,30,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3500,(zp false [30,39,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [11,25,31] [] 0 0 (by decide)) u76 76) u90 90) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1731,(zp true [28,41,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2575,(zp false [5,30,54] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 47 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z900,(R (R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90) u127 127),Z900,Z900⟩,⟨Z1768,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1768,Z1768⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z189 u76 76),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u118 Z1125 118),(zp true [14,28,35] [] 0 0 (by decide)),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2006,(zp false [5,23] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2835 u127 127),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z356,(zp true [38,47] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1216,(zp true [21,28,55] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨Z2098,(zp false [23,33] [46] 0 1 (by decide)),Z2098,Z2098⟩,⟨(R u126 (R u118 Z3193 118) 126),(zp false [18,29,33] [] 0 0 (by decide)),(R u126 (R u118 Z3193 118) 126),(R u126 (R u118 Z3193 118) 126)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,28,37] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1507,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),Z1507,Z1507⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 54 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u84 Z972 84),(R (R (R (zp true [11,31,62] [] 0 0 (by decide)) u76 76) u96 96) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨bk107.1.2.1.1.1,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u124 Z2659 124),(zp false [6,29,51] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z259,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),Z259,Z259⟩,⟨Z1152,(zp true [14,35,55] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2044,(zp false [9,17] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R u118 Z2870 118),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z382,(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),Z382,Z382⟩,⟨Z1254,(zp true [21,37,55] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2203 u110 110),(zp false [33,51] [40] 1 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3321,(zp false [20,29,57] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,35,55] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1544 u14 14) u62 62),(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,9,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 62 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u76 76) u127 127),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1884,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z1884,Z1884⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(zp false [9,17,29] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨Z300,(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),Z300,Z300⟩,⟨Z1176,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1176,Z1176⟩,⟨Z2061,(zp false [17,20] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨(R (R Z2967 u60 60) u62 62),(zp false [17,20,23] [] 0 0 (by decide)),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z399,(zp true [7,21,22] [] 0 0 (by decide)),Z399,Z399⟩,⟨Z1314,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1314,Z1314⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3394,(zp false [23,30,57] [] 0 0 (by decide)),Z3394,Z3394⟩⟩,⟨⟨(R (R u78 Z721 78) u110 110),(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1582,(R (R (zp true [26,35,62] [] 0 0 (by decide)) u91 91) u127 127),Z1582,Z1582⟩,⟨(R u49 Z2505 49),(zp false [5,17,30] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1090 u81 81),(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1950,(zp true [41,47,55] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R u126 (R u118 Z2780 118) 126),(zp false [9,24,29] [] 0 0 (by decide)),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z334,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z334,Z334⟩,⟨Z1193,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1193,Z1193⟩,⟨Z2082,(zp false [18,30] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [17,24,39] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z473,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),Z473,Z473⟩,⟨Z1467,(zp true [22,47,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3463,(zp false [29,33,39] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z767,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z767,Z767⟩,⟨(R (R (R Z1623 u91 91) u96 96) u127 127),(zp true [28,35,38] [] 0 0 (by decide)),(R (R (R Z1623 u91 91) u96 96) u127 127),(R (R (R Z1623 u91 91) u96 96) u127 127)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 39 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 10 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z906 u20 20),(R (R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u91 91) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1778,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1778,Z1778⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1129,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1129,Z1129⟩,⟨Z2020,(zp false [5,29] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2839 u127 127),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z363,(zp true [41,55] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R Z1223 u20 20),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [24,29] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z3216 64),(zp false [20,23,24] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1514,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1514,Z1514⟩,⟨bk109.1.2.1.1.2,(zp false [5,6,23] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 57 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1018 84),(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1850,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u96 96) u127 127),Z1850,Z1850⟩,⟨(R u124 (R u84 Z2663 84) 124),(zp false [6,33,39] [] 0 0 (by decide)),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z272 u14 14),(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1156,(zp true [14,37,55] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2049,(zp false [9,29] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u118 Z2879 118),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z386,(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),Z386,Z386⟩,⟨Z1275,(zp true [21,41,47] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,5,17] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3325,(zp false [20,39,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z698 78),(zp true [7,37,47] [] 0 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u126 (R u78 Z1555 78) 126),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u90 90) u127 127),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [62] [16,32] 0 1 (by decide)) u127 127),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1046,(zp true [14,21,28] [] 0 0 (by decide)),Z1046,Z1046⟩,⟨Z1888,(zp true [37,38,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,18,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z309,(zp true [28,35] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1181,(zp true [21,22,41] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z2065,(zp false [17,24] [46] 0 1 (by decide)),Z2065,Z2065⟩,⟨(R u126 (R u124 Z2973 124) 126),(zp false [17,20,39] [] 0 0 (by decide)),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z404,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z404,Z404⟩,⟨Z1324,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1324,Z1324⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3413,(zp false [24,29,30] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨Z735,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z735,Z735⟩,⟨Z1586,(R (zp true [26,41,47] [] 0 0 (by decide)) u91 91),Z1586,Z1586⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,41] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1095,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1095,Z1095⟩,⟨(R Z1966 u54 54),(zp false [3,20] [40] 1 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2796,(zp false [9,29,30] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨Z341,(zp true [35,37] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1197,(R (zp true [21,26,35] [] 0 0 (by decide)) u91 91),Z1197,Z1197⟩,⟨Z2086,(zp false [20,29] [40] 1 0 (by decide)),Z2086,Z2086⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [17,29,39] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1477,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u91 91),Z1477,Z1477⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,24,39] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3488,(zp false [29,39,54] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z775,(R (R (zp true [11,21,62] [] 0 0 (by decide)) u76 76) u127 127),Z775,Z775⟩,⟨(R u64 Z1640 64),(zp true [28,37,47] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 41 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 48 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R Z934 u81 81) u90 90),(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1782,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1782,Z1782⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u118 Z1137 118),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2025,(zp false [6,20] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u64 Z2848 64),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z372,(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),Z372,Z372⟩,⟨(R u84 Z1233 84),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [29,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u64 Z3273 64),(zp false [20,23,51] [] 0 0 (by decide)),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1519,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1519,Z1519⟩,⟨bk45.2.2.1.1.1,(zp false [5,9,17] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u76 76) u127 127),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1862,(zp true [35,37,55] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u84 Z2670 84),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u78 Z284 78),(zp true [22,55] [32] 0 1 (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1160,(zp true [14,38,55] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2053,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2053,Z2053⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z390,(R (zp true [7,14,26] [] 0 0 (by decide)) u91 91),Z390,Z390⟩,⟨Z1299,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1299,Z1299⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3351,(zp false [23,29,33] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z703 78),(zp true [7,38,47] [] 0 0 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1574,(R (R (zp true [26,28,62] [] 0 0 (by decide)) u91 91) u127 127),Z1574,Z1574⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,22] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1067,(zp true [14,21,41] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨bk109.1.1.2.1.1,(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u126 (R u118 Z2762 118) 126),(zp false [9,20,30] [] 0 0 (by decide)),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z320,(zp true [28,47] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1185,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u90 90) u91 91),Z1185,Z1185⟩,⟨Z2069,(zp false [17,39] [40] 1 0 (by decide)),Z2069,Z2069⟩,⟨(R u126 (R u124 Z2984 124) 126),(zp false [17,23,29] [] 0 0 (by decide)),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1328 u28 28),(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2242,(zp false [3,17,39] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3432,(zp false [24,29,57] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u76 76) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1590,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u91 91) u127 127),Z1590,Z1590⟩,⟨bk113.1.2.1.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zp true [7,55] [32] 0 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1100,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1100,Z1100⟩,⟨(R u118 Z1975 118),(zp false [3,39] [46] 0 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2810,(zp false [9,29,57] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z347,(zp true [35,55] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1201,(R (zp true [21,26,47] [] 0 0 (by decide)) u91 91),Z1201,Z1201⟩,⟨Z2090,(zp false [20,39] [46] 0 1 (by decide)),Z2090,Z2090⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,30,33] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,25,62] [] 0 0 (by decide)) u90 90) u127 127),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1490,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1490,Z1490⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,30,33] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3495,(zp false [30,33,51] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z812,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z812,Z812⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [28,38,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.1,(zp false [5,29,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 42 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 51 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z959 u20 20),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u76 76) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2651 u20 20),(zp false [6,23,39] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1148,(zp true [14,35,37] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z2035,(zp false [6,30] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨Z2859,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2859,Z2859⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [7,11,26] [] 0 0 (by decide)) u76 76) u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1240 84),(zp true [21,35,47] [] 0 0 (by decide)),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2177,(zp false [29,54] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z3317,(zp false [20,29,33] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,35,37] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1530,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1530,Z1530⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,9,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 6 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1874,(zp true [35,38,55] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u78 Z290 78),(R (R (zp true [25,62] [32] 0 1 (by decide)) u90 90) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1166,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Z1166,Z1166⟩,⟨Z2057,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z2057,Z2057⟩,⟨Z2942,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨Z394,(zp true [7,14,37] [] 0 0 (by decide)),Z394,Z394⟩,⟨(R (R Z1305 u81 81) u90 90),(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,9,17] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3378,(zp false [23,29,57] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z711 78),(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1578,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u91 91) u96 96),Z1578,Z1578⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,28] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1076,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1076,Z1076⟩,⟨bk109.1.1.2.2.2.1,(zp true [38,41,55] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u126 (R u118 Z2774 118) 126),(zp false [9,23,29] [] 0 0 (by decide)),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨Z330,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z330,Z330⟩,⟨Z1189,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1189,Z1189⟩,⟨Z2078,(zp false [18,20] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨bk43.2.2.1.2.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z455,(zp true [7,22,41] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R Z1382 u28 28),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3437,(zp false [29,30,39] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z755,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),Z755,Z755⟩,⟨(R (R Z1619 u91 91) u96 96),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨Z2522,(zp false [5,23,24] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (zp true [11,26] [32] 0 1 (by decide)) u76 76) u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1107,(R (zp true [14,26,41] [] 0 0 (by decide)) u91 91),Z1107,Z1107⟩,⟨(R u118 Z1985 118),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2820,(zp false [9,30,57] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z351,(zp true [37,47] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1209,(zp true [21,28,35] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2094,(zp false [23,29] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,26,47] [] 0 0 (by decide)) u91 91),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1498,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1498,Z1498⟩,⟨(R u45 Z2312 45),(zp false [3,30,57] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1742,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Z1742,Z1742⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,30,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 47 2 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z901,(R (R (R (zp true [11,26,31] [] 0 0 (by decide)) u76 76) u91 91) u96 96),Z901,Z901⟩,⟨Z1769,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1769,Z1769⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z194,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),Z194,Z194⟩,⟨Z1126,(zp true [14,28,37] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z2015,(zp false [5,23] [46] 0 1 (by decide)),Z2015,Z2015⟩,⟨Z2836,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2836,Z2836⟩⟩,⟨⟨Z357,(zp true [38,55] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1217,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z1217,Z1217⟩,⟨Z2099,(zp false [23,39] [46] 0 1 (by decide)),Z2099,Z2099⟩,⟨(R u126 (R u118 Z3202 118) 126),(zp false [18,29,39] [] 0 0 (by decide)),(R u126 (R u118 Z3202 118) 126),(R u126 (R u118 Z3202 118) 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [7,28,41] [] 0 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1509,(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96) u127 127),Z1509,Z1509⟩,⟨bk109.1.2.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(m.conC 9 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z981,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z981,Z981⟩,⟨Z1837,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u96 96) u127 127),Z1837,Z1837⟩,⟨Z2660,(zp false [6,29,54] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z263,(zp true [21,47] [16] 0 0 (by decide)),Z263,Z263⟩,⟨Z1153,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1153,Z1153⟩,⟨Z2046,(zp false [9,17] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2872,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2872,Z2872⟩⟩,⟨⟨Z383,(R (zp true [7,11,38] [] 0 0 (by decide)) u76 76),Z383,Z383⟩,⟨Z1255,(R (zp true [21,37,62] [] 0 0 (by decide)) u127 127),Z1255,Z1255⟩,⟨(R Z2204 u110 110),(zp false [3,5,6] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3322,(zp false [20,30,33] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1545 u14 14) u62 62),(R (R (zp true [25,41,62] [] 0 0 (by decide)) u90 90) u127 127),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨Z2435,(zp false [5,9,57] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 62 5 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u84 Z1038 84),(zp true [14,21,22] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1885,(zp true [35,47,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [9,17,30] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨Z302,(R (zp true [26,55] [32] 0 1 (by decide)) u91 91),Z302,Z302⟩,⟨Z1177,(zp true [21,22,28] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z2062,(zp false [17,23] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R (R Z2968 u60 60) u62 62),(zp false [17,20,24] [] 0 0 (by decide)),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z400,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),Z400,Z400⟩,⟨Z1315,(R (zp true [22,26,28] [] 0 0 (by decide)) u91 91),Z1315,Z1315⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3395,(zp false [23,33,39] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1583,(R (zp true [26,37,55] [] 0 0 (by decide)) u91 91),Z1583,Z1583⟩,⟨bk113.1.1.1.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,38] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1091 u81 81),(R (R (zp true [14,25,26] [] 0 0 (by decide)) u90 90) u91 91),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1956,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),Z1956,Z1956⟩,⟨(R u118 Z2783 118),(zp false [9,24,30] [] 0 0 (by decide)),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z335,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z335,Z335⟩,⟨Z1194,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1194,Z1194⟩,⟨Z2083,(zp false [20,23] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [17,24,57] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z474,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z474,Z474⟩,⟨Z1468,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1468,Z1468⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [3,23,33] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3464,(zp false [29,33,51] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z772,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z772,Z772⟩,⟨Z1627,(zp true [28,35,47] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 47 5 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R Z907 u20 20),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u76 76) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1779,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u96 96) u127 127),Z1779,Z1779⟩,⟨bk113.2.1.1.2.1,(zp false [6,17,30] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u118 Z1130 118),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2021,(zp false [5,29] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2840,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨Z365,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z365,Z365⟩,⟨(R Z1224 u20 20),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [24,29] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z3220 64),(zp false [20,23,29] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z618,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z618,Z618⟩,⟨Z1515,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z1515,Z1515⟩,⟨bk109.2.1.2.1.1,(zp false [5,6,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 57 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1853,(zp true [35,37,38] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u84 Z2664 84),(zp false [6,51,54] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u78 Z275 78),(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1157,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Z1157,Z1157⟩,⟨Z2050,(zp false [9,29] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u118 Z2882 118),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z387,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u76 76) u127 127),Z387,Z387⟩,⟨Z1276,(zp true [21,41,55] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3326,(zp false [23,24,30] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z699 78),(zp true [7,37,55] [] 0 0 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u126 (R u78 Z1565 78) 126),(R (R (zp true [26,28,31] [] 0 0 (by decide)) u91 91) u96 96),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R (R Z2484 u110 110) u128 128),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,11] [32] 0 0 (by decide)) u76 76),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1063,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1063,Z1063⟩,⟨Z1889,(zp true [37,38,55] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,18,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z310,(zp true [28,37] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1182,(zp true [21,22,47] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z2066,(zp false [17,29] [40] 1 0 (by decide)),Z2066,Z2066⟩,⟨(R u124 Z2975 124),(zp false [17,20,51] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z405,(zp true [7,21,37] [] 0 0 (by decide)),Z405,Z405⟩,⟨Z1325,(zp true [22,28,47] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3415,(zp false [24,29,33] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1587,(R (zp true [26,41,55] [] 0 0 (by decide)) u91 91),Z1587,Z1587⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,18,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z150,(zp true [7,47] [16] 0 0 (by decide)),Z150,Z150⟩,⟨Z1096,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1096,Z1096⟩,⟨(R Z1967 u54 54),(zp false [3,29] [40] 1 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2797,(zp false [9,29,33] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z343,(zp true [35,38] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1198,(R (zp true [21,26,37] [] 0 0 (by decide)) u91 91),Z1198,Z1198⟩,⟨Z2087,(zp false [20,29] [46] 0 1 (by decide)),Z2087,Z2087⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [17,29,51] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1487,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u90 90) u91 91),Z1487,Z1487⟩,⟨bk45.1.2.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3489,(zp false [29,39,57] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z776,(R (R (zp true [11,22,26] [] 0 0 (by decide)) u76 76) u91 91),Z776,Z776⟩,⟨(R (R Z1646 u16 16) u28 28),(zp true [28,37,55] [] 0 0 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(zp false [5,29,39] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩,(zb 41 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z936,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u76 76) u127 127),Z936,Z936⟩,⟨Z1784,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z1784,Z1784⟩,⟨Z2626,(zp false [6,20,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u118 Z1139 118),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2026,(zp false [6,23] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨(R u64 Z2849 64),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z374 u16 16),(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u84 Z1234 84),(zp true [21,35,37] [] 0 0 (by decide)),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2155,(zp false [29,39] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨(R u64 Z3274 64),(zp false [20,23,57] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1520,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z1520,Z1520⟩,⟨bk45.2.1.2.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u84 Z1025 84),(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1863,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),Z1863,Z1863⟩,⟨(R u124 Z2671 124),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u78 Z287 78),(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1161,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1161,Z1161⟩,⟨Z2054,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2054,Z2054⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z391,(zp true [7,14,28] [] 0 0 (by decide)),Z391,Z391⟩,⟨(R (R (R Z1301 u81 81) u90 90) u91 91),(R (zp true [21,55,62] [] 0 0 (by decide)) u127 127),(R (R (R Z1301 u81 81) u90 90) u91 91),(R (R (R Z1301 u81 81) u90 90) u91 91)⟩,⟨(R u43 Z2225 43),(zp false [3,6,23] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3352,(zp false [23,29,39] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z705 78),(zp true [7,38,55] [] 0 0 (by decide)),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1575,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u91 91) u96 96),Z1575,Z1575⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,25] [32] 0 0 (by decide)) u90 90),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1068,(zp true [14,21,47] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨bk109.1.1.2.2.1,(zp true [37,47,55] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u126 (R u118 Z2768 118) 126),(zp false [9,20,33] [] 0 0 (by decide)),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z321,(zp true [28,55] [32] 0 1 (by decide)),Z321,Z321⟩,⟨Z1186,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1186,Z1186⟩,⟨Z2070,(zp false [17,39] [46] 0 1 (by decide)),Z2070,Z2070⟩,⟨(R u124 Z2986 124),(zp false [17,23,30] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1330 u28 28),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3433,(zp false [24,30,39] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z750,(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),Z750,Z750⟩,⟨Z1591,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1591,Z1591⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (zp true [7,62] [32] 0 0 (by decide)) u127 127),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1101,(R (zp true [14,26,28] [] 0 0 (by decide)) u91 91),Z1101,Z1101⟩,⟨(R u118 Z1979 118),(zp false [3,39] [46] 0 1 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2816,(zp false [9,30,33] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z348,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),Z348,Z348⟩,⟨Z1203,(R (zp true [21,26,55] [] 0 0 (by decide)) u91 91),Z1203,Z1203⟩,⟨Z2091,(zp false [20,51] [40] 1 0 (by decide)),Z2091,Z2091⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [17,30,39] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,26,28] [] 0 0 (by decide)) u91 91),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1493,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z1493,Z1493⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3496,(zp false [30,33,57] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨(R u78 Z818 78),(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,30,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 42 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 54 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z962,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u76 76) u96 96),Z962,Z962⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2652 u20 20) u60 60),(zp false [6,23,54] [] 0 0 (by decide)),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [21,28] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1149,(zp true [14,35,38] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z2038,(zp false [6,39] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u64 Z2860 64),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [7,11,28] [] 0 0 (by decide)) u76 76),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1243,(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),Z1243,Z1243⟩,⟨Z2178,(zp false [30,54] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z3318,(zp false [20,29,39] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [7,35,38] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1540 u14 14),(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,9,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 62 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R (zp true [11,41,62] [] 0 0 (by decide)) u76 76) u127 127),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1875,(R (zp true [35,38,62] [] 0 0 (by decide)) u127 127),Z1875,Z1875⟩,⟨Z2681,(zp false [9,17,20] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z291 78),(R (R (zp true [26,31] [32] 0 1 (by decide)) u91 91) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1167,(zp true [14,47,55] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2058,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z2058,Z2058⟩,⟨Z2946,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨Z395,(zp true [7,14,41] [] 0 0 (by decide)),Z395,Z395⟩,⟨(R (R Z1306 u81 81) u91 91),(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,⟨bk107.2.1.1.1.1,(zp false [3,9,20] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3382,(zp false [23,30,33] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z714 78),(zp true [7,47,55] [] 0 0 (by decide)),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1579,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u91 91) u96 96),Z1579,Z1579⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,31] [16] 0 0 (by decide)) u96 96),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1082,(R (zp true [14,22,26] [] 0 0 (by decide)) u91 91),Z1082,Z1082⟩,⟨bk109.1.2.1.1.1,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u126 (R u118 Z2775 118) 126),(zp false [9,23,33] [] 0 0 (by decide)),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨Z331,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z331,Z331⟩,⟨Z1190,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),Z1190,Z1190⟩,⟨Z2079,(zp false [18,23] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z459,(zp true [7,22,47] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R Z1383 u28 28),(zp true [22,37,55] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,20,33] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3439,(zp false [29,30,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z756,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u76 76) u96 96),Z756,Z756⟩,⟨(R (R (R Z1620 u91 91) u96 96) u127 127),(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),(R (R (R Z1620 u91 91) u96 96) u127 127),(R (R (R Z1620 u91 91) u96 96) u127 127)⟩,⟨bk49.1.2.2.1.1,(zp false [5,23,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨Z180,(R (R (zp true [11,31] [32] 0 1 (by decide)) u76 76) u96 96),Z180,Z180⟩,⟨Z1109,(R (zp true [14,26,55] [] 0 0 (by decide)) u91 91),Z1109,Z1109⟩,⟨(R u118 Z1988 118),(zp false [5,17] [40] 1 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2823,(zp false [9,33,39] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z352,(zp true [37,55] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1210,(zp true [21,28,37] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z2095,(zp false [23,29] [46] 0 1 (by decide)),Z2095,Z2095⟩,⟨bk109.2.2.1.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,26,55] [] 0 0 (by decide)) u91 91),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1500,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1500,Z1500⟩,⟨bk109.2.1.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,25,38] [] 0 0 (by decide)) u76 76) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1743,(zp true [28,47,55] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,39,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 44 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
