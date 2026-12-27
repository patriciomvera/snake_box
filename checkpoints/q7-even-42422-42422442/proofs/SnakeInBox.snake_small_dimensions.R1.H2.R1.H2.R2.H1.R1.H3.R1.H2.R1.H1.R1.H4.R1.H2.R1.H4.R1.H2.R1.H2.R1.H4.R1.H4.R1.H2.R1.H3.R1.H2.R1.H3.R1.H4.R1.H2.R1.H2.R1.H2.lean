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
private def s27363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 417827) (lf 123151745187864) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 1008908579568877626) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 738678309348737038) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004101) (lf 112163272884248) (lf 13490004101) (lf 13490004101)) (node (lf 33538124849165) (lf 86869874753566) (lf 33538124849165) (lf 33538124849165)) (node (lf 936861435992506508) (lf 1004392886252634124) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407143362735) (lf 8560226080294565445652) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1187857) (lf 112163273293900) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 7822257251347178405932) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609906966728) (lf 1004407182319927344) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056437) (lf 7010555472807673069606) (lf 2056437) (lf 2056437))) (node (node (lf 86871553228934) (lf 837748699823554576) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276715) (lf 116553870213172) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056415) (lf 8781532959386884407304) (lf 2056415) (lf 2056415)) (lf 3309863))) (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 123151745286168) (lf 11745419399) (lf 11745419399)) (node (lf 15503843527) (lf 113258154016832) (lf 15503843527) (lf 15503843527)) (node (lf 1621357445551800392) (lf 7010609502809062080526) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7453250302387237781643) (lf 94562295316515) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994347) (lf 7822320294045380313118) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405532684431) (lf 1071979316391034894) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194345) (lf 936842191719497770) (lf 16175194345) (lf 16175194345))) (node (node (lf 79724190736521) (lf 79169132363792) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686353) (lf 7600977387255553949740) (lf 16174686353) (lf 16174686353)) (node (lf 134704470204565) (lf 950373883738456132) (lf 134704470204565) (lf 134704470204565)) (node (lf 3195139) (lf 8560136020396645777450) (lf 3195139) (lf 3195139))) (node (node (lf 1532059) (lf 7822320286348798918672) (lf 1532059) (lf 1532059)) (node (lf 11658630518499585720364) (lf 113258154016820) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1843423) (lf 7231790286609372577804) (lf 1843423) (lf 1843423)) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 1908913) (lf 1080987063388209176) (lf 1908913) (lf 1908913)) (node (lf 114912455598217) (lf 8265096218100487585864) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 6493992585651732906004) (lf 7449960491) (lf 7449960491))) (node (node (lf 13758734477) (lf 109964249595958) (lf 13758734477) (lf 13758734477)) (node (lf 61027123585039) (lf 1008893186406088734) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843434513) (lf 122608164274236) (lf 62127843434513) (lf 62127843434513)) (node (lf 64329148440629) (lf 1098982773421408318) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 97317584773257) (lf 8855148803294062952464) (lf 97317584773257) (lf 97317584773257)) (node (lf 33538661834789) (lf 1008901980485484590) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777815) (lf 6493920521460625080328) (lf 1777815) (lf 1777815)) (node (lf 3293455) (lf 7674701315354766327856) (lf 3293455) (lf 3293455))) (node (node (lf 87971266199692) (lf 1008885489824694288) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738356146207) (lf 8456241206) (lf 35738356146207) (lf 35738356146207)) (node (lf 942187) (lf 6567779557548658819084) (lf 942187) (lf 942187)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 79169334018064) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 6862972508620426952734) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 8855446074954330406990) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1876173) (lf 8560081965106489327636) (lf 1876173) (lf 1876173))) (node (node (lf 96216999387271) (lf 112163272884288) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 954857684640104492) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573321) (lf 950362886608748582) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023667) (lf 6936777502612443775012) (lf 2023667) (lf 2023667))) (node (node (lf 29138736029715) (lf 8855220860888101011472) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512784544503480342) (lf 927837189206294574) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973286937) (lf 7674611221371986198536) (lf 5973286937) (lf 5973286937)) (node (lf 3359007) (lf 8781505966376422457404) (lf 3359007) (lf 3359007))) (node (node (lf 105014166282383) (lf 900814488306286616) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819316894) (lf 1080966172667019322) (lf 12819316894) (lf 12819316894)) (node (lf 7047258181) (lf 7010555458514021908492) (lf 7047258181) (lf 7047258181)) (lf 3457359)))) (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 10773132750418740527108) (lf 123151745204248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377215173) (lf 954873077803057216) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 936836692953399310) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 131954482479128) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 8264979101420431556638) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 950357387305697292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080995317913600174) (lf 846766900637040676) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 26939175854089) (lf 113262784921678) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446929) (lf 900814488306450476) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609906933904) (lf 1071972721602969648) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16779215036) (lf 8560136018197622521894) (lf 16779215036) (lf 16779215036))) (node (node (lf 10330573011789929414664) (lf 8264979093723850162192) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001260109995) (lf 918844280247222324) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728667) (lf 720654015100207116) (lf 1728667) (lf 1728667)) (lf 3244331))) (node (node (node (lf 1089541) (lf 3178869) (lf 1089541) (lf 1089541)) (node (lf 126455515504774) (lf 1080973869248479256) (lf 126455515504774) (lf 126455515504774)) (node (lf 40136939708425) (lf 1080987063388209216) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145191) (lf 8560145012202737745934) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797105876965343236) (lf 1008900880973979692) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 7822338308443889827870) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 950352989795991572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 846773497706807344) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520417992841) (lf 954842291477086224) (lf 88520417992841) (lf 88520417992841)) (node (lf 30240126951443) (lf 7822347323339725979692) (lf 30240126951443) (lf 30240126951443)) (node (lf 1098995421161226388) (lf 5460866824533992112136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 8560145027595900534826) (lf 3260675) (lf 3260675))) (node (node (lf 12550627475) (lf 7600977371862391160848) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 1080987063388209204) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517712) (lf 738678309214519308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3178881) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 774706000816341022) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1080973870188331080) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925291) (lf 7674584206371291693076) (lf 1925291) (lf 1925291))) (node (node (lf 17043571204103) (lf 13087260726) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403519221931) (lf 783720897457799212) (lf 131403519221931) (lf 131403519221931)) (node (lf 62128917192781) (lf 1004399484933111844) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724904574675183108148) (lf 6936741473815424745508) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7674638247921714299016) (lf 774698304369164304) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987412517) (lf 95661807026222) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827015) (lf 765699906710355976) (lf 1827015) (lf 1827015)) (node (lf 3522833) (lf 8781587024572645507120) (lf 3522833) (lf 3522833))) (node (node (lf 103364831641740) (lf 86865713807384) (lf 103364831641740) (lf 103364831641740)) (node (lf 34638576148511) (lf 112158642372662) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925349) (lf 8560027917512914272268) (lf 1925349) (lf 1925349)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 954842291477176336) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578930204810) (lf 86865713987614) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12249052440094493458500) (lf 1080980467258097748) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1957999) (lf 7674647256766074994708) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 131954482479168) (lf 113811198713999) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 837764092583657516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085573265) (lf 1004399485335765034) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443580633) (lf 7010609514903689986084) (lf 16443580633) (lf 16443580633))) (node (node (lf 46732801155093) (lf 900799095143563280) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064487979) (lf 1080959576537169966) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 7674638242969750470664) (lf 15101272265) (lf 15101272265)) (node (lf 3490079) (lf 8781532987974186729532) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843104918) (lf 1008900880973791256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592317) (lf 8855337977568157040698) (lf 4362592317) (lf 4362592317)) (node (lf 6778560549) (lf 7010564465713276665868) (lf 6778560549) (lf 6778560549)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 918836583665713176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 927853678659469376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 6936723447322287325198) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 107212987432990) (lf 10403029131) (lf 10403029131)) (node (lf 11611234445) (lf 918821190502973470) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644899552838074382) (lf 950363984375562252) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211049) (lf 1098968479770247204) (lf 7584211049) (lf 7584211049))) (node (node (lf 44531361882121) (lf 1080987068958376032) (lf 44531361882121) (lf 44531361882121)) (node (lf 91882494649641645491191824) (lf 1008900880973955116) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728707) (lf 950363987596787772) (lf 1728707) (lf 1728707)) (node (lf 115457101795695841518534718) (lf 7010555475006696325162) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080595987) (lf 918813493921579024) (lf 2080595987) (lf 2080595987)) (node (lf 9224227824150619963546) (lf 109959619084340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021966727823514) (lf 7674485122781442850828) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 15637815463) (lf 1008918473160097816) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874249) (lf 7822338331533634011208) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 738678309751390228) (lf 15638241481) (lf 15638241481))) (node (node (lf 11610988683) (lf 107214061174830) (lf 11610988683) (lf 11610988683)) (node (lf 61026184060943) (lf 7822347315643144585246) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412365) (lf 116009483894820) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367650955440) (lf 855781796473192498) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 114909770817679) (lf 6346391609265000529936) (lf 114909770817679) (lf 114909770817679)) (node (lf 92487031301390908245950482) (lf 954857687458938924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974919) (lf 6936606350433440595976) (lf 974919) (lf 974919)) (node (lf 3449251) (lf 9002812845468741419056) (lf 3449251) (lf 3449251))) (node (node (lf 12684894363) (lf 918813497277120528) (lf 12684894363) (lf 12684894363)) (node (lf 1564735) (lf 1008908577555300406) (lf 1564735) (lf 1564735)) (node (lf 123709957996704) (lf 846764700271607820) (lf 123709957996704) (lf 123709957996704)) (lf 3244349))) (node (node (node (lf 13221798021) (lf 711647910458277904) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622626) (lf 7379472335485979164702) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1663051) (lf 8265096220299510841420) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 7674593213570546450452) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789794827) (lf 927848738104918074) (lf 43432789794827) (lf 43432789794827)) (node (lf 131404458762415) (lf 8855220876281263800364) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750363153) (lf 1004406082002976804) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662549) (lf 9002776810074652622884) (lf 16443662549) (lf 16443662549))) (node (node (lf 1204243) (lf 7600833256674315042832) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 837765196658720814) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023575) (lf 6936714436824497684488) (lf 2023575) (lf 2023575)) (node (lf 3277077) (lf 7674692309255023198258) (lf 3277077) (lf 3277077))) (node (node (lf 10551960982613777399830) (lf 1008893184392282136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705567) (lf 116556688949302) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 6494019602851450667020) (lf 1990887) (lf 1990887)) (lf 3539273))) (node (node (node (lf 13745036271621) (lf 1008885487811190800) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538393350187) (lf 1008893184392462366) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249052440094493409292) (lf 950367282642059272) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69826438094895) (lf 7674692292762348781588) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113810124955783) (lf 954873085252239432) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781505959783715618958) (lf 927836086473244716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724066449) (lf 950367284923760682) (lf 114912724066449) (lf 114912724066449)) (node (lf 135256306680024) (lf 8781496945983028166692) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 116558232961156) (lf 1008885487811067920) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558541550665770) (lf 8456159284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 761883) (lf 7231970428395444469768) (lf 761883) (lf 761883)) (node (lf 3227941) (lf 8781695117560772362300) (lf 3227941) (lf 3227941))) (node (node (lf 10805829777) (lf 95661806960664) (lf 10805829777) (lf 10805829777)) (node (lf 1597507) (lf 918836587021303866) (lf 1597507) (lf 1597507)) (node (lf 1876165) (lf 8560136003903971360780) (lf 1876165) (lf 1876165)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 109955995140120) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302198343) (lf 112158642372672) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 6936768483318561112078) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 1008913529518686238) (lf 11476787339) (lf 11476787339)) (node (lf 11611185293) (lf 1080950779504230430) (lf 11611185293) (lf 11611185293)) (node (lf 114912858267791) (lf 950362884998135822) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584161873) (lf 1071947981517602854) (lf 7584161873) (lf 7584161873))) (node (node (lf 10035389073414974177288) (lf 774698303697911824) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 132503030849681) (lf 7600959372857044434988) (lf 132503030849681) (lf 132503030849681)) (node (lf 64327135043605) (lf 1044957721713770556) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584096321) (lf 7010564482205951082538) (lf 7584096321) (lf 7584096321))) (node (node (lf 3959644171) (lf 1080943082922835984) (lf 3959644171) (lf 3959644171)) (node (lf 35738222026797) (lf 112158642372660) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 6272559594774731063308) (lf 794719) (lf 794719)) (lf 3277107))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 1450149) (lf 1080977167783411736) (lf 1450149) (lf 1450149)) (node (lf 110514274869385) (lf 7822347338732888768584) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974505) (lf 855771900063236116) (lf 1974505) (lf 1974505))) (node (node (lf 13758505101) (lf 13086752820) (lf 13758505101) (lf 13758505101)) (node (lf 61027123585067) (lf 8265096195010743402526) (lf 61027123585067) (lf 61027123585067)) (node (lf 62127843434569) (lf 116010289201200) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880243) (lf 882808891795603516) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697043081) (lf 711647910256951312) (lf 114908697043081) (lf 114908697043081)) (node (lf 16241868979) (lf 837765192095268910) (lf 16241868979) (lf 16241868979)) (node (lf 1777875) (lf 6936615357632695353352) (lf 1777875) (lf 1777875)) (node (lf 3293449) (lf 8560136023695180660784) (lf 3293449) (lf 3293449))) (node (node (lf 10805747853) (lf 8265096187314162008080) (lf 10805747853) (lf 10805747853)) (node (lf 69823350956091) (lf 112155286831158) (lf 69823350956091) (lf 69823350956091)) (node (lf 942181) (lf 1071944681640542220) (lf 942181) (lf 942181)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 107212047826960) (lf 4764803079) (lf 4764803079)) (node (lf 102816082665643) (lf 8855211861385427648542) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980235) (lf 1080976069211586636) (lf 13758980235) (lf 13758980235)) (node (lf 1925293) (lf 9002776801278559600660) (lf 1925293) (lf 1925293))) (node (node (lf 87420906365067) (lf 102263037575203) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 94562295382060) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858317001) (lf 1098994318561935396) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443547861) (lf 7231916400593078714404) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 783705503623921680) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 1008901980485582894) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 7674593206973476683784) (lf 5973385289) (lf 5973385289)) (node (lf 3424537) (lf 9002866889763781591090) (lf 3424537) (lf 3424537))) (node (node (lf 88521357615247) (lf 94561490010136) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216607263) (lf 918836583665762362) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990851) (lf 7674611223571009454092) (lf 1990851) (lf 1990851)) (lf 3539277))) (node (node (node (lf 110510650499207) (lf 107212048416784) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538124898317) (lf 86865714003998) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027432133) (lf 950340894631034892) (lf 14027432133) (lf 14027432133)) (node (lf 132507192090799) (lf 7674701299961603538964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7600842263877932630150) (lf 927853686511222860) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189365777) (lf 94566456148012) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353737) (lf 1071972721200316458) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056427) (lf 8560145024297365651492) (lf 2056427) (lf 2056427))) (node (node (lf 2080563219) (lf 79169132609552) (lf 2080563219) (lf 2080563219)) (node (lf 105016045559979) (lf 102263037575220) (lf 105016045559979) (lf 105016045559979)) (node (lf 614427) (lf 8560145008904202862600) (lf 614427) (lf 614427)) (node (lf 3162407) (lf 8560226103384309628990) (lf 3162407) (lf 3162407))) (node (node (lf 123156108132496) (lf 95665967710232) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663171) (lf 8265096210403906191418) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 8560145011103226118156) (lf 15369543845) (lf 15369543845)) (lf 3539287))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 131948911951896) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 1080966173606936634) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 747685508603494414) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490069641) (lf 113262784528408) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 837756396404949022) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 950352989259120652) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 765702107344224292) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9346855575561) (lf 954876383787122766) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 8264979109117012951084) (lf 35737416605713) (lf 35737416605713)) (node (lf 8265082710607389065360) (lf 950367285326413872) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16846332093) (lf 7010609516003201613862) (lf 16846332093) (lf 16846332093))) (node (node (lf 1261021641035644936) (lf 7379535378184181071888) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015911211163) (lf 123151745286196) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826971) (lf 8560226073697495678984) (lf 1826971) (lf 1826971)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 131948912050200) (lf 15503581351) (lf 15503581351)) (node (lf 13893165191) (lf 1008922871206674496) (lf 13893165191) (lf 13893165191)) (node (lf 1621357445551784008) (lf 7674692289463813898254) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1155085) (lf 94562496806956) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 8265042151815214858270) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297862) (lf 116009215361044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194321) (lf 1071950180540858410) (lf 16175194321) (lf 16175194321))) (node (node (lf 88520417992845) (lf 900799095143333904) (lf 88520417992845) (lf 88520417992845)) (node (lf 1080961229026328720) (lf 8265060173910305767468) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1098997070630109380) (lf 1004417079266902084) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3219847) (lf 8781496949281563050026) (lf 3219847) (lf 3219847))) (node (node (lf 10671579283) (lf 8265042144118633463824) (lf 10671579283) (lf 10671579283)) (node (lf 1423172670715281452) (lf 1008922871206674484) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1827023) (lf 7674512144379207122956) (lf 1827023) (lf 1827023)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (node (lf 15637815433) (lf 123153758814232) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035209) (lf 8855392028460266979400) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958123) (lf 6567779561946705330196) (lf 1958123) (lf 1958123))) (node (node (lf 7527046280383705464964) (lf 112163272884278) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510375) (lf 1080950780444147742) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395977) (lf 950352990869733412) (lf 53331750395977) (lf 53331750395977)) (node (lf 64328208916533) (lf 6936723459416915230756) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 114909770817673) (lf 711647914417700880) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538661834773) (lf 1080959575597154350) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728711) (lf 7010429355525432049672) (lf 1728711) (lf 1728711)) (node (lf 3375377) (lf 8781505959779352690736) (lf 3375377) (lf 3375377))) (node (node (lf 103364831690900) (lf 1080943083862753296) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823350956079) (lf 1080973869248479286) (lf 69823350956079) (lf 69823350956079)) (node (lf 876611) (lf 6936714439023520940044) (lf 876611) (lf 876611)) (lf 3195205))) (node (node (node (lf 13355786375) (lf 107212047908880) (lf 13355786375) (lf 13355786375)) (node (lf 837765199746654346) (lf 783713200876404766) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679437) (lf 1080977168723214414) (lf 1679437) (lf 1679437)) (node (lf 1876141) (lf 9002803822876323872788) (lf 1876141) (lf 1876141))) (node (node (lf 113809185431687) (lf 113262784528448) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458746023) (lf 1008900880973856812) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178595529) (lf 1004406082137194534) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023655) (lf 7010564478907416199204) (lf 2023655) (lf 2023655))) (node (node (lf 46730922074131) (lf 79168461504528) (lf 46730922074131) (lf 46730922074131)) (node (lf 1531963) (lf 954858786970566702) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 6936768480020026228744) (lf 15101272277) (lf 15101272277)) (node (lf 3408159) (lf 9002866895261339729980) (lf 3408159) (lf 3408159))) (node (node (lf 105014032031887) (lf 918828887084204056) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015844126878) (lf 102263037624378) (lf 105015844126878) (lf 105015844126878)) (node (lf 7047258149) (lf 7674638245168773726220) (lf 7047258149) (lf 7047258149)) (lf 3539279)))) (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 10773348927599370608674) (lf 131948911968280) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377247941) (lf 1008916274136809536) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 1071944681774759950) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 13087260696) (lf 2885787659) (lf 2885787659)) (node (lf 11611234469) (lf 8855274911780210950174) (lf 11611234469) (lf 11611234469)) (node (lf 100948774286038799349235726) (lf 1004400582834143244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317645164718) (lf 855774099891798052) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 44531361898505) (lf 1008922877850550356) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132681342992) (lf 918828887084367916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8855446076609772716176) (lf 1071979318672736304) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523833455) (lf 8781496947082539794470) (lf 8523833455) (lf 8523833455))) (node (node (lf 1261056275853262856) (lf 8855274904083629555728) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 7010609527555859234970) (lf 927851479636181044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056395) (lf 6051171644292049518604) (lf 2056395) (lf 2056395)) (lf 3260715))) (node (node (node (lf 872488965) (lf 3195253) (lf 872488965) (lf 872488965)) (node (lf 1368229) (lf 109959619084312) (lf 1368229) (lf 1368229)) (node (lf 57729796874309) (lf 123153758814272) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 8781505941087655018510) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017446539126980612) (lf 1008913530458210348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 8265060166213724373022) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092016033906830) (lf 950357387842568212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175145169) (lf 882802294725836848) (lf 16175145169) (lf 16175145169))) (node (node (lf 97316511015049) (lf 1008885487810838544) (lf 97316511015049) (lf 97316511015049)) (node (lf 32439150206995) (lf 927836089694666796) (lf 32439150206995) (lf 32439150206995)) (node (lf 729159) (lf 720652915320127496) (lf 729159) (lf 729159)) (node (lf 3285391) (lf 9002866885365735079978) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 7822338300747308433424) (lf 12550627467) (lf 12550627467)) (node (lf 12685107373) (lf 123153758814260) (lf 12685107373) (lf 12685107373)) (node (lf 123709622460577) (lf 765699906978791436) (lf 123709622460577) (lf 123709622460577)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3211649) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 774706000950558750) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262138234951729288) (lf 7822347340931912024140) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 9002749779680795328532) (lf 16846282987) (lf 16846282987))) (node (node (lf 25840603766799) (lf 107214866481210) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155303) (lf 7379481350381815316524) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395921) (lf 950357388916310052) (lf 53331750395921) (lf 53331750395921)) (node (lf 1675403389523623988) (lf 7010528450110397169700) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 7674638256168252850316) (lf 6862963493724590800912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412501) (lf 95665967775790) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023647) (lf 792721504474628104) (lf 2023647) (lf 2023647)) (node (lf 3178773) (lf 9002947953457562779696) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 900806791724777496) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 1080977167783411766) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990885) (lf 9002749775282748817420) (lf 1990885) (lf 1990885)) (lf 3375433))) (node (node (node (lf 7305658333200028598407) (lf 954842291477438480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422538) (lf 900806791724957726) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 100344237589254090412032012) (lf 1080987064327864416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574799) (lf 9002812830075578630164) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 96217938911371) (lf 13087260736) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 94562295398444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595473) (lf 950357389318963242) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007273) (lf 7231970443788607258660) (lf 2007273) (lf 2007273))) (node (node (lf 10182981059645083369476) (lf 918813493921480720) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 67624059232307) (lf 4295409716) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843417) (lf 6936777487219280986120) (lf 1843417) (lf 1843417)) (node (lf 3522847) (lf 8560226102284798001212) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627843104910) (lf 1080958476085461016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592305) (lf 900822188511789114) (lf 4362592305) (lf 4362592305)) (node (lf 1908965) (lf 7010609501709550452748) (lf 1908965) (lf 1908965)) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 1008908577555300376) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 954875276826345536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 7010510423617259749390) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 900827138461597726) (lf 11476770955) (lf 11476770955)) (node (lf 12685025453) (lf 927828389891932190) (lf 12685025453) (lf 12685025453)) (node (lf 114912858300615) (lf 1098994316951322636) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856913457) (lf 765703206855852070) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44533509398541) (lf 123158389571680) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879702701) (lf 1080958476085624876) (lf 11879702701) (lf 11879702701)) (node (lf 1990867) (lf 882808886628220988) (lf 1990867) (lf 1990867)) (node (lf 8523751521) (lf 7674638261661448142890) (lf 8523751521) (lf 8523751521))) (node (node (lf 2080595979) (lf 927820693310537744) (lf 2080595979) (lf 2080595979)) (node (lf 9224218816401005428890) (lf 927853678659469364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321749) (lf 720657313635139596) (lf 6510321749) (lf 6510321749)) (lf 3162419))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 1368201) (lf 1080976068271767576) (lf 1368201) (lf 1368201)) (node (lf 99135164195684672269221896) (lf 8265060189303468556360) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908965) (lf 765699907515662356) (lf 1908965) (lf 1908965))) (node (node (lf 13758472331) (lf 1008913530592428078) (lf 13758472331) (lf 13758472331)) (node (lf 34637770743847) (lf 8265069173412979130398) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434573) (lf 122606553661476) (lf 62127843434573) (lf 62127843434573)) (node (lf 1990771) (lf 936846589766008882) (lf 1990771) (lf 1990771))) (node (node (lf 114910844559503) (lf 711647909451644944) (lf 114910844559503) (lf 114910844559503)) (node (lf 92487031319405306755432466) (lf 8855446056262632734764) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 581655) (lf 7674476113383164837896) (lf 581655) (lf 581655)) (node (lf 3547567) (lf 7010609521500759752752) (lf 3547567) (lf 3547567))) (node (node (lf 10403094669) (lf 7822347307946563190800) (lf 10403094669) (lf 10403094669)) (node (lf 35738356244535) (lf 1080966172666970166) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976446263456) (lf 882793497290637324) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3350935))) (node (node (node (lf 1105927) (lf 878288798419763216) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 7527046288075924013086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 8855392030659290234956) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 6494019607249497178132) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794823) (lf 954870335869190202) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403519221903) (lf 783720901618548780) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843385361) (lf 950363985986175012) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007269) (lf 6567833613938326896676) (lf 2007269) (lf 2007269))) (node (node (lf 3422724115) (lf 7822194185559232315408) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 900815587818078254) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002143725928598) (lf 7010501413119470108680) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293461) (lf 8560136024794692288562) (lf 3293461) (lf 3293461))) (node (node (lf 10551960982613777399822) (lf 1080950779503951896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638307647519) (lf 1080987063388209206) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 6567806579146423091212) (lf 1892547) (lf 1892547)) (lf 3375437))) (node (node (node (lf 40133852274697) (lf 1008913528579162128) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 1080950779504132126) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432139) (lf 950373879711924232) (lf 14027432139) (lf 14027432139)) (node (lf 110621361578709332567834670) (lf 8560136008302017871892) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 113811198828687) (lf 1008916280780783688) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 954857684640120876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 950373881993625642) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056315) (lf 9002857874867945439268) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1080943082922737680) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 102258876825652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 680011) (lf 7674692286165279014920) (lf 680011) (lf 680011)) (node (lf 3260709) (lf 7674728344649111994430) (lf 3260709) (lf 3260709))) (node (node (lf 15100813471) (lf 900815587817930776) (lf 15100813471) (lf 15100813471)) (node (lf 565315) (lf 8265069188806141919290) (lf 565315) (lf 565315)) (node (lf 1876133) (lf 8781496932788888633356) (lf 1876133) (lf 1876133)) (lf 3408215)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109418018) (lf 112155286831128) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893181639) (lf 954876376337989696) (lf 13893181639) (lf 13893181639)) (node (lf 1621357445551800420) (lf 7010555459613533536270) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624270987) (lf 1080971123556745246) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 86869874835486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 1004406080526581774) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584161841) (lf 792727003643379754) (lf 7584161841) (lf 7584161841))) (node (node (lf 10035389090457605750796) (lf 79168327057424) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879686289) (lf 7822320301741961707564) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 1071972722408276028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 211113749512256) (lf 7010609518202224869418) (lf 211113749512256) (lf 211113749512256))) (node (node (lf 1302683) (lf 79173293441040) (lf 1302683) (lf 1302683)) (node (lf 33539064504365) (lf 954876376337989684) (lf 33539064504365) (lf 33539064504365)) (node (lf 778319) (lf 6493920523659648335884) (lf 778319) (lf 778319)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 1351817) (lf 113258154016792) (lf 1351817) (lf 1351817)) (node (lf 114912455614601) (lf 8265069196502723313736) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145161) (lf 882793497827508244) (lf 16175145161) (lf 16175145161))) (node (node (lf 112711552868493) (lf 123158389325876) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810447) (lf 8855392005370522796062) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523123217) (lf 122607358967856) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 936852087324147772) (lf 16846315699) (lf 16846315699))) (node (node (lf 97317584773261) (lf 7379409277394614468624) (lf 97317584773261) (lf 97317584773261)) (node (lf 16241811602) (lf 95661807009838) (lf 16241811602) (lf 16241811602)) (node (lf 1827033) (lf 7674485120582419595272) (lf 1827033) (lf 1827033)) (node (lf 3244301) (lf 8781496952580097933360) (lf 3244301) (lf 3244301))) (node (node (lf 12684894357) (lf 8855391997673941401616) (lf 12684894357) (lf 12684894357)) (node (lf 35738356211759) (lf 116553870213174) (lf 35738356211759) (lf 35738356211759)) (node (lf 827459) (lf 1098966279404814348) (lf 827459) (lf 827459)) (lf 3473729))) (node (node (node (lf 2617368583) (lf 837748700024881168) (lf 2617368583) (lf 2617368583)) (node (lf 129204361732267) (lf 774706005782396958) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772278987) (lf 8265096221399022469198) (lf 15772278987) (lf 15772278987)) (node (lf 1974501) (lf 6567833605142233874452) (lf 1974501) (lf 1974501))) (node (node (lf 96216999387275) (lf 102263037648954) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904783) (lf 900814488306352172) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085573325) (lf 1099000915631702052) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 7674638258362913259556) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 6862972500923845558288) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 1080959575597252654) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973385241) (lf 6936741458422261956616) (lf 5973385241) (lf 5973385241)) (node (lf 3473689) (lf 7231979464182001549372) (lf 3473689) (lf 3473689))) (node (node (lf 105014166282395) (lf 94561624227864) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911243935) (lf 927843783054721082) (lf 105015911243935) (lf 105015911243935)) (node (lf 1089999768121016514) (lf 9002776796880513089548) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3359055))) (node (node (node (lf 13490004103) (lf 107212987154456) (lf 13490004103) (lf 13490004103)) (node (lf 33538393350181) (lf 918821190502891550) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 1004384090159480844) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058063) (lf 8560145015501272629268) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7600842271574581174410) (lf 954875284275494988) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 62125695688749) (lf 837764092986343468) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085524113) (lf 1098994318964588586) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056379) (lf 9002866882067200196644) (lf 2056379) (lf 2056379))) (node (node (lf 3691241495) (lf 954842291477331984) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648939) (lf 109955995140148) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007643) (lf 8781505937789120135176) (lf 1007643) (lf 1007643)) (node (lf 3211559) (lf 9002947961154144174142) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 4295393304) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 8855392020763685584954) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8781505939988143390732) (lf 1892455) (lf 1892455)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 29140078338053) (lf 8456142872) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747322053) (lf 918844280247222336) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 792721504877281294) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 116561319460888) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686315) (lf 7379535385880762466334) (lf 11879686315) (lf 11879686315)) (node (lf 61028331806735) (lf 950356287794053132) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 792723705108496420) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175854093) (lf 1008919579315667022) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446957) (lf 8855274919476792344620) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855378520966094717072) (lf 1004410480854859824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056381) (lf 7231970444888118886438) (lf 2056381) (lf 2056381))) (node (node (lf 10330573011789929414664) (lf 7527109330774125920272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 131948912050228) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728715) (lf 8781587002582412951560) (lf 1728715) (lf 1728715)) (lf 3162411))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 8456241176) (lf 15503515783) (lf 15503515783)) (node (lf 15503777927) (lf 1080980466318344256) (lf 15503777927) (lf 15503777927)) (node (lf 16175145191) (lf 8560136005003482988558) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740152582149) (lf 107213926957100) (lf 24740152582149) (lf 24740152582149)) (node (lf 61026184060971) (lf 8855337962174994251806) (lf 61026184060971) (lf 61026184060971)) (node (lf 8191291231262545068174) (lf 950349691261059092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194289) (lf 1098971778305130538) (lf 16175194289) (lf 16175194289))) (node (node (lf 97316511015053) (lf 918813493921251344) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 8855355984270085161004) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 1044951125180874820) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227907) (lf 9002857878166480322602) (lf 3227907) (lf 3227907))) (node (node (lf 10671579275) (lf 8855337954478412857360) (lf 10671579275) (lf 10671579275)) (node (lf 1423171021246464044) (lf 1080980466318344244) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1826975) (lf 8559955859918876213260) (lf 1826975) (lf 1826975)) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 1908873) (lf 131949851967512) (lf 1908873) (lf 1908873)) (node (lf 8560262142083443769540) (lf 954873080621727816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056427) (lf 6936714443421567451156) (lf 2056427) (lf 2056427))) (node (node (lf 1171471) (lf 123158389325878) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 783720896652492844) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843418185) (lf 1004396186398179364) (lf 62127843418185) (lf 62127843418185)) (node (lf 1675403390463279188) (lf 6494019616045590200356) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 114910844690577) (lf 6420241635954756255760) (lf 114910844690577) (lf 114910844690577)) (node (lf 64325524299827) (lf 95665967759406) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023635) (lf 7674512142180183867400) (lf 2023635) (lf 2023635)) (node (lf 3440913) (lf 9002866888664269963312) (lf 3440913) (lf 3440913))) (node (node (lf 103364831690892) (lf 774706000279355416) (lf 103364831690892) (lf 103364831690892)) (node (lf 69823350956063) (lf 109959619084342) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 7010501415318493364236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 918841536031588368) (lf 10134610055) (lf 10134610055)) (node (lf 1053944579064430763) (lf 783713205037154334) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 42336231399437) (lf 8855446078252865290324) (lf 42336231399437) (lf 42336231399437)) (node (lf 1679533) (lf 6936777493816350752788) (lf 1679533) (lf 1679533))) (node (node (lf 96217938927759) (lf 116561319460928) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 1080958476085526572) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858284177) (lf 1004407181648838694) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023669) (lf 7674647265562168016932) (lf 2023669) (lf 2023669))) (node (node (lf 29138736029701) (lf 837748699420852240) (lf 29138736029701) (lf 29138736029701)) (node (lf 34638710399027) (lf 8855446057362144362542) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 7010555456314998652936) (lf 14564368585) (lf 14564368585)) (node (lf 3440927) (lf 7674728343549600366652) (lf 3440927) (lf 3440927))) (node (node (lf 105014031999119) (lf 927836086473162776) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819218590) (lf 7600959380553625829434) (lf 12819218590) (lf 12819218590)) (node (lf 7852564549) (lf 8560081960708442816524) (lf 7852564549) (lf 7852564549)) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 8456159256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167502018) (lf 1080973869248479296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 6936714440123032567822) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885804043) (lf 107212987334686) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059277) (lf 837756400565698590) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 950362884863918092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1076488969238724782) (lf 882795697656070180) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 44533509398543) (lf 1080980471888609364) (lf 44533509398543) (lf 44533509398543)) (node (lf 11216124835161333678124) (lf 927836086473326636) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 696403) (lf 950362887414054962) (lf 696403) (lf 696403)) (node (lf 8523800687) (lf 6567833617236861780010) (lf 8523800687) (lf 8523800687))) (node (node (lf 1261056275853246472) (lf 837748703984304144) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9224227824150620029098) (lf 1008916274136809524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1663131) (lf 6493893502061884063756) (lf 1663131) (lf 1663131)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 927853678659469336) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 131949851967552) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908967) (lf 7674728318260832927758) (lf 1908967) (lf 1908967))) (node (node (lf 9887797121270128132100) (lf 107213927465004) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637904994319) (lf 8855355976573503766558) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 950362885400789012) (lf 1712209) (lf 1712209)) (node (lf 16175145137) (lf 1071953479075741744) (lf 16175145137) (lf 16175145137))) (node (node (lf 114908697059465) (lf 1080943082922508304) (lf 114908697059465) (lf 114908697059465)) (node (lf 92484965266054652776169490) (lf 8265096202707324796972) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 729111) (lf 6051162634893771505672) (lf 729111) (lf 729111)) (node (lf 3293443) (lf 8781587021274110623786) (lf 3293443) (lf 3293443))) (node (node (lf 10805797013) (lf 8265060158517142978576) (lf 10805797013) (lf 10805797013)) (node (lf 1548475) (lf 131949851967540) (lf 1548475) (lf 1548475)) (node (lf 123709958062288) (lf 792721504743063564) (lf 123709958062288) (lf 123709958062288)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 13087260707) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 6862963501421172195358) (lf 58827026571307) (lf 58827026571307)) (node (lf 8560262142083443769480) (lf 8265069198701746569292) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 6494001592850987663380) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 900827140340645946) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403519221927) (lf 7822203208151649861676) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 1004400584444756004) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007283) (lf 7674611236765148987428) (lf 2007283) (lf 2007283))) (node (node (lf 7674638256168252850312) (lf 774698305040252944) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33538661720085) (lf 837765192497971246) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023623) (lf 846764700003172360) (lf 2023623) (lf 2023623)) (node (lf 3195157) (lf 7010609522600271380530) (lf 3195157) (lf 3195157))) (node (node (lf 17044242358287) (lf 918821190502694936) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576082975) (lf 1008922871206674486) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876163) (lf 6936723446222775697420) (lf 1876163) (lf 1876163)) (lf 3424585))) (node (node (node (lf 1122313) (lf 954870333050617872) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 918821190502875166) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 950352988990685192) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574767) (lf 7010609506107596963860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113810124955787) (lf 918844288233209928) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781442908838841073806) (lf 900814488306368556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 950362886877184042) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007257) (lf 7674692301558441803812) (lf 2007257) (lf 2007257))) (node (node (lf 14295408787) (lf 927820693310439440) (lf 14295408787) (lf 14295408787)) (node (lf 34638576115755) (lf 123151745204276) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777865) (lf 7674647250169005228040) (lf 1777865) (lf 1777865)) (node (lf 3178789) (lf 8781587031169715273788) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843072142) (lf 94566456066072) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362575921) (lf 8265060181606887161914) (lf 4362575921) (lf 4362575921)) (node (lf 15638241477) (lf 7231970430594467725324) (lf 15638241477) (lf 15638241477)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 125355869642884) (lf 1080966172666970136) (lf 125355869642884) (lf 125355869642884)) (node (lf 8412670172895966150788) (lf 1008918473160097856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 6936741461720796839950) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 918841536971112478) (lf 13624254603) (lf 13624254603)) (node (lf 11879686285) (lf 954849988058808350) (lf 11879686285) (lf 11879686285)) (node (lf 131405666967755) (lf 950352989393338382) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211025) (lf 792724804620124198) (lf 7584211025) (lf 7584211025))) (node (node (lf 44533509398537) (lf 131954482593904) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702673) (lf 94566456229932) (lf 11879702673) (lf 11879702673)) (node (lf 1728659) (lf 950373883201585212) (lf 1728659) (lf 1728659)) (node (lf 8523751489) (lf 8560081977201117233194) (lf 8523751489) (lf 8523751489))) (node (node (lf 3959676955) (lf 954842291477413904) (lf 3959676955) (lf 3959676955)) (node (lf 1548349) (lf 1008918473160097844) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 6051198665889813790732) (lf 6510321741) (lf 6510321741)) (lf 3195187))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 1908903) (lf 112158642372632) (lf 1908903) (lf 1908903)) (node (lf 99135754527527676485877768) (lf 8855355999663247949896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241481) (lf 792721505279934484) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731940485) (lf 1080971124630487086) (lf 9731940485) (lf 9731940485)) (node (lf 25841409253391) (lf 8855364983772758523934) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523155985) (lf 116009886548010) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 1098976176351641650) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 711647909585862672) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213598867) (lf 1008900882987483180) (lf 133603213598867) (lf 133603213598867)) (node (lf 974871) (lf 720654014831771656) (lf 974871) (lf 974871)) (node (lf 3178761) (lf 7231970450385677025328) (lf 3178761) (lf 3178761))) (node (node (lf 12684845205) (lf 8265069165716397735952) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244527) (lf 102263037575222) (lf 35738356244527) (lf 35738356244527)) (node (lf 843877) (lf 936836692819181580) (lf 843877) (lf 843877)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 878297594512916496) (lf 1006706695) (lf 1006706695)) (node (lf 90068884532266470469812234) (lf 7822194193255813709854) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893214411) (lf 954875279644983372) (lf 13893214411) (lf 13893214411)) (node (lf 1974507) (lf 7010528441314304147476) (lf 1974507) (lf 1974507))) (node (node (lf 43433863667727) (lf 1008913531397734458) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904807) (lf 94561624293420) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192721) (lf 950373881590972452) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007253) (lf 6936768495413189017636) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 774698309201002512) (lf 10134659219) (lf 10134659219)) (node (lf 11363464594523139899412) (lf 927837185984954414) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1777753) (lf 7674584199774221926408) (lf 1777753) (lf 1777753)) (node (lf 3375385) (lf 9002857882564526833714) (lf 3375385) (lf 3375385))) (node (node (lf 10551960982613777367054) (lf 86869874556952) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216672815) (lf 131949851967542) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 6936741460621285212172) (lf 1990891) (lf 1990891)) (lf 3391821))) (node (node (node (lf 9740205138888510980100) (lf 1080971122617221136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898341) (lf 86869874737182) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980293) (lf 936823495659749384) (lf 13758980293) (lf 13758980293)) (node (lf 110620845065368920025317422) (lf 9002857866071852417044) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6420178585566483398790) (lf 1080973874818842696) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 1008900880973873196) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1004417077522071594) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523833403) (lf 7231979450987862016036) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080579607) (lf 79173293342736) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550600218) (lf 1008908577555300404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 679963) (lf 7231979435594699227144) (lf 679963) (lf 679963)) (node (lf 3309861) (lf 8560172060188781084734) (lf 3309861) (lf 3309861))) (node (node (lf 123705863954577) (lf 927837185984806936) (lf 123705863954577) (lf 123705863954577)) (node (lf 1614019) (lf 8855364999165921312826) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 9002857861673805905932) (lf 16443547845) (lf 16443547845)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 113254932676632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503794375) (lf 1008919572671742016) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 7674638246268285353998) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476885643) (lf 107212987940894) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 7527172388865490616350) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 1004407180038225934) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 846770199171924010) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035389090457605750792) (lf 79168461275152) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16174686381) (lf 8265042159511796252716) (lf 16174686381) (lf 16174686381)) (node (lf 102762089264516544363790356) (lf 1071979319478042684) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3162371) (lf 7231970447087142141994) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 7527172381168909221904) (lf 1269907) (lf 1269907)) (node (lf 35738221977645) (lf 1008919572671742004) (lf 35738221977645) (lf 35738221977645)) (node (lf 1040479) (lf 6567707499954620760076) (lf 1040479) (lf 1040479)) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 1908901) (lf 1080980466318344216) (lf 1908901) (lf 1908901)) (node (lf 119311039013061) (lf 8855365006862502707272) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908937) (lf 1098966279941685268) (lf 1908937) (lf 1908937))) (node (node (lf 11610988677) (lf 13087260724) (lf 11610988677) (lf 11610988677)) (node (lf 61027123585063) (lf 954849990877544478) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192783) (lf 116010423418930) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 1044938478381236284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817677) (lf 7526983229984559317008) (lf 114909770817677) (lf 114909770817677)) (node (lf 133053390676114) (lf 900815587817979950) (lf 133053390676114) (lf 133053390676114)) (node (lf 1777863) (lf 6051198663690790535176) (lf 1777863) (lf 1777863)) (node (lf 3293453) (lf 9002857881465015205936) (lf 3293453) (lf 3293453))) (node (node (lf 12684894349) (lf 954842294296150032) (lf 12684894349) (lf 12684894349)) (node (lf 35738356211743) (lf 123151745286198) (lf 35738356211743) (lf 35738356211743)) (node (lf 876647) (lf 6272631652368769122316) (lf 876647) (lf 876647)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 878304191582781456) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 783713200071098398) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893197963) (lf 8855392031758801862734) (lf 13893197963) (lf 13893197963)) (node (lf 1974477) (lf 6936768486617095995412) (lf 1974477) (lf 1974477))) (node (node (lf 113809185431691) (lf 107214866989114) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458746027) (lf 918828887084269612) (lf 131404458746027) (lf 131404458746027)) (node (lf 132505178595533) (lf 950352991003951142) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986896951) (lf 8560081973902582349860) (lf 7986896951) (lf 7986896951))) (node (node (lf 7748434236364146507923) (lf 7822203192758487072784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 95665967857710) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288969) (lf 7010528434717234380808) (lf 6510288969) (lf 6510288969)) (node (lf 3490073) (lf 7674701321951836094524) (lf 3490073) (lf 3490073))) (node (node (lf 88521357582479) (lf 837764092583575576) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015844126878) (lf 954865381221597242) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876069) (lf 6567833600744187363340) (lf 1876069) (lf 1876069)) (lf 3408207))) (node (node (node (lf 9731907717) (lf 13086670872) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 954849988058726430) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432077) (lf 122606285062156) (lf 14027432077) (lf 14027432077)) (node (lf 132507192058031) (lf 9002866873271107174420) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600842271574581174406) (lf 1008918479804039244) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 35737416622097) (lf 7379535393577343860780) (lf 35737416622097) (lf 35737416622097)) (node (lf 132505178546321) (lf 950362887279837232) (lf 132505178546321) (lf 132505178546321)) (node (lf 16846315707) (lf 6936741474914936373286) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671546515) (lf 1008885487811084304) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648923) (lf 112155286831156) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608356753915930) (lf 9002866866674037407752) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227943)) (node (node (lf 319523) (lf 112155286732824) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 954865384040333370) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 9002866868873060663308) (lf 7449944167) (lf 7449944167)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 4295409688) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 927851479636181056) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 846764700405825550) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 123158389325848) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 7527109338470707314718) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197523471) (lf 1004399483322499084) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855513644349823500462) (lf 801730904363253796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361898509) (lf 1080977173353726030) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695672337) (lf 837764097147093036) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906966672) (lf 1004417077924724784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007229) (lf 7674692302657953431590) (lf 2007229) (lf 2007229))) (node (node (lf 1261056275853262868) (lf 7822257235954015617040) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 102816351084699) (lf 8456241204) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056403) (lf 9002947931467330224136) (lf 2056403) (lf 2056403)) (lf 3195179))) (node (node (node (lf 873778601320824964) (lf 3482023) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 127005338427527) (lf 927851479636181016) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 116556688949312) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 8781496933888400261134) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217707533) (lf 1008900880973791267) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637904994343) (lf 900806795349000222) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 1004392886789505044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074449) (lf 801737501433020464) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059469) (lf 927820693310210064) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439284441139) (lf 918828890439909420) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098997070630109332) (lf 5239505895649074839560) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3252619) (lf 7231979454286396899370) (lf 3252619) (lf 3252619))) (node (node (lf 12550660251) (lf 900799098767605776) (lf 12550660251) (lf 12550660251)) (node (lf 1423172670715232300) (lf 116556688949300) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1843297) (lf 9002677717688710758412) (lf 1843297) (lf 1843297)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881714614408) (lf 6420241643651337650206) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7969930299079227113608) (lf 8855446071655795523656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925323) (lf 7010501419716539875348) (lf 1925323) (lf 1925323))) (node (node (lf 17043571204107) (lf 131954482479158) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318524510351) (lf 6862972516317008347180) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388905489) (lf 950356289404665892) (lf 44535388905489) (lf 44535388905489)) (node (lf 1675403390463279156) (lf 6567806592340562624548) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 6493974569610265067656) (lf 774698304234946576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 29140480991253) (lf 837765192095285294) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728663) (lf 738678308946083848) (lf 1728663) (lf 1728663)) (node (lf 3457297) (lf 7674728336952530599984) (lf 3457297) (lf 3457297))) (node (node (lf 103364428988556) (lf 86864908501016) (lf 103364428988556) (lf 103364428988556)) (node (lf 34638576148527) (lf 1080976068271767606) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892581) (lf 7674584201973245181964) (lf 1892581) (lf 1892581)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 927848735286345744) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 86865042898974) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388872717) (lf 1008922873220038740) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992568731861164) (lf 7010564470111323176980) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 113810124972175) (lf 123158389325888) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458745999) (lf 94566456131628) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353743) (lf 950356289807319082) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023657) (lf 9002812838871671652388) (lf 2023657) (lf 2023657))) (node (node (lf 46730922074117) (lf 79169132593168) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638710399019) (lf 1008901982499110958) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777877) (lf 7231916385199915925512) (lf 1777877) (lf 1777877)) (node (lf 3473695) (lf 8560172059089269456956) (lf 3473695) (lf 3473695))) (node (node (lf 8191075032088930599054) (lf 954857684640038936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356260913) (lf 8265042167208377647162) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852564517) (lf 9002803818478277361676) (lf 7852564517) (lf 7852564517)) (lf 3375445)))) (node (node (node (node (lf 548875) (lf 3539297) (lf 548875) (lf 548875)) (node (lf 10773348927598900822020) (lf 102258876825624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7822338331541218279556) (lf 109959619084352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 7010501416418004992014) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 878304192522305566) (lf 9597722763) (lf 9597722763)) (node (lf 12684992683) (lf 900806791725056030) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929432590) (lf 1004406080392364044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 936838893184614436) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 116561319805012) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124826914795126800) (lf 954857684640202796) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1745107) (lf 1004406082942500914) (lf 1745107) (lf 1745107)) (node (lf 8523735103) (lf 6936768498711723900970) (lf 8523735103) (lf 8523735103))) (node (node (lf 1269787) (lf 900799095143661584) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1080973869248479284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056347) (lf 6936615359831718608908) (lf 2056347) (lf 2056347)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3309941) (lf 2483101701) (lf 2483101701)) (node (lf 1450151) (lf 954875276826345496) (lf 1450151) (lf 1450151)) (node (lf 57729259970569) (lf 7600977402648716738632) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 8781695092272004923406) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731940491) (lf 107214061076526) (lf 9731940491) (lf 9731940491)) (node (lf 61027123601455) (lf 918821193858514974) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523156041) (lf 1004406080929234964) (lf 44535523156041) (lf 44535523156041)) (node (lf 16174948529) (lf 1098975076840013872) (lf 16174948529) (lf 16174948529))) (node (node (lf 97317584773263) (lf 79173293113360) (lf 97317584773263) (lf 97317584773263)) (node (lf 92487031319406406334308386) (lf 8855392013067104190508) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 680007) (lf 6493884492663606050824) (lf 680007) (lf 680007)) (node (lf 3318163) (lf 7010564485504485965872) (lf 3318163) (lf 3318163))) (node (node (lf 10805797005) (lf 8855355968876922372112) (lf 10805797005) (lf 10805797005)) (node (lf 1548461) (lf 102258876825654) (lf 1548461) (lf 1548461)) (node (lf 123709958062240) (lf 801728703997820940) (lf 123709958062240) (lf 123709958062240)) (lf 3178813))) (node (node (node (lf 13221666949) (lf 79169333690384) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 774706001621647390) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443753096) (lf 8855365009061525962828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 7010510426915794632724) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863553039) (lf 918841538850160698) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155279) (lf 8264925065921484406828) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 950362886474530852) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662549) (lf 8560054952304818077732) (lf 16443662549) (lf 16443662549))) (node (node (lf 7674638256168252833928) (lf 7527046280379342618640) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64325524299813) (lf 8264979110216524578862) (lf 64325524299813) (lf 64325524299813)) (node (lf 1630359) (lf 936836692550746120) (lf 1630359) (lf 1630359)) (node (lf 3227925) (lf 7231970451485188653106) (lf 3227925) (lf 3227925))) (node (node (lf 10551960965571011592206) (lf 954849988058529816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216705583) (lf 1080980466318344246) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925351) (lf 7010510422517748121612) (lf 1925351) (lf 1925351)) (lf 3457353))) (node (node (node (lf 40133852209159) (lf 1008885487810928656) (lf 40133852209159) (lf 40133852209159)) (node (lf 26941055131685) (lf 954849988058710046) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052440094493458444) (lf 950362884595482632) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129856700463) (lf 7231970434992514236436) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911367) (lf 927851487487967304) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651726) (lf 918828887084285996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579145) (lf 1004406082405629994) (lf 132505178579145) (lf 132505178579145)) (node (lf 1908953) (lf 8560136017098110894116) (lf 1908953) (lf 1908953))) (node (node (lf 14295408773) (lf 954842291477315600) (lf 14295408773) (lf 14295408773)) (node (lf 94902964506261946789871642) (lf 131948911968308) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 761931) (lf 7010609499510527197192) (lf 761931) (lf 761931)) (node (lf 3195173) (lf 9002947960054632546364) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140077751713934) (lf 95661135872024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 8855355991966666555450) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2007269) (lf 7674692288364302270476) (lf 2007269) (lf 2007269)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 102263037575192) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1080976068271767616) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8560054940210190172174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403045515) (lf 954870333990141982) (lf 10403045515) (lf 10403045515)) (node (lf 12684992677) (lf 1008893184392560670) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300559) (lf 1004399483456716814) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210993) (lf 846768000148668454) (lf 7584210993) (lf 7584210993))) (node (node (lf 10035244958226898321416) (lf 711647907975200784) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16174686383) (lf 7527172396562072010796) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 1004417078730031164) (lf 1744981) (lf 1744981)) (node (lf 8523620417) (lf 9002803834970951778346) (lf 8523620417) (lf 8523620417))) (node (node (lf 3959644179) (lf 1008885487811166224) (lf 3959644179) (lf 3959644179)) (node (lf 35738222026805) (lf 1080976068271767604) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241820749) (lf 6124985642184786214924) (lf 6241820749) (lf 6241820749)) (lf 3227955))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 15637733513) (lf 954876376337989656) (lf 15637733513) (lf 15637733513)) (node (lf 99135754527527676485861384) (lf 918844283602698312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175145161) (lf 801728704534691860) (lf 16175145161) (lf 16175145161))) (node (node (lf 11611021453) (lf 107214061682734) (lf 11611021453) (lf 11611021453)) (node (lf 61026049810471) (lf 927828393113272350) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412361) (lf 122606956314666) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 855787294031331388) (lf 16443662515) (lf 16443662515))) (node (node (lf 97316510998665) (lf 6862900443329807499280) (lf 97316510998665) (lf 97316510998665)) (node (lf 12483715218) (lf 1080958477025542188) (lf 12483715218) (lf 12483715218)) (node (lf 103367511432038938879508502) (lf 6493893499862860808200) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3211529) (lf 7674692308155511570480) (lf 3211529) (lf 3211529))) (node (node (lf 12684845197) (lf 8855364976076177129488) (lf 12684845197) (lf 12684845197)) (node (lf 35738356244511) (lf 109955995140150) (lf 35738356244511) (lf 35738356244511)) (node (lf 876645) (lf 1044923083876270092) (lf 876645) (lf 876645)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 79169333919760) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532267569981440010) (lf 8264916051025648255006) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772262603) (lf 8855446073854818779212) (lf 15772262603) (lf 15772262603)) (node (lf 1925325) (lf 7231889370199221420052) (lf 1925325) (lf 1925325))) (node (node (lf 81604190059559036492267526) (lf 1080971125435793466) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 837764092583641132) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901350691461298487368) (lf 1004417077119418404) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16443547861) (lf 7010555471708161441828) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 783705503489703952) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950764785684) (lf 954858784151830574) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288981) (lf 6936723444023752441864) (lf 6510288981) (lf 6510288981)) (node (lf 3408153) (lf 7674701316454277955634) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572064459407374) (lf 783720896249823256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 900822184887844922) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 7010528436916257636364) (lf 1925315) (lf 1925315)) (lf 3457357))) (node (node (node (lf 9731907719) (lf 79173293465616) (lf 9731907719) (lf 9731907719)) (node (lf 24741897609229) (lf 837756396002263070) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 1004417075240370184) (lf 13758980237) (lf 13758980237)) (node (lf 132507192090831) (lf 7231979442191768993812) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600770206283894702214) (lf 109964250038344) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622125) (lf 1080958476085542956) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579089) (lf 1044951123436044330) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056435) (lf 7674701308757696561188) (lf 2056435) (lf 2056435))) (node (node (lf 3691192343) (lf 837748699420868624) (lf 3691192343) (lf 3691192343)) (node (lf 105016045559987) (lf 1080966172666970164) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007691) (lf 7674701293364533772296) (lf 1007691) (lf 1007691)) (node (lf 3326245) (lf 9002893917958615629886) (lf 3326245) (lf 3326245))) (node (node (lf 15100813457) (lf 1080959575597105176) (lf 15100813457) (lf 15100813457)) (node (lf 1630403) (lf 927843786276061242) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 7231979437793722482700) (lf 16443547813) (lf 16443547813)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 116553870213144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512007) (lf 1080977167783411776) (lf 13490512007) (lf 13490512007)) (node (lf 1621353597059760200) (lf 8781442890692871716878) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624500363) (lf 878304193461829676) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349415) (lf 7600959365160463040542) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717199) (lf 1004417075643023374) (lf 131405532717199) (lf 131405532717199)) (node (lf 7583965233) (lf 882798996190953514) (lf 7583965233) (lf 7583965233))) (node (node (lf 10035389090457605734408) (lf 837748699420622864) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132503030833297) (lf 900814491930394668) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400632852) (lf 1071979319612260414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3187075) (lf 7674692304856976687146) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 7600959357463881646096) (lf 1269899) (lf 1269899)) (node (lf 11658630518499585720364) (lf 1080977167783411764) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 778271) (lf 7010429357724455305228) (lf 778271) (lf 778271)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 1450121) (lf 116556688949272) (lf 1450121) (lf 1450121)) (node (lf 128107132035269) (lf 927851482857455688) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 6272631656766815633428) (lf 1925227) (lf 1925227))) (node (node (lf 13758472325) (lf 13086752822) (lf 13758472325) (lf 13758472325)) (node (lf 61026049777679) (lf 8855446048566051340318) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412305) (lf 116011094507580) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 1071960076145508412) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559501) (lf 7822131135164449013776) (lf 114910844559501) (lf 114910844559501)) (node (lf 133053390676114) (lf 927837185984856110) (lf 133053390676114) (lf 133053390676114)) (node (lf 2023641) (lf 6272559592575707807752) (lf 2023641) (lf 2023641)) (node (lf 3162383) (lf 7231979457584931782704) (lf 3162383) (lf 3162383))) (node (node (lf 12684796045) (lf 8855446040869469945872) (lf 12684796045) (lf 12684796045)) (node (lf 69823350956087) (lf 131948912050230) (lf 69823350956087) (lf 69823350956087)) (node (lf 942183) (lf 6493992581253686394892) (lf 942183) (lf 942183)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 79169132453904) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 783713200205316126) (lf 102816082649227) (lf 102816082649227)) (node (lf 15772246155) (lf 954876379156611150) (lf 15772246155) (lf 15772246155)) (node (lf 1974445) (lf 7231916391796985692180) (lf 1974445) (lf 1974445))) (node (node (lf 87420906365063) (lf 109964249595968) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 927836086473228332) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858316945) (lf 1004399485067329574) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800631) (lf 9002803831672416895012) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 8264925050528321617936) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 8855355985369596788782) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288921) (lf 7231889363602151653384) (lf 6510288921) (lf 6510288921)) (node (lf 3522841) (lf 8560145037491505184828) (lf 3522841) (lf 3522841))) (node (node (lf 105014166282391) (lf 94562295316504) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819316910) (lf 1008908577555349562) (lf 12819316910) (lf 12819316910)) (node (lf 7852597349) (lf 6936768482219049484300) (lf 7852597349) (lf 7852597349)) (lf 3440975))) (node (node (node (lf 110510650499205) (lf 13086752792) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538393350157) (lf 1080950779504148510) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758931085) (lf 950349690724188172) (lf 13758931085) (lf 13758931085)) (node (lf 132507191861423) (lf 7674728321559367811092) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7600842271574514024582) (lf 1080976073842098252) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62126769446959) (lf 7527109346167288709164) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353681) (lf 1004406082808283184) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846250171) (lf 6936768496512700645414) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671546503) (lf 1080943082922754064) (lf 10671546503) (lf 10671546503)) (node (lf 103916399583387) (lf 113254932676660) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827027) (lf 7674728314962298044424) (lf 1827027) (lf 1827027)) (lf 3260711)) (node (node (lf 352291) (lf 113254932578328) (lf 352291) (lf 352291)) (node (lf 55530505183301) (lf 8855446063959214129210) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274535) (lf 9002947933666353479692) (lf 7047274535) (lf 7047274535)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p27363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34cc3af8387047235a469d8149020a251a81ec28b20893fb63908010850f0a1c1b1828b0be6412a4abc6b71b0d0a1e145823d1b0608e46b482871b0a1a4c3af83870d622b92143c2871ada08f46c1822b1ab217fc0fe875f070e08e46b4903d1a76016c154821d0ef21c7c3d7895705ba35dc7f68ad706f635cc1f383a09fdb34ec1c382391ad20a2412c8d33029204144b249579fda0a244ab503d8c9e026416f903c850f08ac6ac823d1b0617fc143871f0ef2403c1458fec92af34cc1c382391ad234ec0a481050552255a81fc1e11a9d3fb63af8387047235a47f68ac4850f08ac6ac903f06b235dc14390270ebe0e1c8008ad7009a0de41c181c6850f1ebc3af8387050e0e946b9503fa07e08ac6ac81fd070e0cbc80c86b51a8a361c02685f70516085281fc22b1ab208f46c185ff0f2a1c8c3bd900f047235a481f822b1ab208f46c185ff0f2a1c8c3bd900f0ebe0e1c1458ac4a01f07f414e821b043a0d6402d8d7705b634ea3afc5f304da08e46b4875f1ae609fc807475f84da1d7c0148214a0931c147c2475f8ebe411e69981bd1a9d40961fa901b88fe10523afc26d1f063514810826d047235a41398d610c921d7c10a482f88ea16423afc2391ad209cc6b0826d070e0054028902504d235fc6b683630a32080435a815320360cca399c18b0e5f1ccc3af46c98d9205ac397882e9feb0b8c6bb482d87ea10523e3c7c7104620b21d1c8370f1d0e1e82383a3070e0d8c82485f7042a005c0268ff51a8a35b41a19010a097085400a9006a093361c82590491ad9412e823834b20063512824d04707460e1c1b18fe8a08f0e8c1c390471ada40a41b18339066e1adc0ab8d8706a23512823c3a305160e1c6b08369075e35ca80fcd61047208ac11e8d591f96360c2ff821b203e094a820c8350ef10e8e0fe822b1ab10e1e1c3828b20820e1c6b0902b0f0a1c7c82483a2a05b1a3c8164387870e35b4800804d1a8a0d0c823504984da40041c38d6d047235a4024804d1a66351413f90478696408a822c0152001410611c904104563f2a821c2970429410614e82391ad208ac6ac903f85560aa46c28d3b0c9e026481ec28b04cd40ee02690398bee08521c3c3871a8a013481c90009f3b3e746b05039870e351411c8d6905163584115823d1ab23f2c6c1902b0bfe3dfc3c286b70e3e361c40b85df0d36186a1d1c7af052e0e8c6b950378c8a40d63238590874708e41d18d68a05708e48158d68a0671de441a878c8d8b0fe42c843878d8a358414583870b92172c2fb8d8706a235cc1bd833d205f00841344387842a005400b8387067a17541344387842a01240af837b070e071a812c0491a66005411c8d6904fe35cc414c37b200d1b16817823d1b06092411c822b1f9617cc8188d870bbe08e46b48215002e0124028833b1a6635fc35990250a321e1438f88290d8940c62fb86b7042a005c19d502f849208e4115823d1f96360c13682391ad20a5c14c8d731a6640943c2871f0f1a1a6c816c3ed06190e8e1f683a2a057409414c8d32a0530a5c6b9502780924002812c08b04e6093a811cd7320431c1c6c3501f8ef6407641b8786a0371e4c38f874b02d540660a9832c8e571cac3cc50178c92099a80ac1a1071d404e0458279073e093c80287aea0231c1c6b9500f9a6640360248214a0170fd402885f9082140261fa80510bf2104a803c64904d11d4e02885f904291cbe3978752a00b20d43c25003809a40062f982149fff1dec41b87949ffb04ec6a74ffb9a6606e46a74ff99f72071a39ec8010e793fde2b285268f8b1cec41887c49feb1adc19e4ff390621dc27f8c12f1a9d3fbe329809f04d13e761bd8d728e0735146398c771aaa3f741a983471b0e35b435b837b067a00840ad87031f3a09a27f6c2a9055634ec6c280990c9e099a7f5c3771fd30cdc19c80170b9608527f3c1ff00b60ad410e4fe58e863f8e41e87609fc30eb460140fd83421bec1d6839081f703ec00d80fc9fbb35546b9834d1a893f6e7f08fdd1fb6131425789b69fc33f847ed89a50966267a7f0cfe1186a12d461e4fe1899a13046174fdf833a068419e4fdd89a6131c25d8c4e9fb726a44d784b913393f6602b85ff04393f5e7dc802702ae07027eac53b0a72067c7e9c09f0b213f462ed867b0ccd3f3e04c864904d53f3629981888f9f209c3e74fcb9ab235a414f8d609f93037c7e149f786120bf44fb4fc78b4215ac2d74fc58b42136c22a84a49f87066c0f34fc18b463ea27dfc64b0d053ef67cd81ef089f06940134449889e14f4224464d87ea14842fa84148c97193432585909f77116c2c8864b09553ee60ce819f004d3ede402862390721fa2310c6230b6a18827dac45308d53ece22e84aa9f6315a42d084e10b593ebe2d1841b08aa13642524fad8df63eae12c83ab07213ea620d84a89f4f168427685ac8d17193c13546898d16173c3444fa5875e07227d1c18b1f431d8441e87549f3f098c13381a10ca23e76329859086ff0dfc1c6c09d04d10e2e1c6858f07153e6e0be81a303dd3e6617282289f2f173c2e380b9016e199a7cac6570cc2176a7c9c6590cc6176a7c8c3b31f1f0c9c1af4f8d82d206227c5c327072e0d5a7c4c3bd1f0d07a60cd81e89f0f05ec0e84f85812202542c84f83809a08527c0c1ff05720d9c1284f7f82ae0cea7bec1fb0419) (q (ReplayFast.packedGroup 6 0x7ec12986b90c820d9c7fa8d84867f0a741d3801b004208a42e8833e874f0a741d38229003a019c19f8d3b0baa0a8c31f43a7853a173c308826b1b0a0a946b042a79ad235641d3829d05523f2c15582a71a7636146bb80990c9e0e0413543a79ad2000c6aa81fb074e20d43b68c751ae620a481190130419408e0018d55203f179c810482980063554136827d04de34cc6b080931051406e0018d55202700e47f5c0351a8a06fc6994c75800635541ca827b1042361c35b80031aaa07ec29082091efe3f72290c5ef00063554014803d007200d46bf8d451a660fd4290901a904307ec2f3834f04150e9e6ac8d69000635541d3833706761adc6c38821000635542f3836303f61d7c6b0838106f635dc6b983e7069e1c7c105475f8f0a1de4128824f0b7a002410e43a78f0a35a40018d5503f6005c012815102b6055c6a28039074e1d7c19c85cb0d761adc6c385e706a6083c3b988230ea2000c6aa8353007231cc63b816b0a2e146459ccd7f082b20bc20a48af80063554136826f04d235823afc0031aaa1d7c410c27b04de3e723afc363000635546a2803903f609446b0838106f635dc6b98fdd07ce1c7c10443a7800635540ab8d4500721e143bc8d591ad207ec2db85bd04360874004805b1a760e9c1b186b91ac20e041bd8d771ae63f7413d83e7041e1c7e3b8839f90621ec41cf46b983f609bc12743a78006055c6a28159004235a419c85d10d721adc6c383a7048d18fe1358d60874f000c6aa83530c7e31cc63b83a704d635843208d850d421a1c250871e874f000c6aa803903f616dc107877110621ec431f83a71ac219041378d85049e0b9c6bb83b307962e1a1d3c2db04d235dc136828f1ae60f9c1d3474b803a0cda398c15906751c8e3758d828e3f1bbc2a946fd8422179c3758d868c9b000c6aa85c386820d2481145b98c2a154a1c3c04f0c990da635b8f7e800708ac001400f84a6003c2e24287835606a401340978c22019c7cc4003850e35840ff875f070e08e46b48c751ab23f2c11e8d830bfe000c19285b90b8635cc37e83e71aee025c5628ad51fd20d8c1ed825114922b9c3c3817b0dbe1c8c1af877b0f463f9c398876503a9025e14c85c31ae608e46b486fd1a9e0f9c6bb875f050e35846ac8fcb047a360c2ff85b920521c7c3c6809703fe34cc04582530f0e1c8c3bd8821043a3f9c0298d3b03c20da46c28693061e19d4080848301ed0da66ac823d1b0617fc1438d6104723f2c0ff875f0b7234cc04582530f0e1c8c3bd8fe71a7635a42e18d730dfa0f9c6bb82e706d11bf62e18d730ebe0a1c6b08d5904723f2c11e8d830bfe16e4814871f0f1a35a4185830d0d2636143a582991a660da408286fd1a760b9c6bb474b8ebe0e1c56c45c38ebe0a1c6b08d5904723f2c11e8d830bfe16e4814871f0f1a35a414b85c30e4f1a6c18645c380063fac143875f070e16e46b081ff1aee353c2e1901f011606f469945c3877e2b9a2dcc28704723f2c3af83871ad216e4562902b1aee0fac56c45b9850e35843208d850b86000c6ac823d1b0617fc11c8fcb03fe0a5c14c8d731a66022c1b486fd1aee0b9c69d805b1fce1dec82d872302a2055c39085b88dfb0a1c11c8fcb1ac207fc1c386fd1ad10da61b48d728dfb0d9c1f3901286d30a1c11c8fcb070e35a41f68b3a8007356411e8d830bfe0a1c11c8fcb1ac207fc1c38d6d00061e1c3c487230e4e1dec3cb821b043a3f9c1ac800b1a7635dc37e85c10c820ccc6c2836905ce35cc14b904e8dfb35646b682871ac207fc11c8fcb047a360c2ff80030f0e1c8c3bd821b06b235dc7f38d3b043a014c41087850e3e1e3404b875f1ad21d2c37e8213050e08e47e58d6103fe356411e8d830bfe35b400187870e461dec10e8053012e0e1c14b88af1ae6009c1b48b390352415a3a5c28704723f2c3af8387158a35641438d6103fe08e47e5823d1b0617fc00187870e461dec10d83591aee3f9c69d821d00a620843c2871f0f1a025c3af8d690dfb0b9c6c28693061e19d40808483207e03da001cd59047a360c2ff828704723f2c6b081ff0ebe0e1c37e904506d20db48278d731aee412c3bc871f0e9640ac1298003001a022c6998049037e08546a285f90bee05ac8168d7ea0570a1c6b086411b0a17cc815504b9ab208f46c185ff050e08e47e58d6103fe1d7c10e8fe7001234ec12982e720a941160ff8251049e1704004800d043a3ffc199502d8a32361a815c21505ce0124825502983fe1de43c2821d0012094a2dcc0110066351204bd0451ab2414414382391f96025c6b686fd0f121c9c3cb87870e461dec3c2871f102e40b46ac8d6103fe0e1c6b4821b043a3f9c1ac800b1a7635dc075823d05ce360c6c2869307c20d8c19985b90c351bf61438d6103fe40ac1b49028812f4164010828704723f2c6ac8d6118e631dc82d8fe71a760cdc19d809b012e1bf42c8505b850e35840ff877b0e461e1c82d50599ab241462ff823d1b0540b6828902920b24144010828704723f2c6b081ff205a416e8158363066d40b611e8d83050e08e47e583870ebe35a43c2871f0f1a40b434d8b42a0b3414414382391f9635841c38d6d052e35cc1b48b390356415e37d8392a0ab19046c250538baa1a12828c28704723f2c827471d8e3a0042827c75f070e2b12826c2d700ce099c2e78228a097) (ReplayFast.packedGroup 6 0x1db469d883505ce18fc6c240079f0235840078d6d000635540fd826f1ad20b3c1688d3b1b0a19043018fe70ef21dec41a88370eda204c7e587071b0e179c35a820f000e17127e5c00f1ada000c6aa8f9d869240827c0c00f1ada000c6aa82c505ba35a46c28603201e1de441a876d1f0209f413d8d331ae60de463b4f81801e35b40018d551aff170c1044d4f9a6631de3248093052209a263ac09d0b212ce616289578c920992410c09304cd082e14e82c3049e3582104c0031aaa07ec1058209203635ca31fc6410c7d1d7e32082bb011a094a105c0031aaa07ec3af40a180b60ad40fd8821043a16d42de820b01421c9a410c1fb0ef21dec41a88370eda1e1c10585b70e4d1d7e41082090a42361a032c0f500ca154a3a5c6050d091c9e04682b504a518fe15b86032051095604c825488bf17bc384424f8006355413a81fb0c7e093c6c2808d05a634ea20ac5bd043d056e6b981bf1a890286802876c801f1d2c05081a1001d02b635b833a8143056c043c6bb0675003e3a5800f000635546398c770142118c417874f1afe34cc2f4803d010e02b40018d5504ee0a047ce40ad800635540fd80ad0e4e1cea043c087011602246b08d3b050a192412ac2c704cd02860ad874b06c6003c0018d55014209b414982951ae634cc01a84151b0609543b888310f620e940018d55069e255c19d44158482003a050cc7318ee028432484151fa6099a20ac64902b6003c18b8414866b41043b640a18e96000c6aa8d61014209d41d68d72814302840148d610e960d8c00780031aaa07ec19a839108be08bc6ac8b390eda20d43c28c7506461d7c15a8ff11a7531d60018d5503f60a74168905504a12ce60ad82551b0617ac33385d50675117e0018d5503f61ab43528d831b0a0954320876d106a1e1412882b710510cd60ad874b001e0ddc19d8d770b96175463a86670d4a3614387831715a502866b0815b0e96003c0018d5518e631dc19a80a106ee0cec6bb85cb0baa31d4117866720921a942c88d331b0a026c387827705e62b4a12ac0031aaa178c7be40a1801e1d2c6b0833506c63e0469982550006355419a8d731ac209d4007874b1f0234cc01a808702b60d8c6a78b39025e028422f8415882a199a59cc0031aaa07ec1918241053a360c12785e316713e066398c771f090cd66b0800f066a34cc7fe80c2866b0cd43a58363001e31cc63b82551f0240d43334f8182b610562e5833a84ab022c0018d55006a35cc13a81fb0d4a196c32a8d85082a190412a8b398f121c9e418877104190cd61d6874a82b71d2c0018d550042005c0ad8157066a2ce46b9837b0e4e358259cc26d0e96003c0018d5518e631dc1ca828104ea34cc6b083890e9e030c09d81c28e9f11dc2c84415800635546398c770bd2178c6bf8d83105e1ab43334335800635540ab8d4500721d2c19a815b02a2009400b8363001e07ec6398c771f0235cc7ee84151b0e17bc37d83a50f6220c43b8874f042205ac2f48517167110560018d55007207ec2f382110ee6208c3a8816b0a2e146420a8d7f0c8a17c420985db0ada09047ccc41d08993e060018d5502ae351401c874b06c6003c811837b06ee35846bb8c751f020d4c8104f81800635540fd82110eda20d43c28251049e190404682931b0a34ec1698ac4882b31cc63b85170a3235fc2f8841498eb0acc414c22f1ab120460dd8d4e8e971d2c00780031aaa07ec19c83370b96176435b801702a2055c6c38d450bce00e41a982110ede1dcc41b882310321d440b585170a3235fc2098241045e109c6c18d590bfe187a3a5c0031aaa003c1d18d6104ea35cc393c277208d0e8e1368c7318ee3fbc1d18d730c921c141bf85908747000c6aa82811a66024c32483a2874f016c10f43a3850609a21b3c41f004d0a9e04580ac82b30fcc28c8402801f35a40018d5503f60a9c0ac83630e960a741d18d6104de1c9c41483671ae608d48118d8318ea1acc35b8d87074e1db441a878510221ae4007808d1b0a0b9469d43a7800635540fd820b074e083263ac0031aaa09bc14e81fb1efe31d46a28d8500720b941068d3b0eda023441a8785049d20a60018d550ba218443058d851b06178c63a472786c6019c4148d3b0d6e1c9c6c343a39ad20a9c0ac874b053a000c6aa82d905aa0dec6c28d771ae609ec34b83a28e970d8c0018d550e9620a411482350c22360c6c285e30d2631d46b0837b070235cc6bb827b055e0e8a63ac0031aaa07ec13782a50c8209443c488310ee2083401c8f7f1a8920a600e833a8e970d8c2e885d50d6e08a46c3801b00ce08d469d8d830e4e3584133837b070209b46b98d77055a1a6c1d14727800635542f381fb054609bc046824f0f1220c43b88c75041608346b983a786a63faa0acc2a702b20cfe19c85d10e9608a20accd69054e0cfc0018d5503f631dc11a8d830bc60e9c6b0826f06720cdc35986b702b605640ab8d871a8a00e41a982090eda1dbc41a88370f0a20443c7800f1b0a0b8c1728d7703de34ec04686b90e4e0edc1d98a66801f19042fe800e86cf000c6aa826f18ea1db441a878506ce023469d8f9905c236146bb863f8c823e021d3cd831ad20a9c1d3833f0006355416c82d51b0a35dc349863f1ae609ec1d1463f867217541478268874731d41f3876f07460c321d3c021066d0d9e0018d5504f6))) (q (q (ReplayFast.packedGroup 6 0x1e3601f80c28f1720f43cf478988321e1e41e87f10a6d1e16192835e8eff0eb41c7477d8b4213e42b485ac8ef3210c3b8c8270fc11dae039818a8ec313fc2d8475f8dee1c223aec4eb09511d6627985ac8e6b19542ed472380e60612390c55d09a216a238fc7bf0ed51c0e2c787088dfb1d941af86b990661e8a339c8070c9b20cc3ac463f8dc6170e37085da8b831bec1d687088b7f14dc3aa883d0fe116ee192838e8b7320f43cf835e86570cac3b045b78abe16640ca839f03a116d615d8f3a8b5f143c2934521880a148a20ac0b909be115424043e78a1e148a1d3c80d10150e8e0fb85ae8743055c19b439f9f42061a1b2c17504ad0d5e0f881e886630c9c7a6432f82ea0cb60b4824e865720f4401431182fe3f220d2c1a501b2079a127c55b0a1a093a186c7bf0f4d0c2e40582e3901a1ef2166c50d0ab605d40b481870eaa1d5c41e88390ec21fa40e885710a3d0b2e41e883a858f16842d7428d8836113212bc59f076e06540e84251864e0d5a127c51f030e086e3f488390ead0866066811c841b1b3436985da841720343b442098ec220f43da415b8abe16a2050c03d0419003e2b28524801b1014292400b80ea1de441a87348013193c34240078dc616e2002c00f1ada000c6aa81fb001235a4105800504fa09ec6998d73037e351401c834702a6001c107876d106a1e4c19986b52041001e0048d6900063554002827b203e35ca002c20b001235a414e800f1ada000c6aa81fb014208640058d5904121db441a87850f260014199800d02a61ae41638d44800b08640048d69000635540028d8304121dbc41b878f0eda20d440f87930f0a002c6ac80a10416001c6bb829d001e35b40fd85c10b7e09446b082d905ae361469d86930ce6041418683bf1a660f9c80c815a800b00246b480a10432093c0038d77043635cc1f3800b1ab2082c14e800f1ada000c6aa81fb04ae3514146800507421ebc41a878504a20b1e6b082d71a7604147fd400583f616dc2e08004851b00246b48219000e35dc10d8d7307ce082c1cf879684af086412780031aaa07ec01c86fc849f08640038d77001235a410d8d7307ce082c38f421f901a1d7210dc219041600246b480071aee0fac5b983ab15b10866007864d1ad902860048d69000e35dc1f580a08017000c6aa800f1ada001c6bb835904160a740fd82090eda20d43bc87930432002c19640a1841600246b480071aee0a740078d6d000635540fd821b1a7602846ac82e505ae36146b0864104a21e1c41b878f0d2e0c42050c35906161e44418824f0141086e0048d69000e35dc14e800f1ada000c6aa81fb043635641ac805b061640cc10c421b801e35b40018d550b86082c0048d69000e35dc14e800f1ada000c6aa821f1b0a0b646b0808d0d721e1c41b878f0435001610880050665087e0fd86970e1e0c443c8878d106220d43b88797103e087c1088005066617042df8672843f16d42db8672843700246b4829d0615082e0048d690416086c69980031aaa00d413e81fb043e08342f182351b05087e0048d69000e35dc0078d6d06da358410582d71a76086c69981050112000c6aa803504fa0b646c283651ae60a743b78771106e20c43c7873b061e02ac347869308c619241478d830bd6199a10dc0071aee003c6b6836d1ac20d8c63b420b800e35dc0078d6d06da35841b28d7306c600246b4829d000635540fd8d5906b2082c69d82df1b0a180c10d8779106a1db46a780031aaa003c6b6827d1f3a0822105c0091ad2000c6aa8d59001e35b40038d7706b20d946b9836d1ac20d8c14e81fb018a016c17882190c9e1de43bd8835106e1db4390820b04120cac10f8d33006a022410685bb0021087e049828d04d1082e0018d5504fa22bc0498d328013001c6bb829d001e35b40018d5503f6082c6c383490bce1ad4004836306da358416382c3059234ec6ac8d8500b60d64301821f0ef21dec41a88370eda1e54198800507460842004c829059635840078d6d0416361c35a80031aaa0d240038d77053a07ec1ac832f0f32208c3bf878b04ae34ec1698d850c82180c0044257811a016c20a82568597003c6b6820b1b0e1ad40018d550692001c6bb829d03f60b1c16182c91a7635646c2835900b6180c1978fff043d093e2da81fb0efa086a105c0031aaa093c10585e30e45093e0038d77053a003c6b680031aaa07ec2de82cb1ab20d641668d8505920b4c6b08d3b06da016c10f877b106e1e1c1279010859b003c6b680071aee0b341b29010859b0a740018d5503f60b2c6ac85bd001e35b40038d7706b219046b082c71a76016c10f877b106e1e5414285c1065e0d0438188111ae50b2e16182cd20aa3582105c20b059636141668d590bfe1c8a165c5fd0e45082e29080071aee0a740078d6d000635540fd87071ae60d0410582751ac20b1c1618d3b1ab2016c1ac821f0ef220d43b6820e8417003c6b680031aaa0d040038d7706ca0a740fd82110eda20d43bc878504a2082c6b08d59058e0d641d38d3a8013087c0048256800f003c6b680031aaa07ec0038d5905960b5417182e11ad235846c28d3b04de1d7c3c488310ee235fa050c1fb0ee21df410680010431001e05080071ae502867c08d61001e35b40018d55068209d40504007801e35b40018d55000e3e74050cf811ac2000c6aa82090142) (ReplayFast.packedGroup 6 0x228633987368b8b1cb42e248438ad216b241cc21b030920de2b185ac90631c0c0e3477f8df61dfa244c4530911209e09484a48e6f3fac4ef46d7809e1042367c455094910e610d851c885311cc2c844058c7a1122006c9df03e207dc5278b1102ea157c0068143080a2c3c21c842888af205c30f440593be07dc58881f1149e05d4202845688b31b541f3445793be2c2c2ca8ffd100e19342af8fca880b00340fb8405162110e64ef855f161e164c7fe8803100a201c311864d080a2c2c21c845710722c2222bc18d1fc6277c0ba81011146228421384e50ada18f42258b0d082e205402a80d10e6e061a21ccb0f13be0fec41b440589ee3e72006c9df03ee2c440f88a4f02ea003421c8405161616540ad440593be07dc58881f1149e05d42b38ad908ae157c45280b9080a04a403b807d0106209c292848102da116401344578abe1f443978d33030910160fb8b1103e2293c42186390642101221cc9df03ee2c442af81f1149e05d458784298b263ff4403864d08720612006c9df03ee2c442af81f1149e01b44218639064210a45878567080a2c2c2ca8ffd1006201440387d50c9a003422b8f810a49115e5848b0b0ace0c8431c89df02ea22941fd8fbb161a3e042d785f50d9e2034358400d8ace11342a6800c880b159c45280b9080a0f9c29284810d9e1b5c0b7816d08ae116410a85db004e0894123440582922b642b389df0abe05d42028b0915d620c43aa8fbc906303147f1883103aa2c341e980e9159110a64ef855f08513f2e56c856713be3ef669981869f7720c40518fb4908707dc41ecf9d162120d60dd8708906306347f18419106910a62c98ffd100620147f1818d0c4620c45848429161620e61fe883788721472214c9df10622c240368175017220cc28e83fb085210545868835902a031406a8149062a2b22419c43913bd20c603689df02ea040445188a1084e15b431e8fc9089a1124586841707f6205428e80d101a61cde016816300ea200439b482b88361112413cb0907f601142f884330822105c20c8475094a2c32412c5ef0be21bc42a68444904711a4244881d831a1f4a40ac59b1f95204e2878842901b190c7e8400f83e2003a3aec5a51f790b362cf82cc8e4f168c7dd47218b461d721d1c5990e4102862f480a0866716841d1425383fa1c9a0e9c59f03a508061008332843b07f410e41ff83fe094a200c3f30801100e1f98402842307ec108448b8b36122a28fc50d0a3d146e286851a83af167c0eb41cf8b3e073a0eac59f03a91c462ce87108923166c248448f8b36123a244c59b091112362cd848c841f07ec10747f3901a1fca392c8310e491fee41b87fa900320dc7f647ff906e20aa3e1c8370f851d3641b874c8edf20dc3b747d7904e1f5a3a3c8270e8d1fd641987f48fef20e43fb47d590721f523cdc8390f351fe641e87f88f5320f43d447b38f6620923fec7b310391f263d987c88e8320043a0473990021ce23a8c8230ea11c7641a871c8e7f20d439f45c5902a17123fdc8130b8915f63ff857c8ff31fec2be47f78ffa15f229bc7f90a6d1fd63fa85368fe71fdc29b47298fe614da008c72900211c9639280109fff05ec0e8c59f03a13ff62af85a98b3216a27fdc6b70e6114862b285209f13167c7c448af89c622ba188c5a506213f0e2d28fc29f67168c7d9440d87ea1032209c3f508251af628986bc82bb14540ae45b18b4216c22d6c5a10b5914a628785288a4b143c292446187f21182207c3f5081d10461fa8410894b168c25245b38b4216ca253c5a3094d128e2d184a28953168c25444ab8b4612aa0f6c5a503d907a62d281e883cf16940f341eb8b4a07aa7d3c5691f4d3e6e2d28f9a8ec316840fb87609fe307cc7f8818a9fef057c0e04ff581720712291c5670a453e767ce8b1283df16940f74ff182ea293a1abc5a506ad3fae3ac81869fbb10742a94d7f8de21afc127843982d22b62007c5a5062202bc090802702fa3f0a006c50f0abe3e04006800f16160fec7ee806d0872062c0b981751afe154a7eec6371f922c3422984b108d13e06452815f02de05b40c3817302ea293c2d281f106223e027e5c1cf0af2122a7e4c41b09ca1132293c01d02e1056e2af8599031619cc0ad45238a1e1b5429385230de205bc2f68fa98cba10422dbc1750b6d34ce0af81691a653e763898b149f0f15b431b86f09f03069401347e18a1e1b643f04d85816a05bc0e04d83838607140b7816d1ad935fe2d28a4e9adb02bc0134d618f261d8a0d2c5a503491d660bb8aea81bf16843ac40d981b2037c0134d598b3e05d40e84d558df21bdc2ed47cd90661f326a7c5db041a34ee37086f08ed30fbc405818a8e6b196c39a42e38ed20b8c1f748af8cfe22ba699c527161d07d62d081f50ec11f2e0c687ca915f16940798fa88a3b143428e48438a46148420486669077159c293482990222c52396c01110021cb240fc175030d20462cf83d71f0d1fb632e8b0a8f7f20343f647498f7e1d223edc64d0e89063641e87da830706342968182901719343dc45278a1e149a290c50f0a411fc62c886550cba11823f4c6e30c4a1bc23f0c4090a45149e36a85268f5f196c32a863e8f57138c7e047a788aa16423d1c0bf038d1e7e0ba824e8f3306543ca47978a1e3fda3cac35f06e61e843c9c8390f551e4628683fd0a35)) (q (ReplayFast.packedGroup 6 0x5fc22750af81b6038401350ad833e0674855c07d00ee009a854c08f01f1056e268815a801f052c0a680b5001d429e30e90a58ffa1dda851c1a703d5428621180e3094941d605b8fa48093012483a432b86563ff26b0cd6106e535b605a8d6ca13f1b7c1af47c98f921002759c1a31d65427619c86bb0d6e1c2284dc17d03d11e760cd81c284a3147c3ce8250a1331ce440d50978936141a84ac4530919424e37d838e835306a419d509182ee05d4533483382fe20ca847c0e503d542361a08e668f13166c3c4508b89ea16c27f9c5d50ccd3c660ce84610b213c5e0ce83369a67165c1fe8d328e3b016438e439f82f60e7c7ff4ec59bce09dc78b473b9fe61cea6e8c3c704963c626decdbd21163b1478782811ba1422e137827d04f63752764c65f0cb60852762c27504ee377a6decdbd1daa36fc13c8ec49b7b422c6de827f1d91422e13982711b85376e137827d1bb542260aa81808a4f004c2935087802a00840b8479f8b261e7a842c3d10b6d420e0ba839f1ab14206027882c82b701cc0ad46098b2e147a303c6090c0e154a83fc5930a3d09461cd8250a0fb1f542374feb8b2e11bc7f5851ea0f70c9c4be50798cba197c06150758be641d283bc597049d41d614c8214a0e705dc0c3507187fa1472837c6fb203a0e4a836c4e70b61407614890169e9f0d8415f87108f7f011c0b8479d8f7e1e726c4ce650a323d3a3c7d01d0f1d34d66c48d35021e38122e1cf870fd2170a835c32b207d41a62b686370889419e00a8084a09b0264826506581e612aa831c3010239418624d8508a0bb18f428550598d5e16b282ac169030d411e33f84dd094d41167bf833b038e008400b80c290230f64408503f8b2616a2319c6330c5a3552819c3d31023032c0ea463582ea05a40c3824f0eaa15c47f188108c5f18bc31a85daa0573f8c5894ff78c86176a343c2e50d0d101e06684070919046606681189f6b03340e74b13832a2c4a4f3cfb513ce157c5964fb58ab6155c4f447c98f921dda6bfc5f1082134ce28d8feb08e12c562cb8fb51fd6146a40ec81d08dd18ee31d81ce96233f8c0e94b0f8cba196c2084b0d8836128a3fcc4530ff12c2e2ed86e10d79103e025840e961310642444afb81c6009a575c5f1082503ae07580ef004d2b6631985da93bf1afc2e045f98bf220b24a6c4cb0b5122963b88808907b20f428f48a38a3a20f63118737900a16a231dc533091516e61e481951ffd101e2bc81ce8417106c28341858c86199a006c1851f8e00344ef8d33107a18e441d86d50ace1704378815f15b22bec39b86db15d61d5458a817707960c9c2dc400d96222c3c105800d129a15b48228b088417164c006894d107a229445184ad09a2132c25f8b0916162c3431d841b08aa1114251820b080e19dc33d85c29a6706144ef855f1f8e2c4241ec1851f8e20f2589c3d11ab106260bb8188949f012c20848458d763dfa414c0a31fed1fb6326903e8f5f023c061475989c640aa291c419019a148c81f45ab9072147a291c7cd086906163ac8185114a16ac58787af0a4516ae0c29033095a228c58884f30b56165c58547e18a66062a2d5c1850c7214344ef87591612158481984ad001a25342d584e703e6082c5868a4f0db6166c20c80cd02ea411a3acc185206613e43f646198aca1f820c2c83d03e6061221bc63d0c661042105c9df0eb235fa0c2c185206620f42d5820b161e20ec36a81bb07ce4154384420b93be293c0068185161640cc41e85a1162612b44a6855b0b2e34cc584807307fa18642a286db15d62c541eb8ff115f6065437a88290eca082c3e68845086e1a443884ff183420eb437d90588c33277c006894d00e6156c5278175206616ac2568d7f0c3210dc3e8872f1fe134ce0c28b0b13be05d4819883d162612b4006894d09c22c3422980cd15d62c541eb866b20b9061641e81f3206620f42768b0909b62c3420c89df0ac200344a680730b5612b45278175019a40fc32681851a662b6282fc05d010941760ea848d20b71dc43b34d7f9afe277a82cc7090b2217bc3238666a0ab1be42f88666a0a3086c0c1504f9f0a030a819d01f2065412e0208084a08f1fd481fc7650fbe205238ec71d0ed940ce006894d13be2c442af87ed161201cc268903f161616541d188070f9a19348239033161d411e006894d208b1344451503f8cba20f2819c56710761b540af83e7030a0fec2998432a05b00fc061801b010940ae20d84a48fdb0034588894d114a20f48158b0f1146132c3f6502b8ada1f8441d86d5037640a63f490239aaa1c22810c1770315403e20c848a8ff7186c3fd8818801b0034256900f0b6207dc807501f8ad616b280dc53d0b5940662f8882ca0271c142c8500f962200348098b130c72197458584c309622c248078b0ca027133c25e8b09161a4046041856d0c7a3f22807c0830ada3f227f6c4691fd71f5c3f548a18622049c05780b511413f462b182c69f9702d40e4400d801a3ef62b5833291433f0c419c17d004d0036588883313be157c00688a3161e22842b38ffd0b2a2c2c36a847907cd20ce0af883310762c3a7ddc5f508212b261fe8e7e801b00342d88ac89f3b15e42454f8183420eb40e14ac995922c42759c17d02b92b260068aeb15b2228c58786d51076170457d83a1064e3aca451cad913be157c2c981690b52) (ReplayFast.packedGroup 6 0x16340e351618e5a1e0237ec4250c2d0e7e0ba839f1ffe0d0c37e515f816e0c6c14d515da2ba2f7c1e28c00a2bb0edc1e88c2a8b1f163c0e350d98ba60fdc2eb83f921b1456e00980c2a2b3023c02e80f48bf301442fc457d8fea15f28abc5f108191f6e3ed811ca2ab3d0484b8f42a2a7023c07a4fbb996e3e12292c5630b5e3eec292456f83661642238c09f04d511b6236856f08e1454606583011c35453e04d8460a29b01340b8441f883e01ec22545f58bea012c416514b82ea3ed28a4c53b0b21402e2f785f10a512bee04980c281bb037457d47978f2e402a8a3c67f01d2129a8a2c09905e1450e26184cb12d13f062718fc0a247138c89151418962307a0bfc19b03d207ac047817ea27f231c013420b8896082c224513d8be2420289dc4a70956106c285500ba01614a289cc4c3134944de0ca8bb29027159440951359efe3fce2e58ff2a267068405b83a9038943e61de83b7176942e687c90b9151944c63379094a25f004c00a80f4a25b114c06681cf20b6122a879c3af03421bec879512b82da05bc01347bf83861efc0e24fab83423eaa0cfc19f01620712894c3f70a22154a78cc0210a2a3c62893ce6d1eb614647b150b9876e42e24dac4cd099212cc4da51258a1a165c3fb51238cfe2c32851c3db21451fc62c883f90fe13f0633f8fc0a1bf0eb47c090e1008e1bec7d6839104be030a86ec58d03cd41c62cb907082ff05fc0aa8026a1730ecc1dc8a80914304f445048258bd62092672c3bf19c9422661790dca06712f486f483d8b2620f21bcc17b20650a4e149837880bf017c84440a183f60282451c5570b26228a292c5630a490c460f88310884712a425384232171208e22988229013132c2388809207d418e0399062a1c7114c8714d01875e3402847c1f10336423a890c56707cd447e2b183e6a23b168c88b50d98d0a12aa6ecd0d91bb140ae81587e6a2370e0c2c85119898e34ca88bc3f90a2238da88ac4ad20d21974889d1130962130c477511391f212dc476511187f214440cd8590a18716542588453218640fa404c7d7101141a61fa83f720d133a6674906b8e261c6447585da83a341ac0e84ce999d2176a872c3f508b138de37d8cef83421642674c8e70e2a244a664ce37069238c2662c3770679117606e845d094913a627481f70b6120ae271882a86e31b542e0436f86e215ec1b74ad98c5a2b62327c0990c9e439265bccc9196e33bc13d8cc4996f09c465b4cc999fe332413a8ce8a21f004c00d80c2a04b012c2f890249a0f341c66b510d8cfa19e42ed510b99ae33d667a82751a2d435e2d185a121ad44262d185a50026005407f510787224076049901ca20b32ec660827b19653f660fe8fd8a203160c2c085a5071e44041c94d079a0e09ec68b4cb784de3342643cc871965323e0498262990f32ec1378cb6967301ac013437986f22ce2640d105190e323c13d8c80a20b4414664827f19a1441613e828119fd440e0ca8d58a2030b541f24a8787722a1a87fc7390ee943f62e78666811709cc04542278ba6089c013406180c2017417650f78b4a43dc87e8ce5192f325c54d50fda1ee169453c8bc11a3f0f445d74d0b826a07e2680c0b7038932861ec8be2993b0cd4877435d99423274157835c993b32746804ca19942347c1568d0aa1f7157460446c78d6a1b1a87bc5a521ee43e61e283bf077229da87bc5a521ee2ed41db8a80a1ef16941d983bd151943d62c185810b4a0f841f290f384b20e4a672c3d707962a0a66fc05721d5325e1e48be286bb0a7416082bd192e0d7466f4c9d853a0ac41558c9d06ba33923e2c5a30b4a023c09087c4a1e31a4c2fe861ca1df016c15f90eaa1db18142d186430d421a0a875c603043943a6401903f8aae40fa873c21d0c3a429e3fe87828f8b017407b435d8b46169404c806701fd0d6e1ae853506b502a601b84010f8a02a23c7c02f1ef90956324828504a907fe2fe878e8117022c0ff478f8bc6429c18746878c861844351849b0d0d0c3e01a8f7c83ff1904152830f0f1e07fa872c2df04cd438e20c84b7091543861d690c0a1bb437461a84b7189d30be2648c2ea1bf12cc25c8c32985f12f42678c2ea1bb12c42618c3c88b3159c22c50db8cf610842514119896a0462699c5591a653c562f585ef0de1030606081c69dbb07c47c04ecf8c9217cc14586669bcf3b7c1408de69bcb37947908eef04de3ce26f2cde504e209ec7674de59dba09d478a4dc99b923bbc6f8827d1e71372686d8de504f6372286dc28104fe3b7286cd0d91dda09dc6f750d984f209d46e34dd99e3e37641408ecca1af11f428350d5835a1642869cf111dae09d4799483d8aae20f2868c749101d41ae2ab906aa19f136c2d64f0d9b5609d46d44ec79682092c5ba4ddd8c9e09926e0cec71b8209bc6ee4ec784ee09cc7694dd39ba63c3413e8ec6a19b11141228446a1971234864c56f0b5103c607880ed004d431e02680510a4943160d081c6a18741f440245738ece1dc43b2859f019a10643fa8573091543060d081c4a17f3af43498ebea17b088c30b50bb8a9e05fc25290b988ba009a85bc4a9094e153c2c681eea16b191c230415d82ba009a859c2a91d3142c6023804b0a493f2e0b78fca9b07066c0e240d9a1360362422c391108a0e2a227c5eb048d07b67dc8d8281b3036484d81ed03d6)))) (q (q (ReplayFast.packedGroup 6 0x25ee09d812503cd25be01685df085e146420191b50c3d05fe023817e92bb254c4ca493f834e24fa4a9c06f13721c5c4de48a5914a16a2494c4e7203d01be4de892900de3f1a49fc3db1f5924a638a89ba90db15ac435c1f3058d21a61dd83ef041248c2396c3db071d05860aa817080df07cc49f899500de261c32e865f1356254c32a85c10efa26844948561127e05d4436901f041a139c35186af0d5626f44d983c502ca05844ae80fb0ce20bdc06a8e1e82cb10642b081750b3e1d543978fe3031a356458485750e1a14da0b0c1870316057c036917704460124123406f8efa2684494856102ea21a44358195076e095c3b287670c9a1ae43b8901f095a13cc273896f135626cc584841908a6420c0c5848b02ca058403780d501a21cb43c089bd19be0d844bd4e6585c63ffa2b2c16920a114a680585290b5e11fc2b28a4e8d97179436547c784da199a365c51902b21f1c3654e45890a1a547024e0b868e0d2c7484e05983e318438b8c62993b32741074e039c063ab48598e0a9c07380c15882bf1d29380e70282ab1c05390e7218f551cca0d3c1a08e6a9c87390c7228ef306963b82722c34306a23b9a721ce431c8a0d147254e659eaa39941a48e749eab0d4c1a683471ea939be91a8039007a39ba91ace4500763baa87fc03121fe01d2919c5e3041d48c606a922f82f607523b5c5610ed511ae3ea862308d5068e0d181e6a45b34242c8522b83e23f0a914c19b03dd41468289044a44f487c105850aa0f7262483d8970a44b107422552238046006406152218c8a191c2c881b70e11487e2b6856b0a1543fe87f80a0a1a3434408d521d8132098a414c6b7067111ae1fe9045105211aa90dc19b0b4a4824131920b034a151c7cf417f837205fa90cc0550056040c03a44018bc23f6420087c30ef5485e744826f1d3948560878d4ca28b09948a282688ca319441345201897e4802909c4ad03a144462d29110a42319243228390a41f016c154821c83d7066c0f5520d9d2238c428c8e8c86c31b7c1b0520b8ca20992904c19b03e23402903c18d1fc618ea3fcc59b0b2a1fe2831c4d320c546c626891b08ef3153c0f3453383aa074c29985350af215ec24887790e2114b6401852ca40b10bc200520385164002329c65304cd38761d686fb1c3946ce6138713184946be5e08713177d44c638c8c688a5b07540e9852d235d43e60c68fe32365432e3b390cb0ee214ac24750b9896644c283fd0f9217120962b68824a0e3155c83f451b8aae146a822c55920e111c632984709f973f7c8224573897615ca0f6cfcb03d942ee0be90ba8c6b156c31a45ab8ab616aa900c4d509a230f28ffc1cb0b4e04040fc51fd88f2112a8fdc62b0de147e63718d54a3ef19a438851f582d2207a864c55d219147a62988710a193134406690c8880f033425f903f1006063420383a90a6647a28f9c6d50a4147be8f791f18e2e1c644e151ef93361c4c4cc51ed8a961b8c37091171f2947ae1c7839305b60f920e7c0cd039e1232864c419219147a6387848e875312fc7ce40c183420ea406051e79f3a1ed28f2c62b083a11128f1cce9122947860b4883ca3bf009400c8170a3bb055c8a64e1d9f3e0e426c8cd91021e38728edc5150a260cea8ecc7170e322eb28ebc3c1078a2d128e4c0d52391475632e8b870e262e128d2c4210949101e25f8fe3031a3e743878406a34746948d18c0ca34b133c8d251d38ace16ba8e8c6370891340e68185909f3b06347f180cd03aa074c2998f9ca39f05d40ea51cd9ada3fe28e5c15f22ed47261e081d4a38f02dc8bc43cd879a2eba8e2c3c105fa032c70d46c58a221b128e1c3030235470668a827519e546fe07484df237b11542535179834245e228dc5930a351e9e2d187a6a08f115482351bb8c92407413391b9a10e45da8dbc47d08ee128a8dac7c31031101e25f8406a36703342038533091d136622a84d9161946c6039811ca1931d9c7f1877110064324245494d8b2a25328d7c5710b5118ee066863aa35b200c7fe50cb8ece3f8c3b88803219546ae2108720a35319745be51a782d21e7a8d1c4cf2345469625e8c06a28313248a051a3896e307a8c5c3bd23151ece1cc839d16f11e0e3d98782a34305ec1de81d4a33f2e441ce8b1ea1f30f1487c519d87820f144fc519b875e067a8ccc0e90cfe1c828cbc419095e10ca0e7c7e30e3e073a367c4df0d9d46561e68b5c86ff19241bf51938296053c06d919180ba009a575caeb0901463e23d840ea31b3f9408e5169a2d2074a8c5c3c1168d46267c28460961312bc58451878a4e412a205c40b223d2c4658887b4a30b461426084d3144d461649184b9124d460e20c916e9a3f0f5c68f50df8342437a8c0c3a9038545fe2c684a28b770d7c1d685baa2df0334229916ea2fb09b4827517b870e17028bcc3a9038d45de0d083ad038d27d606580cd13e920d62b188350b5d45d63eb84688fb3133405387d922d545be0ea905b22dd45ce3ec846ea2e3194c230516f896a122a899c1f7226545b62b185aea16315a420d84e1088d0d9e1fb8366823f131c08f47d982361d243ec42618df60e447d682610ccd14962b190b10a4945ae26680a708dd45a67f2811a8a5f167c22980cd096a44b40e7852f1fa71fdc3b14f9f9fa63e7a8b3c4532249002e7ec80570015459682d9094a2c7) (q (ReplayFast.packedGroup 6 0x3438a8fc7203e01bc57b877d09fe13cc2738aed12922bbc5788419168e07cc525406f9f8e170c0068715203e0ec41ed806f09e60592037c00d0e2a407c03788ad123205960b28a589233407c3be84ff09ce2c644a8837100e6159459448ad964a139c590406f82ee003438a901f095a01bc5928a530efa13fc58b894f0ed63e743aa406f801a1c5480f806f14b21df427f8a5112620dc4039856514a901be006871500de05962e083710d7e18d4597406f82ee407c006877d09fe17041b886bf0c6a01bc0b28b1a8cf30ec44ed89eb0efa13fc27984e713c224644f189e50832170c1ed89c502f645ba21bcae713da3f1c21b85c383e60f8221bc3b107b6296c2e083710d7e0b345984193801a2b4c21b8b35001a2b4c21b8af513d22b8c38a8b330c720c5c19486df0aaa05dc45583b1030e064c3aa84ad0f161ac41af86790cfa196c192820d1aaa2c2a194c9e90ac2279c58e84590812195419441938cba064c591455582be05a441d8b2c865327a445585550ac2279c58e86d50b85064e36f8177114e22a41d881870eaa1d5c7f1878b05961f541b08f9106be2c0c19483db14ae420c8d085710af215ec0c9805b08d211bc388803722c243aa21bc00d0e321c5c5738b3713da2be431c83170abe05dc74681870c9a201c21b86b10cba12b459385951ff910de57c89ed02ee157c0068ae71d1a061c32688070eaa1e2c45686790cfa19fc1068b2b1c02296c2d283db160e066c7c886db1f0e10dc58f8b31096e40fa746c15f02d220ec5984e01839617041f04ad3928a1c5c569439f873e1e520b2c1650ed51e0602a842f00ea42643104741856a016c7f380d70e821e026dcc6430d4a199a6dbcb5b16ca1c5c5b446cb8ffa188201dc03b0d95056601d81589b6b09b43a94db38bfe016c8734d938bfe2d226a4c0451afd2b462a686f092df119c088899c8f2f1e5c74182811d391e5e13c82771d110cf680181c880a309b4801403384da0cf40198ad11a8e17cc35a8f8300a2010c4b782731c663a7c6a4810f0e0e3a9428c879712b925be19e803315a225bc3838dba92df0cf40198d470d6a010c69580511b6609b42f98f831b261464700895d06060c1c08a8db5184a1a8c3558db91b6e17f44b74e018d7e17cc7c187969a8f351c6d5826f1b51351e13e82731d052b46568827f04e63a72568cdb104e236aa35ac26d200100ce19e80331d35172e8da8620806736b413b8e8504f23aa413685f31f0607040ce81a11c6a00cc38382151d5e014475585190bca1ad419b8ea6867b09b40248c871dce172c56881bf036e0cf47e690370cce4124382870701861fc42c88529007e012c8368e8d1a8e3abc74283530a322e045d18717174d351e137920d1a8e257408481151c02125c7474ad195a209c490b433d867a172e65c826f19610cf613681bf1f9a17c474685ef0bba172c1d690490186005c19e900504de3abc3648ea6a00b3a443648e869d1b3a341378eaa9f9b38d41378e309dcf01246438e9b1d0609b413d8e9d037e38cc65a90490e0e030c752852900960d4c74f851912ba0c0c5c046bb8d760cf2364c51900761ad60a986b506961b22770c0eb0eb92f561888d6c907f060c405c80b07dd1c9e1db81951ea914d641f876307b22044393866d0a6a15ec3884bd38e2a2eaa5e7d12b10752f2e4198552978f1b7c35c87f506c2105c10b861694bf05ec36f83d714bd2f0e20c84bb091d2efe7c083de97670ef41e48be080f301e403f91cc96df143c41d8459009e20bc6bf4a7f95b21bc2505cf7f071d25fe26d8480918f18f4735481f8ce21c42393c0cb07b2074a104c3ef04120d92319c1a1206914ae5ea8bbf1dce29fc38b81d5977e0f145e981d51f8e06b441d8bcf1dc22dba0eacbd31f7a25fc319854d0a8a14fc5df88c703aa03140668bcb0e4e16b450584e10dc62f0c10685610b822ecc1b287650c9a207a0eacbd31f9a07dc4bf8a0b200a2f1c5df83c502ea07543b2864d0c6614fc2d6876b178613845e58b470a56207e40f8b6ea00b2efc1e2817503aa18cc36d853f1f4e433c5e18bcb0ac215ca7e6cfc717a53b9e773886d17a510de41d8459009e1b542b3850f0de217b431684371aaa20ba319c63317a63b9e7738bbe9eab05a48414ee78e2e2f5240fc81f02be05a441d8bce8c672dbc4368a7f177e2f541e28ee1179e158c4638fc70daa20d431986f09dc3282c16681690ab61afc84185c1226d3ab607290a29d2b0f3c33886f50e2139d61fe84c3208a1fac3f787cf0e5e3f342194e6b8ada113270fc49b0d1116f62f0920484a741048028fe70b7a094a5a4c21d214e186a5a3c3c502ea45ba568ce9b1d5209d47424acf898640fa566d1db1efe1aec2c84acba3b61642563c83b08b205bc2084ac59fde192463a82688a43141c290850894ef144c19e4a5f8ae6075a523c1a12301026e04d80f893af36b40818d4a937726ec4eb8a77076a297a4ebc3b3077629824dec19b11223ee24ddc3b7231526e68c4859093673a1474d82771b590db65a68a6307922d221acc36d05660d645a3494593ae251456749ab83420e147cf49a18d7e0b324a2cfc703e6291c0ba81f7128a003456289a1158e0edc12b83970eca3f8c32687b50ed60fbc56583090efa2b424d0c3710b822b4c56689958d7e261e1e282cc914b2c242ae85951149) (ReplayFast.packedGroup 6 0x225e674889a9113252c76b8ecb04e63712442c3f508b2225a440c8e7096e43a4472452f8fa611a227acce911d1123e186848f10da2242247c30d10ce123c43f84f51f7a218a27ac3f508b223942cb819509ea1bd447544f582ea14ba247c195061a219c27a80cd11c2037c43f88e902ea13047da87670ee21d1c7d3848e89eb23842b584f510c5123e46f841900e6123c34b811c8a6f1c7c42387670ee219ac1e891e9091d0c36186853710f921ee46288888a6f219c18688f110f614dc0ca859b07ea1164442888b0b721bd43b187151112037c8b3888089eb13d42d645378a6e0c3444348f999d22442478c537061a21b444348c58e2a222a446c715113921ee186887a8e4f1c5c44545378e2e222c186c5d70bb2174c2e6872710da33a4186855f0e2e238c48a9115207e201c326853720e6232229bc16911790c36393886d11a217642e685d70ba61c9c4368ce9122214342ad891311e2219c47984190b36231448983b902ee1b7c29b830d111923c61dc83f507ee15b431b844b118a01b40bb86df03161d543c5888d914e22ea429c3f508b22432296c4f920d113be1fa845909de23fc29688fa89df0fd422c83f909de214c32e80b9121a484c240485387ea116443a895d0a5b44540e844ef90ce008c00f8101097e033429691ff01ee40fc70488f109de24320c9c4b103251c9e446886710a6238c43388530ab61c9c45e488d90ce2274429c7170e2a1bd44298365032a1d8c3b2864d111a23442ad87271175223638a859b07ea15ac199888d10ea1164476890d11ea3e9c8b388fe911b166c1fa877d01be2234476886508a61164892895291db05d43b5488d8b360fd4476845908a64494478485387ea226444d84591f7a19743be889710a6225444985c31119037e2b580de91df13f483448e387ea116448748d187ea116448546c58df61b12441c1f10385219e4718867132a2412433c88311c60fd400c801f0b42242438a89070ec21df47e3865d222e116443388ef010a07cc47c88d1120601cc1dc83fd07c235d24e2c1a107c1265638b89088d8b16940d386c492ab168488b49518bb217342eb894f8ba633a22c0c5870b02154a0a7c07f029d252e4a5827d04ee3c424a5cde104de375a4a4c0cd16c1251e86885a8928b2d9c1da8c008cdf30843378b5c92630edc601452382ea148a0acc5df085e056241cc5591072411248cc1051a551f2e047915b2151122e20c83fd08a6465c3e5848a87ff43942b383fe915b1c1488848a983e23fd2453c1771f1d202e16983228fdb03941ef47db819a297a391c5610e451e3e06684bb083205d43f6876a83af05d4065878f03ad0a8615082a3055a3ca2150ce290542385a3d4d0c72071148e2b080730a45110e221850a8a5b033486483a90a591e662d185528f1f3f94831475b83e20f722dec0310b79060600f8025030244a238ec80b0ed519e677f8e19056a3c3a2f6c5150a1e16243df45bb832a420a020c04102e115562b384590daa20ec37885ed1f0e05bc7d4439f87ae1b7c0bb86f5064e0e7a1ffc4590daa17c4814433189c62c320ead10721c1063e58883ee80df0ecc198400d801a063c2b585a100de21ac19981d507fe16ec52489c514aa05dc2ad816920e615543aa8a5b149a1e2c36f8f908b7701bc006818f03aa16ec33c89ed15ce2cc458386db8ab61c9a33cc56b066616842aa45bb8ad621ac19983ff203e168438a85550dbe05ec2dd84f31602252c58289dd0efa037c57e8aff0b8701cc2b244f38dbe05ec1de84f28b772764572894715ae2b843be84e71626156c56d857315bd15560d086fb075a17041c786cd23b63dfc7e5874f22ed0ffe56a89db15e6292c2ad872715d217044ca8af883ab15ac006886b0b4e0ffc57c8a4b08b220ec38a81d5009e1df458743ff8ad621ac16383ff0aaa1c545738a5b077a0dc441d8b07074206ec1cb83308aab2b944f58a59166e0dc40bb83c50dbe2c14279c3970dea10de193879887ff15ac3be80df065311642f88ac6831f003403784f3031e1c6438b855f15ce2be459b8e8d20e618e43ab862306520ffc58343298e2e3a342af90730c9a1ee43ab879b0eaa1ea43c581770e322cdc1d983971f220c9c2db836f1f160fbc36d835b14b61afc14f8f870de22b4c58f8567211e2cc44aa859302b5063e00684f31152229c59a8af515c615542ce87150dbe0efc0bb8b330652063c58183971f220c9c37a87a10f4a1e543cd821f0aea065c0cc8f8b06aa06243f985e7005e1c743c7418f801a1c54599832909e62bd41df86df15c615540c78a57034e1bec1b883ad0cba17041c8838f0d9a46ec8478fca831f1bec0bb907321061d540c7878b0b750e7e0ca839e861701cc3ed876a82cb0fbc185903e80df01bc14e8165086e13ce00689e90e2e27b20b2c00d00de0a740b287170e2a0f7c1f286fb034e21b459985c106e20eb432e91bb0d9a0e4c7bf8edd1f950596037829d02ca10de7e381f307c905960b2829d07be2be459a8e8d0abe41cc3ab862307ff170435f86d520e22cc20c9c5950b510596573800d053a1c5c1f2886d15c501be1d8800d0326169c7e3901f128a12b421b87150cf201bc56a8ae502ee1df427f84f309ce2b6c4a38add15be158420c80730ed6114c3aa875b0f1606343e783610912122c8cb84350c06016c1ff8b4880df))) (q (q (ReplayFast.packedGroup 6 0x17fc7ec80750602187223dcc6d005e080c3658ce70bce1dd43bb87390ffa223c44b8cf70bc622044328c95048e07fc24790f119f107fe673820f04da320c3438cf90d2607fa01ec46308f600f4678489799ce225442e8cf8912b00bc2f3876d2082224c11a8cdc91270aac66f488f8a7216b2442c69d08621882365cc6d041e0904189822f19ee33742ff802f0bce1ddc3fe87750e72178c365820f0a7216b430d869119f20a5464188812432387c64a48818a1e109c2178cf108f2455a2f3c20f04da3df42f385e319f61bac67b4867852a320a42ec605110121562878866841f083c35f885d0a8a14e43c0c2410de1061e21781868d9714e482c420f99f61c1c67685ef10aa217428785390dd633dc2f1800d0502320c8128cf10f02083c2d686af08fa0c8c6dc823f045e0a7467c8c6d19ba17f434880571691083e42e885519f61bac287870719da00341408c83204a08fc6788cf70bc6150c29c8c6d089610bc442820f171a2dec3bb87190d9522164428cec8f03040409f8125026e33cc64a8c6d0d321e0242ecce7001a09f4641885d19da09ec00648858a2a0d041a78ceb015a33ea440c5130a2217ac7fb487d828a32d2433c427085e10c4678918f19e5219602a810900e921760de8cb490b3144c28a8cc490ab00e401a8ca9190606e465a484d807e144428a808f23211e0e29c91488ceb180c87787830ce920d62e385c90d09205626884d51869202628785908f2315643c847d983c20b3c1f247c98f92133426489a28f93267426a8c328ef710b44b7449d8b46150c24e8590870b0e1488d472b8e560bf41848b648e57257c17f89be8dbb351c4d94653916e194c48388b28ca7194c364c9290021194e45888b50e2a22da2f4c5e911d222c418088628bd317a445a82fd10e917a617f830910a917962178402891f023c093849b00ce123a1b6c9bb06d910060f8921a830f00c4200403d807a061a2d4c5e50d9115d62ca88c48abb04848ac452da1b200421bfc28f06fd027e04f917089ff027c32943f1860e1f62007c1f1001d0c7e2ca8808842b20d47e84201878a347a0c8ce5304ee366a0c3c5e90f92028207bc4b1136d034e2a3859081a3034474c82a51d250346155829f1d4500b674b8ea905563afa008c02d030e0044068888e802300444aa80d3030e232a069c01110ce00640128023003e034c07b913f0e2a232207bc8c901be230c29688c10ec2216420c8b4710f9034e008818710ce05ec1de80d1203e034c06f852d09fe233c466918310b9034e0c388dd0e2a235a068c955002300444738011005a061c46a81a10032176401285cd0df6445c1d688bb06760e3c1c983e521ea0b144558215220a0e746408cd11a1e06e41a38cae805b21b40c380110b4a445c46a401190ce175c2e9890501ee0044432802d01a60644068868d01a2174c00f822903e2165425888ef11ee157406888b70bae008c45285a91006063487180c505760afc7018e93063e099a0c8c5a70bae17642e985cd23c5034e0c388dc805b061c485890501ee004443288670e2e00b438b8671116203461ed908e805b17642e685a70bae174c67483f511d2116447788df16120634440401192060044484889c8023219c48280f711de444c442859b0022237c47088eb117e10642ae817b07ae1b7c0c988031fc61e1c2ba8ffe8023241407b88ef2226061c433859b07e21c5c480884d11ee23242ca84190aba05ec1de85a91006201c7f1878b031a19348e488151ffe034c068857503221e1c36e888b20e6062c016880100221dec39590eb06b608040b488e2910b23bc44288f70e2e237a442c8a510cb240438b88e08d8b1c5c47b41198aba2c240c688f081ef24143628897003e008c07b88650b4e061c43383f507ee2214281856d0c6e112c03688850232224c447411987ea116408c88938032008c2e683ad222e197c10a90790d5e32040064119897e233c469903f101e1d2408c80a70cbe227a442c3f508b212fc8348885019a38b464f9117119e234c1fe88cc910b0fd444a888f110a224c1fe8d23222d225e43388650b4e175c2ec85d30b9a24340668896921b169c283801f004603dc4338865097e061c2eb85d90ba6173464f8ce9222e235a362c6c5030e2374485c717119523ee2b6844a90cb219447d890b10e9035606a867107b2432c299490b90ce061c42e84b107ea11644ae80190046170435f9079239620f2484c7171121240e2d385d70bb2174c2e68ce91205241e38b88b0920b17642e685a70bae174c674865d1207245438b88e891f7175c2ec85d30b9a41aa45ccf1f1e2609ec76648ad8cbe00323f6c19502ea44b229bc0cf091913be2eb85d90ba6173427a448f85ca03e2186c0cd0dea130429b4187830e123c18688e6830f0c3443f84ef07ea1164433830d11ca22e425f903f100e19342af8169030e05dc45f4729832a452a277c4ef061a23aa277c48f061a239c43f88630abe13bc45f81770dbe224447388670032175c2ec85d30b9a007c0f889bd0fda238467488e911de444c39447ed83e222b47fa47298b360fd422985950e2623a422c88e50a1a23bc46f841908d61ca21abc1f106ae1fb47e148f19006064a277c30d10fe123c27788e6918b165c46844ef82ea0f440ca81cb091e219c2eb85d90ba617342af8d591fc6200c0c98ce909dd) (ReplayFast.packedGroup 6 0x1564257848a94a3068c0a64a4d949a2ed41da8b4a949b0eec1d98b509497223c1fc9065002120ae31b882a949315042a886f0945f18dc2b6882a93df0f0c1dc8b4e93d71c544f549ed8e2a290a4f5c71916cd27a63078fbe93cf0efc1f749e587860efc4f749e38c4641124f0c80503250206040824692ef3e6c19d428f851e255a2dace190b6a3c3a4acc977076a25624eec3130019276e2b686f093b3039c36749bd80e612ec08e476982ee0efc3b449bb819e2f0a3e8c4b321291cce39987d0936713ac8a3468d883a1a324cac03f089525be28285ac92bf03a47f782ee92ab44ec28347df8b1616341c747cd8b161c22394c30d0e51148e332800c886b134c2b08073019a148c34884d308322f0c3ef87e30f9a1d2421a869b0239254e19287fc921f243c013494b807e0212485c717157924264858908921b12ac008490b8e2e46ca484d131184d241e7d191ce9207240c609490583e616c2481cc5512062aa438b886d18a1240e4818c510e2e3152481ca2f1206314c2b582c7203e1df40fb84e7186225743c78c4a92071c5462a47378faa1cda478c595014e132c8b9409b80d2150c2c8849d0135238e2b68084829b07c40a64779809242ac0a447218cf646aa0a6c0e709d61c843bc86a502991de6073886709d6238a0a6c14d007e052a390c0e709d6129c390858d0ef1238e07380272176437485048d591aa238c13d827d1be9238e6f38f3c91ab3bcc76f827f1b95234e45a8f3d119f09bc79248b99d4a3a441378eae915739041a88ede914b22e44558275114922ae4558eec919b0d4c79847779b2a1ddc72048c9994a332c1a58cd8918b3334653834b19b5230e6e08dd29183196c32e84590c7e013c7c38d7e916f177c14d48b584ea09ec1a68e528a7f14f429f861691673c8c1588e1490cf0fe443348b18cfa19ec07f48ab917209c476d48a59e3e09bc79b48a3913e228c13a827b1d35228e74282711d05227e7448e9d04de3aa244bc3f707f2128c00846278cfa189c3584895812609a2449c53d15a11e462cb87908da31bdc368870890cf0fdc4338010911f19fc008910c910b166c8b346298c523552440c58b21b6355243ec2a91df91af638387050d79219e27584a48d7b1af439a4865808640021aecfef243a098c6ee835d013a48b242ec24b079e3c423d4ce3504de38ca1f3c7530f520f9a3a5c6430d421d2a42acdcb04e63b423fec6f5032a0f446b08b128fc320147fe47c18c4a08323bbc2731c7d17de2fb900c8eeb0ff426188a28ee70ce419b85d5205d1d4617a81150212364239ec259001903b60768fb28d97174482940878716021c1c846a983363612353c26709fe09940d5859087a742fc75443cd93760db61b683cd078e0f4c54143cd879a29e234ec1bb03d11a4e2a2864b0c7d1a1e88f86d722d910ce2b087cd0c9a1f84219461d934e30fc0668aa68bfb09dc13c8cce8b8f171c87e45e7980a30cc38b8c36891f168c344447b8d9a1af20ffc66503fd002e015800a881715b42234409a23e102c2048504889f17fc2f18b48882715c43ca429b80b617fc1548b48852f0ad415d8f0a84230a6c6de800c841f17cc22742038e3214aa0acc51514ed02ae88e8010807b0b6c90e403985160032017c039005e17cc6614039805e330c01e80390086410a01cc02f198608f40178cc3007a0a5c67b802f198600f42a185390ea6112c383900319f632a4636802f19861d4c678842f0072339c287851902b22c6c3e0822b2082302466e82f71fb100f60558515005e330c287914d007902ae0178049198500f62c481c6807300bc11c8cc2805f143c28a802f007201046544039805e08fc01780ab192a00e401e8cf719ce179c3b69041082617fc90740ab815633ec017820f040611ec426821088f708fc017441384663372108c707053507fe02290188157083c1368039007a33dc2f18353042200bc0558cf103fe337411f803d19ee00bc02287770ffa143c67385f10826109c22081330d3a33ca0ffc233005d04ce2f185ff0c3902ae107826d007200f467b85e306a608443b987510a26145428c816b02a60cec675403d848a00be01e8ce7048231b467b802f08622204679402f99ee31b401785e70eee1ff42f180ab19e604cc2fe8cf8815702ac636803d19ce083c0888866826731b401785e70eea1ce401e8ce7041e144428a85430a8e04cc64a9219190602f4058822f167104ce01e8ce70d5233dc055810108f6150c29c849b212e47f428440ab98da00bc2f387750e721cf401e8ce708f6083c136848f19e61a1c67c81ff0d5231b4213885519061a4c23180ab0112325409990608d27109c43e850a8d0f31b4017803d19ce178c2f387750e721ddc3fe848f19e622042fec5fd0d221872247c43103ff01d402b822f19b900f6636802f0bce1db43bb90410ffa00f467981ff19f2224c66e823519ee178c21890f083ff31b401e8cf3005e179c3bb87fd10ba221467b403d98da00f444081ff10ba33da0ffcc6d007a22043498cf6807b31b401785e70eea1ce417a8865192a00f4641810f00ea015c66e81ff0d0e1b2a01ecc6d005e179c3ba873910ca325423d8127091e33dc01e86cb0d4e425a365ccf718da1a4e44a8cf8807b083c136803c891f00bc2f387750e72219464a87770ffa1db482085e321e233e42478cdd00ae)) (q (ReplayFast.packedGroup 6 0x90e2d281cb121a0c4c12185eb0c5a02347ca8cc4811b33846378c99005e346c68a860302160232242cebf1d2e3a742428eba863b1b343af42978cce191c4aa409b9f0a0a0c323847708c1021e043861b062e026c18e800d010e2bbc65487d903f2076465a81c70e1e21143564087863a026c18b8297001a2bbc32e8ca903f2066c6668cb51f36021c38786ad949a2d7204dccc10d5e1ab418b831d011e225c32e86550cb641e431f87cb221244bc440819b0e12026c66dc6170419330635786ad062e0c7444b865d0caa196c31f8ccd19b607e46608cbf1d6e27bc1e64cdb8b4a48a485b81eb0a82151c3788cd98e022c9a666c3df07ca17040d386cd1f96415a662c667035e40da661cccf19fa09bc0174cb59dd23c6c13b8dea995f11f491344858c821a542428e0699531e5c6d84ca78cf20bb4619406180ba018464fc67918650ade77f8f0f056e3cea64ac6250f82408a641cb5f098e311c3158c6d841a408a62ac71909962d7a628c1c7033607e2619cdb713d727ac61949c18e2a27025a3d1ef137d2c4638086f0889f016c2274ae996223532410cae91d51002630882d9001116d641085b4854f0a9c5a38d6298270f3c6154b6998a2353243ec87d18250b061608b689623381c0858eba92b72c444ad4c53820a381a5a3cb471e6d22ce4598ea88b9710bc2e585bc8567314c1598dd502223c7a629cf5d022237aa3b6c2530ed90afe15f8d9298a336c40818e0690fb21f46f781031c4521f6088810b1b1d19e643e867880eb015c03a4c4b9ff6154a61acd4d1b62044475d4b698e1e2da2618c4ff0d1200243278c3098672d743898b5896bf316460b871718ad2c666e68d5702223c1a346c56d1cd60a34346419fa182067a345d21f1632489a0cfc19f0d15205e40b8b5e86b3356c6ab8d6f06b235aa618c60f0949019659580648f93134c3e44c139ae634c40838d389797363c7088e25061e3832314c5eb0c512f1e6f98dcd056e3752571c2970c370ae43ec8ae2861f17fc2f1861b214a0c3a571cae31d2d0ae65e382b91e160acc7914bc79e363d8415b8f0285730af415c8efc976712ac47d850296df10842814297852e3c2c77e82bb1c210a5e5b78297056e389a5b7cf23057e38525a4c29d05b22d2477f4b67885e00ea5b0c03b1cb92d2e70c8eff0cf22d2602d8d9292b7256c6ef4b478216386259fc139048d2ce6376855280072c8c0014b3799d22442000ce891d7a000474b4b35816e0032599cee91ebe00047814b3187d62ecc54c4b2f9ea23bb41a38e70965b3dac7838f650bc2364a2b9c573019a473a595c5a517952ca64198fc2964f4624141487d90fa385414f8e10964b04141548dcc90fb0a8c43e4b23822a043c6f742a7854e35cc0868d38916722cc7034b219fa214960dc8524963f3b0c7068eef116e3bca488c8e9122a1c5c4884b1d885e3cd258dc1f721150f260bd83c880eb00ac03a4b19870e1bc258bcc17184a30343ba8c288edf1dbc78582a91c4d000e698811300052c465888d31020a34e2588c109021e363a587c0f303f12c2e0ce8170960f14f4378496183c207e2459c1091a99208645982a50546389a40bc96109962d923b7c2ab0562384219ad0ef066a028239dc42708210a9e08a81091c450a0e0d78590843b255c37d86a6806b00d439d830e806b00d4153413385062082000c5e30bfe04cc40b881920821dbc10e80011ef9110e3558442933b267440ac4cb102903de07b89ae8153022408380a8933b26742649138815310ac23385e1015126764d784cf1339293e2f88a4e8927124c2a94b058ab647d2581c03f038d2c0660a8c2307fa302a57fc26d01852bf68198c3b098a313257bc4c513592bd60b4855b0c1111c6324847118ea09aa4e7c9cd139e0ff44e54937877224da31dc4530c752a1e5438aae92632bdc57a893118592be654e893d00e627323fbc7f718320edc5f84af795322b0c1dc8a8a95eb0f141e88be08fef0f141e88bd88fbb06547e9463b8b3e1fdc3b187dd0c752bce5be83fd16f52bc660683fd182d2bbe7788df304ee3c8a576c34b06bd252606589488fa319ac3e84ae9a42a36c2573cae70cda19ac5aa4ae7983e19c45ad4ae595ca2d0c3358b3e95cb19b43388b9e95c73afc15b8e9c94bb475c53a83c314b90eae1d587031f592b8600880e710ce14b24adcd63020638624acc95b12b12b7e136826f04e63a248138db08c5f19647c9862f24492b7656e87668847225c2114a5b8a82296a2f2c5e10bc9292e1fb8a4a8d5307c4354447b8dc211ea235c59d178d10de2cb846a87930f2421b49ef834238724ebc5571ce925162ad8f548fdb12d43f6474193de2512046c08d0e811bfe2f18db28c671bfc31949199a6a275c08489188ceb285c1db89d4890b121415f867495bb1dc4460495b87660eec4ad49bb8ce226ea460c4531181292e2e685d914952b6e1d5800c95af0c6c006490d87ee0fe44864ad5961e1162569c3bd1cc92aa61db8aa895a33b0474583491d612b1e38b8bac95530b8c6ac4a7786ee0e8252fc5670de12306257900e83530e2c0d4839088bb11641fa883b0daa1954460414d88ba053252ac83b0daa143c2d281a70df6295438483ab206e23044094a5b8aa208d43784a59894a004252bc6250d6129562d281a70df62dba278c4f123c9294e38783ee8917) (ReplayFast.packedGroup 6 0x34433382b70c7e180c30b84210e022b143538287053a164423982bf090a383413e8e18890b121413e8ef11c8a3bb2242ceff089e3b5215fcdf31b1e39146f740d19b9201842ee85ef11aa03442028eff1e76386402d82be880b09f458f424380fa01dc63b901d012604e437d82872156145404691bf080a1d3a046cc770c9218a2031c00100c617cc14580490909018e01e80010c920aac04e80611222091c031809900ba090c33186650c7e07fc90f808d041a1bc20ffc6490cc618fc148845f179e412c0ff856d219a1bc420e820c8487026418e9017200e0b6c37d824305e745dc14dc1a11415090e04c900705e61f1442684771c6d018e01e86ad00020aac04e806100c609b41488bcb020a377c6e68dc31be2178c14d4105820a09a2045cddf021a37ba031c03d000202740068063203a30cc27f895719020ae43b783850115018e01e831d001a0004155809d0c92018448882470d5a0bc41218dc9070619847ca863f0c2e018c20e904b08bd0e0e006866716be17bc053829781a22352121cc7705e61bec1ed838308fa07e414b8ebb021a381a04ec243000209544868285063a0c5480b89570042027437d833b071e0f9452a90871db9090e0008255050a00f415586490d5a08fc34a831d121a21f4121866108f2180c7ca863f0dda489430b84210a111ab65a391ef1382265a34ac03d00020a14155831d04aa24343248c770c52198423e8f9508ee18fc8de8617080a150c71b46298cce17bc2e0403d800200f421dc28b0be601249018f83002a186a01ec65d00790f7600d9066866b3bfc76a8f3b1c320cd479a42699dfe3b541878f388267314c75440d19bbe373445b8d8e807b0aac00086490cbe003409986b1048e034401e8143071900f632f824701a20ae464086b10cb619241ee803c811b185c21d8b6e807b45141348fef007a0054011808d0c7e10ec66d8f8681a3034417943dd848e0bcc1c68e370c520f740fc4629892e027a099c65f000219241ff83170266405c8dc89568c3745dc80344d982260414711449996be132c64144059a3a345c7228c9a871b0714870838c87bb13fc7f783db05e10bce049878c8573333c67e827d19190aae15585eb0002192431682b9057b176459b42b98bd618b43759022856f1924333831d166e3e52155c0010c921aac44b85eb1929022e77f8f3b057a3cca043c08701163cdc5918d72811704440898d62810f377c5918d3080c30aac15b4001800208ec000804905e617cc0458ca700c2021c10982b9080a48241ee4405880a04c490490c107c1101644b920907ca0f84857815721e50ae617582b91865021e653800d1f06021c61982eb01ca0f768bb83e080c3022c000840500920bcc2f9806107ba199432c922707ea17e431f868b10750f7600080490931022e000840500920bcc2f9868f0cbe1ac426c81011f06022c17681310391022e8bb81c703360f741e68f611e663c6c0458dea89b30004024865f093317cc242cf8308bf31440e44061800601845a34405847a00021e9cf3508ce3cda179c23900010ade79d86911e710aae34b869b1ee10a5e67f8cfd0e9d000e0018d631bbe044479b4087856e2f1c13982aa8003021c108800101a20a5c65340bb81760842068c639167e1ac205dc0bb01a10aae77e82ab1e450a5e0918211016e03420edcc0b095e3072068c89f00190236042850300c612aa034c03f20f101860308296800302340438ca700d2000461982b9056e25840684069811a021c653821108fa195c330831d112e18fc2ed8ad90c2e091c20e80691295018634a869f1e75000604382eb053a08440468ca7011e03bc136896103b60914030803f010a109c1e98000852f3cdc34b8f6c83b72584123863d0a16293c6a68e971d123ae475d8ea9085a015c08a90fe81df084400680c324460c7465b8cc3007e091c375922115b1023604382110cba197c32d808d001a443c9118015196e330c82787010c52355412386e31f0e0212046c087042241e401f8639048d021e0438321062a03ba043c087011a03be5718c32811b02341678313001a021c18e80ef15de129c65a870f03b6376414b8473195209040fc85a501e60764008861a852f141c07981f91951076e34a8b47185a31ac62a84d1097e312426c8e0481df021c0468313011e03bc23e85070a16487c06184990c7a012c4ca40ef811a021c0ed81f9112e023c189831d059e03cc07781dd03b20a5c32b82f3112e0c7405f85a51dc2180c28a87010e9d0bce44b8ad8852f169418e85c7018605fc025803f1f9610147ed8d151eca39c47a890370b5208347b741db811a021c167829d0482076c14b846308fe08fc6a68e971d72061c75e4297a1be3adc75f8ebb0d2a24c20edc89702fe1e72046c313001a023425382f3121a021c18e829708be090c239848503f216940ed861b8b221c04301c6570cc23e5431f85fd960e185a253c02f0bfa3232242c657121a2b6222fc087062600340468aef1bb21a545a3823f10f90a5e189800d195202361898087011a11f4121c955052e162c22f408d890a07e40438313063a121412182f303b60f6c2d281cb121a06e441d9025047e0ce4224808d1d6640dc2538661016602fc7ca863f0dfa009a253c83b204a39bc48685c7198a08342ee87091c86162c2538fdb1e0e3bb47b68c9d1c45))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c0c282bf0556084c5988fb91f59002e00180b30002002c041807d047604e410881430c8600dc332838c806f04e410881430c86352422c838d1a022c2c83a400b83fa000c05980630002091c00586891c3e137c7678c9e801707f405982470092083c03180030002190c005849b02621a0c2e880370cca0cf201bc0110c86061416d85010dda1b542fc862e80170a740fe80b3048e0124031800302020004321803d08c6137c332847901421a0c006831d2002400c2fd8015002e0cec01b800b04e6186c77e8f1d030e356a01ec1fd0166091c107806300060004321803d202215b434182db244a1b542fc403d8166083c03180010c861404340808b01660004107864319d21764636400381660004001874b00c600f470f80530c861a142e986ad010e017411d82110c9e02640ff403d80a6000403180030d1202cc356895b0476084401e86651f5e0f7480b403d8166014c03186ad12b60004001874b0c861a14306803d047608443448495106a123c0c2850b243e09b421386f10e02016c4f5830119fa33bc238405b9796016c0828b251b9a370c37f8df080a70004031864300061a14306860f0ba61d2c24780b3203a30cc33c808f0092091c02e803f109a02142b68064800702cc03180010d5a014c16f807b042208ec32180030936425c341850908f218142b6922480f7014c03180b30002190c047807b0cc6199484b808100ba00fc12282971222022c0428bcf0c1e15b441690cc8117244463640818002018c029807b0cca425c14c86630d5a02cc321824721da181431e86ef0dce1a0c07981f903023aec3e4849880f7014c047800105be018c0598643001a0124077866108fe11f403d803f048a417c14b856d088a183c169407b85be091c302889f161e1a0a029c0630d5a02cc000864300a6256c01e807b0cc61994221921f0a0e1a0415e8d4e80f702cc03186ad00a600f44ad80010c86003418e82450476084415c8c8105ba022c3308473066a174c340860d0a12020403d856d0de21c042c882871589022e05980630d5a256c000803d047600341228dc90c86061490f850b070617342f88f15083e020418385510eba377c0fc813280a7018c35680b30002190c024815304da198c332829105660914029921f0a0e142c34084270882022c169869b1dfe386479a8f0f0bfe094c2f0845685a724446a7408b9e123894790876d0115014e03180b30d5a01240a98665056600fc12286630002190c04882970c7e014c2b686f10daa0834416860f0889014e01f829d0c8602146368a4f00a61a047ed8b2c8567091c82e82a682a7012403186ad01660004006831d02a6091401f82b308fa0bc40c2808d205a030c80c85dd0bde37947e58427210e390c16983071e6a2d8479e42d396960c0c5c242b38002018c05986ad02a600fc122831d053a024414b82b308fe3e5430786811c0a0b4c2b690cc85a702140298b2d240212ec62342b3830a20948164153841e0a9c23e8184816702cc12a8153063604bc092800d047232a20a9c0010166018c16986890942387c36588350e96095440582950cca08fc735815308be1ab458c8f7f0dae0e2c1ac82b300ae27ac40b8b2c82a71ab43ec8c3481670004031864301661a14306860f0d121d2c0a9829506361994356823f10fa0b46345845e82a7054c19140b380c6000418a831305920b44356800d016607f411f823910fa2da425381f90b4a117c914819b0a821544378868b0e0210a219acb3718d907f6031831d0002190c2f58605166e2b62059c06306260c54356800105a2090411f81fd066a024457481f9245202cc05f8832866b190c6dc85c70bde1a0c3e6889309490c3e3a9848103090bc60c286190a1500de79c8e25011200dc712400b80162c746b14297852e1a7c34c8f3885b70044280863f13b50a5e79b869b1ed509a66178afc84b3256c45982a708fa489c81281b9107507f623e92270be206120a9c6cf0b8d02866e68df11a62061c6f6408b9dde02847b3403d8116136401e405b84d2377a01bcf091ece3d4c73981fd00b6483c1f9803702a645820eccdc91b7a096446a84050bbe2d2470c400b9dfe377c79c800b1ac5018e32f806280d337b47828eeb061e3d9a031c06300021a9432780690002190c03182970be601247648013002a006402681c918da071c0ec88b080d32194108808f024201a215fc3d31bbd0aae7ae8deb08ce3d6a14bc6a50d42091a031c65f00c6219403180010d461a947648049009a052422f406380021a8c048806284b30a5c6e4424399c6334468c844f1935068e0be81a2825b066c4e240d184de3c72048c3f707f22962031c65f001a000435086a5048e190c03180d10cbe003432d8211196e330c31f812d007e197c32e902d20f23e1c04a8091043b1c042c840638cb6018c000408b8116363a096c135113d034680e809d89fe255c64082b91c6d018e321867d18d900f670c81071e6d00b6324821c8003000421d8063007a0004155809d00c2091c041807d01a2198c3328b5f0822090c094812d04b200b4619425984da0a7412c80e905b603947028931166612bc7ae424384da0cd43b78c3304b20bc490483e081a30004155809d0c92091c03180d1025204841c640d1807a0c7400680010556027432480611222018c123807d00ee090c64082b91b92) (q (ReplayFast.packedGroup 6 0x15ac16381bb1f4e2a9c1d6883b17d62e4436d8c4483fb2a945f481dd832a2aa20edc175077a1c720d4c19f1f4e407c2b580df095a136c16381bb0352303454c878f183d06a61d689310352076c56141a9872a0ebc41d800d060607740fe81a917ea2e7c36d8c5c835303340c081a883fb2e3c0f1cc430db62fa20eecaa5157629cc0398169107d076e624878f18c5076683f809683531d0c4de419f920a21ac0cd85390b4211cc8094181a1f21c3c7ce415d82ee0ecc38e41538ab63e32077c19b01de48aa09ac19515a504ce852861e82531bd41ba4127990a09dc66341058d0242f2077c1c102fa0102070c4c10431036e26684d3180903466ff8d87021e3d2a05dc3d1079e298a05bce0b1d6a0d4c74340b395ce19ba054c559032a1f6a050ca0f0796281a04bc081192e2f0204ac99b00b7016c49c408184020202046ca0f010f0f444e4408199ca29e203dc3c5126d01a61e28a8680cf134c0398005064635a2032ca0314e62c4c5bb406392862634030c9750db6257202dc3d1130100a608681131a4d000e0888d8c8003018c000823300f618e40308001000608ac04b86b100ce08a42e8868f0cba197c1ff800d209a330c6f28cb7042201a4047812722a6409483c80f9010201940cd8fcb0052011c24b86210bc2164440c87010f861ffc721805b0bca1b1c6c4407b800208cc03d800100c2000c03382290c2618542e985d1046a025c115808d010e407404790a922a646dc0bf819b179e171c0e19025017a0774657805309460ce42c581a8810f000400186ad0422021c826866505a102363568067045217441f2896107be078c410901d20ae3dfc7c0407b800201840018067045217441158f97042201ec7e786fb05e501ee030800307ca07846c14061800208cc03d80010446000c16b822b0422023c03090790cb6195400c8c6c80c3000c00082d70456084404782e5046a018403d822300ce24445e79025195e1124046800d063a22940408f95133a311a046c6630141022e65b903680f7000400182d700f60484116821080f7000400182e501d2004416b8067046a08ac0308211024e048c35880bb016e07b40069025114a112401b405381623ee40dc815c800700041198002806306841c84003800208bc000808b0cb61954001865d0cbe01ec9118c6d0c22185431f83ff204a0124029901d0c72003434780810b6a01a46f28cc3196e01943588621006217842e58bb3103202543e687c308c21afc37684030f56154c2cb8b3d13e605cc196407b800208bc045865f001a0004029822b00f5022e0458003000208bc0544053800208bc029408180d23794217806480a7000411980010446023400180b300a61ac4486865b0cba195422e80811a9e14f42b691571765014e059800104461a8c04880528167023400180a984b21ab2050c65918d9027607b89be8117000411b8231000618f4356808b12b5023611a800080d301a46b1408b854e020e23e850a810308343e6407d8dbe1bd41e4407b813a0842001c00300c708bc000405b9e7a233c7794003800601ec433805b203a00041118c770caa08342e0405b8002000c02d82350d6201ec09e8063001a08ac44f407b80c60034001805b000208d435884eb09ee08ac4338dbd013e0004006822b19020ae46de865b1c6e00b456282231aa901de0ed84c30962301a034cd5b04de3542032ceeb01a23cd2031c65f0005016e001800110ce1844029c6430cb631b2004caf11849000e00080090a5a014c001901d0b6a30ca001c001001214b40298c330b6a1924031805b04ca405c2e386fb002a008438480ad240644040014063800200242968053186608d4030806324120f92031c0631c32389c1578e2080c7018c79d82c11e65018e15882ad1ec1014e3218611106a1b2c2ed4009800208841118053001a0024486805b0092018c32486470c8a32dc661800b1ad9018e000822300a6002402d890d041a296c2e0835718ee0f84177405b921a0c747ca822b0422192415b820d15b217c402d87cd046612ac0a488fb0a01002600082230c860c7400485cd166d002600082230c861a0c02980090456084418e800d041a176c3e6805b094a04f444f405b8a7a153478a4053816e000411180530422192416c890d041a198c81140538456000201ec4b50996307201bd089188e315c2578c60801706742c840038422199400682b90d4d0006000864300c602cc00181fd001600dc34486852022183c01e823b00a6199422a89d9001a30c4252855d1b79014e61986430d0a0a5c6a48b5f0b8e09b402981290242067c1084053852e19e480e82bf00d22f2c1548f091b9a02a4783403d906a1a2414b8911048e01240a4849f01c6039c18783e50cca084c1458d7f1ff23ee45af82ab108a0f3201bc063016607f400582970a56244400180010c8600dc041807d0476014c01e86610c7e31b430780b90cca003414b829d0486084415c81d905ba1bb438086d50aa62b145758ffb0fbd014e16f8121042100f603180010166000c0fe800b052e14ac01b80831a92116411d807d00ee0a744888243007a04d405b800f0bda02347f883e105d100f65af891104220afc16e82ab07d63fe40af8b16806f0a5c4888643041e091c024814905ce038406d80e901ca1a0c3078bcf118e402401b86650902400c8b140379222) (ReplayFast.packedGroup 6 0xf041ae4313a03e0c4c429801109b623fc1fa90b111ea01cc02d83fd1ae20fb46b3442b885635e2187c56b0022006400f808509c218f4187443b82d2060a21cc951122110562eb85d90ba6173420a805b09ea105402d85d70bb2174c2e688f9087210542e6805b0bae17644a74415801a175c2e68667082a11f480f84ef0156254421a88d6882b175c2e6866721ca10548ef845e88731c5c48a44358732000220fc05b038910661f68000875f0ebc006441580220fd41fc897e8823076456844098022137433f8896880b3b4c76f834b1c810246008852d09ba024215acf111e020ad470d440397ba2f5c1fe8bd887e33a7456f8ea887d70fac5308b51078a2d321f5c3eb078232821f5ca8d07862a0a1c8c1f107210f760cd888287a713f48e843c982ee41521c8c6a901b107b618881ec871709e4788417d82fa112a1c1c7971e1a32a20d5c1ab04ba415a1bac3f5082a0042154c2a9133a268c57b89be85532054154435da31a473a1accbed17ce1e445fc42a98552311c2638c5682cf03343e8416382ce058c39243578d7e0b0219ec3d922a10cd60c689ba8637167c3ee9102861f0fdc1fa844485e7086c39142b18ada0ac2178cb4f1312032c54442ef8b2a164c48142e58cb23e4c31f91fa85773c447a182bb1c350b6e0278d7e85b3476c62542d78ab6147a169cee9068e3d32168d01d22ed0b065678fb70f210afe325868c857b1c4c5c342b7915e2dfa159c4bf183d0ac63718fdc82fb050c222414d89d60ac42a7817d02990ac607381a514a10abe36f83d5103d0ab62d38b5f0e263062155c71317c5082618c8208811b12cc0464269896a08b2059c68f0165003e048800e80f712bc03d403784d200da154c1010f91002e28a800a854f15b427842978dee11ea090c1390242024405a80af03e22ca2145c0910ef10a1e905835c84cb152c34942599bb62152037c39700dd094e204852081d703cc00880ea84871c4c54d42358e262892119c3e11e7d053e27e8319029e464a114c4bf1821086630886b081770ee405d414f89fa053a104c67f12be26ca0fec1f107be07aa0cfc3fb244904d62ab90fa8153088c123409789a2132c602408d860e029c066845302360fc43a18571240d0206171837880f70ff42cb821880b715ac199805a80d3114c20c84af0f0e14ba02dc56b00d23f1c43583ad075e06ec0de800d1076016c03d8a2513362e1c61380a702d20f8404b8d9e80f73f1c0dd883b075a15ac435807b00c624ba03dcfc7037620ec1d7800d037a0eb42b5886b072a029c181807b20fe0f846cf808113aa285c09a8a0c810341fc0b48a7504122de203dca3f157a07745fe405b9f8e06ec41d83ad0ad621ac034808112ba01ec490893912ce260402d822880f720ec4ae808d00f61c540c7407b9076257480f877d09ce0f848ab807b1236245c48f84f3123901ee03d85970a1a156c0cf816901520ff473b419f8b3a24cc4b6896912ca258c848819508a6106437a86df0af9063e0cf892c815324ec36d898281030ebc0068fc7037a06ec0d883ad0ad621ac034808d0b42029c0fe80a90d1e02041f08c911b3e1c1c7f990371bfa0ce43338de90be216a46fb40a9814e20ec80f808107c2367c119877d09ce063c0548a1f152a30245ee8bbb0ac20e7a054c1691392283c50c8a1d0152281a119cb85046330940b48a22831f27ec5348b7b031e2dfa0fec3af001a01a40538fc7037620ec0de83ad0ad621ac80f8395060641fc1f08d9f0e2a08c4119852b046a0fbc3dd82370e8e047c0fe423793a613cc50a4235971e29cc0ed8a028467029c18186af1bc108c6256877d09c208c411983ef02d21ed44e98f9d147108ce539806516ee2e7c0ca87630dea2212118ca3d157608245fd422d819a3e743a180a7238508862b08733232d08062b08200831f01cc20c80cd0fda122c5ee40698ad602341ca901f044221ac1d683af1436249451a89cd142201a40068715032a0c0c51984e7145a03340c742219f8e15ac046839510d606ec1d683af10760034481822118322abc5cc86db17e108861108a9116fa2f643fb8229832a2512110d01f0e2a01a4114877d09ce08844c2893d0db625aa110c55b060608840b483ef0f7219348fa8af9030508a65cb8aad0db62fba110c96b171229b43c78b928433106441142018b2e05a41fe843923e9047e039811e83ff406c254408d9636023206fc1770659023604680df124215ac43582c7127206ec1d6883b1302259c4ae8095832a02544a240df811a037c0ff892d0e2a24ba0ffc56b058e06ec43580df011a0eb441d895d033e1c54031419f931625cc36d8940811b3e9c0cf81ff1432407c2b580df09b621ac4e48a1d019a288c512866b17861f8c38f8533075a02320ffc19f072a08641d6820110da0c2438a8a3b13aa285c33a81fe8433067c1ca83ad075e0804006830301be21b451c89d3126228540ffc0cd032a063a0d4d1e707dd067e7d381a903fe067c10083ad1f8e06ec41d821900e608840ba843518422f6c5bf8c1b16263e840a942218ac22a4c54d8a950b3610642868a7902ee1b7c2df902084332a3c5eb8c0f0e52301a100c5a109b6115486785b10a7206c480941ff835221b480f856b09b60b1c0dd871503fe1c541ca83ad1076080421a8bf717421b6c62f420186122a340ae8a8083ff))) (q (q (ReplayFast.packedGroup 6 0x26dc27089a5065225741008024842b26bc80f856b00b6120c22985050636257436a82530da2085417286f910250c6e1e2892d0a1a165c18d898b084717044d0802486371bd418d40dd81ba108a26fd14505d51376139826f1bd6012477444d98cc60b92055c4d917fe009427880ab1851136661484dd004a14ac61484df001a24fc26c837118c9137626e8abe89e30ebc26fcc2909e2137c00044f5877e427a279c339105234ea278c3ad0a5600945ff8395148230a41d9832702ee31ac36f8f910f421e4c1b7878b0f6a1e6c277826f06aa057c0b4883b18c913be1ce83ee81030eec04044df873a0092171c3b705c6095a26ec02506e231941d6800107d2170435f82cd1481136652081690ab62d941dd84d903e241cc39587570c9a188c3dc83ef072e0e745ff800d0b82199435f860918ad13665b283bb148205dc0b4855b0336137439590730c9a1ee41f78395072e070c26c8bfe89bb2d941dd8a4109ba2ffc1cb832724120034125836f0f5a1ae445386df18d513767c08a4102ee05a40cd84d98b821afc1d685171482421c1b49057202e199483b8c5683ab06841d686fb03a90e46017839104e209bc667439199fa09d4663401180220e4225dc01117a907b600881ec85cb004417240f1802203c20a7c011029d014e0088052896700446a744af80222caa252c0111651128e00887c08943004435e449f802218fa132c01104c9126e0088734893300442aa40dd8022037203cc01100f1123e0088832891b00445e7448b802235b2242c011215905fe008817e8903004456c40d98022036223fc011114111ee0088d54841b0044106447180222032235c0111fad119e0088ff888af00447dc444f80223e52224c0111f25110e00885da804f0044013443991563b5220fc0bb232a2a6a20ad1a31816307425c8c2888133e6c05643f9802220cc0f443f79c7e09cc6ca40c382b2030c82780210d750fd672c82771b4d03de66a8cd70b2102761fa80f7013a12d425f8c56813b02741fac9b507ea12f426089ac87eb26d44d484d5189903de63080f70996313a1e1c05b0e110e3e75980ea86eb0044158820c84b309647628ede86631c1c188c01114fd06960088311034a44aa189d20900190b661cb81dc81570e5c00040918e2a0092032c6d3015500960128a73012221b45d4402594062e1416c8973004a05d40488ba9175a0f140e5901f095a0c4c0328b8f1f623e9c5cf8b97019a08b422991cf001a1d943b386b90ee21234572852b07c21e148794065862602445d4856b170a0b644b98175175a0f142b08065172e433c2b98b9e80cb0b644b9817500ca1d94326876a80cb2e140488ba9203e12b45d683c5039601946ac85c106e215c42bc86bf174a0cae1fe8fed0f210c4e5d686df0a550b660488fbd175109860ba8906804b0984048802484c32eb41e28091175207dc4b9805b04c2198c2f886610bde003488f8b970b822e940538b770732449c0dc8dea84c300445d683c501222ea4501817503ee25cc0e5805b06260cac380856b203e1b34256833103420e3c90885db05b21d547f18f9d10222e7c5a190cf04c10b660488ba90ad6168416c876b083a2e3a198c01101222ea450181cb03ee25cc0ba8bad06260cac36a8ba50ab614343668701078a016c2d08b7700ca1bd43b2871f108e0cc41068f951f26191c5cb800d014e0e646f58d1105050cc6316852b0dbe47dc235432b8022280c0488ba900b6170438480651aaa1d94326856b0de218ac3b58b8e862700440488ba900b61b948fc8708861f3eac00642a580b607cc3ce40ab8e021d3c3334091958e2e12012cfc71751008e83a800c803f1bec9054019833607cc20f40118022007c21c4011803213a4008401f802224a404880250046007c1fb8011003246643298867018a2b841ba88e7112223841ec857509860cac8e74091803e23aa012c01f10fd008e00f801911de237a00fc01911de007c36288f2803f007c445801f0e2e221a00fc3f7002200648cc8ae1003e1c5c44c837511fa234410088ba803f0fdc00880192332194c43380c515c2244c44e83750782473c4808fe30aea130c8d640198022006400f830f06260a940428023004a02ac47988e700e60f0c26e84090122244c44b86530d4a0cc21e1c30f054a008c05588f3004a23f418988d10b8622ea198c2fd0786352c4b08d6481571b24187402580460c3c008892910e5008e055887906260c3c055865d054a0fd400c80250046007c22c890f11ee24042e188bc81571c5c05542a580220fd451740ab882a0c4c2af830f07ea175c01188631122292c22c865d0ca6239447080ab129a4444465826b10061bcc1e782cb054a19a438886df117d0a96431855f129a203c3a4801107ea00641fc801f121a0cc4062808511be01cc1fe91b11abe0a946c044158626157c187871710c61974470894d10063f8c58980ab11950c4e187801110fe24a43938886861f0c3c43d887e861f10e42b5886b07ea004421c830f21620c4c43188df00e622440ba83f5002242c446f856111d602ac4658fa316250c4e1898439061e105438a8878882b0fd400890b1111a105438a88f6882b05d400885a307f2144438a876b0eaa3f8c1b28e3711b90c4e43a83f5002210e418790b111ea01cc47484150626194c2f48fc703e6407c44d84ad0196) (ReplayFast.packedGroup 6 0x1b40788183022e04740c58151014e029426b855b02d61d343f2409180b603ac5c1809101d6016c5c18a0116da05dc2cd801112e20e545d583bf0dbe0eb45ba83af08ba0c0c5d1815d07de14342ad8b8d0f6a1e1c3b4856d0c6e1e2c165841700da112c1b08e951b6a085c5a08317048d03be38386f080e303ac02d8b6d075e01c407781ea80e306f403880ef872a03ac02d8b83140200444b883ad16ea0ecc18183ef0f761d1c3da82cb02ba2e340bb80e717560f7c2ce86df0dea3f043888b9d08ba2e8c32e850d0ab62e543c384b5014e121c08d4071872a03ac02d8b83140200444b883ad16ea0ecc18183ef0f7219340ae8b8d02ee039c914855109322e8c2ad818b00e203ba094cbd3170503be31e8129020637e46f08239045e37140778dce8253386c7148239045e383c70980ef8bc648cc2ff813281cf016c07580911705004602d80eb17060044048cbd30049004602d80eb012248ac0f881a3097605cc500865d002208b45ca8ba3173a039c27e8b8d07fa08840368321028d039e190814a812303ac02d8b8317560eb4048805b01d603945a080e7173a2eac33880eb00b62e0c32e8b4103e20ebc2008ec705ee3a6c751865b0bb903ae1d680eb01de2e040758b8708ba056a077c12b01de03ac5c383d10dea06542cc8395057e2df43898025075e10dc5bf85290f264494094845104962cec89189b3228607440ba89fa8a5306543b18d5913f510de2ab888513c10afe07591d482b71c4c012412b8256009407582bc825703ac29489fb075e056c0f8819b01de0044116865d17022dfc5be82ef0962114c0958b7b086e1f82095c22d16fe066c2d2863709fa2e1c1328319167610040fe824b0ce200bc796812b057d099627e86370d621c1c32d82651f0d056e0758b870e26056c01244bf8cba40620b7c94d235105b625f86710a6d056e07589fb08ba2e042c9896716d605dc075865b0e0e19540ad849f1f0e2dea077cb7301d7476422e865d075a03ac38b8b7881d705b438b8b9902de25d407584c320222e42075c0eb0a520eb42ed8ba7032a03ba0b7c0eb075a176c38b8ba717320ebc181861482db197438b80eb075a176c2948b79174e2e845cc8195096203be0e8817b16e103ae1d68719004a03bc41d8499037605b40b785511f8603ac2be40ef8e2e0eb45bc80ef07662dc2077c719004a1c5c077865d173103be38b83af01de2e9c38c8025072a18544ba822d174212c40b24615872a132c0b240ef85ea0c0c17b8975168a07c407281a3097603bc0a345db8a520ede1e283b716f115f62a883df03d114a602d8a7114d21c5c53a44df875a00c226dc7511b22040c6f141a7834e1c1c234c0ad20ad0fb60d383db21250cc60f881c083cb185c22141a59e6637ac1398f1a802300440df87070a510046354801109fa2b52008c01103e2066c0e081a503ca003c18c83ad002207c40d281e503f908de7668dc704e63b6a116c1f10299074e5578717152106a614b8330833f291451187170156407c256818f046e170430a89d3078a1bac0cf822d03a6136c2918a39060606a2116c2370b82288c375819f0e2e02ac80f84ad0b42063c37d861513a60f147d384e1146628e41168f9d09061ed478c83ef13ee02b4299419f94461c5c055901f095a08dc2e080250daa28f42b586cd031e18544e983c507da0e7426f831b1466165c0e984e11472114c0668f9d0e861f4c08e846900da067a0e9ca23046e170436a8a3d1466165c38b80ab203e12b42be81f70b421afc0c783ad034218544e983c51452455c1fe91190f22028c3f387eb038e3f8c3eb918708d215e422881d31c6e040c63842378c2a288c2958237004915f65118fc70e2e02aa0eac1f11d5a066c2d2852f075a3b740ea85ed1fea15f42ed90568c2b288c38b886d0155184e37086e3063518461ce860f87362f8226fc39d0a450b961b49056801b0b94006426d84da137a306d15f001918268cd800c8c0b09b444a401f84da007a061c26d018501961368064835706ac00644d989b20032301c26d0f5d0826136820880cf09b4033405380a60032016c26d00590e36136838c87570eac006428784da0a1a2e3c26d0b8d17de13685f687cf09b41f345fb84da1dca2f4c26d158917961368c8e8bc309b4803418584da06122eec26d1b71176e13689aa8bb309b480645d7948e00322e9c26d0ca11736136920a89ff09b427f45cb84da27ba060c0c1001916fe8e3800c8b6b45e4006457d84da44d22bac26d233d15ce899800c8abb09b47cf455584da255a2a7c26d1fe515361368afa8a6743cc006452f9a020032296d0f500191486136864e8a3f09b480b451784da40ea288c26d1f9514261368ff08a0b09b47f7447184da11c227bc26d206113c61368fe889071964006429985320032109c21300190a26144800c852b0a5400642918522003205ec0bd00190a16142800c84b7096c00644499f4a0032058c0b10019098e1368262864709b4191426784da099a211c6630019097612e800c85cb1bdc38084d884a720dc2b1805b10761b5422c86d104a60f0c02786f908f235fc17288128637112400642538be21b6488f421588a211ba0c7c0ab031e3ef44368940831f063c7de89c2831f3ef44cc83c5203e08540c7895d08f211620c7c92d0846072c0c74215a03e266449689af042a)) (q (ReplayFast.packedGroup 6 0x41cc8312866300440f6c1f11d5a17b40f6819b0b4a0c4c76e86fb0f7e15740ab9056810b0174042432983e2360a178cb3b05e20ca4012871516890cae0248390865301a45a242f185e22d0217ec1c3038a011c2a642f7833622a2178cb3b0e2e2d12175cf811a1645da174c83b18810b8e41d8c5a806b09dc01a42a58dc617f2143c27109b904361dd810c84c3156c1e441ed83e207b20d5cadb0355019e3478066831712d431d4181853a0a1a029c0bd00a5047e56e91ce80d30604034811f078a1df43b0865d065225740c582bf134225aa0c5c11f00d206041e2865d0ec21df4494832912ba062c2298597203e12b415f86bf059a0cac4b4418b933e26a4100896c8303407c256892900d2047c1e2877d0cba0604194890303160afc4d08b928317156c0668f9d04c21d540398b051711060608f8069078a0604152877d0cba0ca40398561125205d415f86bf03161d5c32686230f721e445cd88ad060613ba15fc56b07861fa4159c6f709350a96494877d0cba0ca461c8b8b0db60b344ef8be48303047c1e28269115901a6456877d0cba0ca48ab901f095a15ac494811f078a1d84152839d0cb6195435786ab0d46127c37886bf00d20acc18183ef0f6a1edc0c08623144e28b43c88a368567257449283fd124501a6494811f0efa1d842ce865d00b6344c79a8f6906061c344ae89251246249c2ac8597123a05ec03442a5923627f413489fe823f1df43b080190cba016c08f8917203e0ca44e79157138e22b4181839d0d5e3cd208fc77d0ec21974152811f0652257208fc8ad0efa19741948303054a0acc3b080190cba240c49480a71562047c53787430e8e0e740c687bb14a62c22152c2b30ec2006445682bf00e60c0c15282e3098e0ff4053811f08661d12171c65d14d90a96456876100320acc15f830300e615841ce876905490afe2b0865d127a24cc0b49045126a1fbc39783c885671df43b080190cba24ec4e58a9d1252407c1948a9f095a2a842298a6b0ab605a41598a8507720e5c45685970606029c1f7907d0f6d0ace45685c1014e1afc7f542a58efa1d8400c865d065229ec53e85c314cd092684384a480330a9400c804703e6197416385411f86180c4564221969a033c5ed421980a236f2085c06b004d041e30582188053000c0028107005234da001c10b000502168258b030109085e30384428413395c1398da0840705a448441eb9a0a340a014c7510051074672a8f2b06a63b2a0d1c95d131e0ff44c8410d878e0f545f14107821a041c697410b8216136a001cd91022a000a05dc3eb083e02ec1da806314c904ae202812b1cb60d24731412b868e233208ec12b023902de05b8cc91c7903be29c80ee82d71314605416583360cc20adc56d09b105467fe86730791053e1be8f1682970ddc1f0413383b20f847bd8e7906a63bda095c12b1df60d2c771412b86a60d1c7ac411d9cce391c1a48e7c8237046c4cb84cd0155046e26584c91331045e07882b31331003e072800e81e303c460e84c1132d03c626a84bd132503ae02d841500c603ac0558aa5096e2ad2075c05b01e203ac25c8aa281e3133c25e8a9e81d7016c5598063183903a602d8aab00c63052073c1591962328c1a38cbc81230dec2fd4071815e049405a84a480c701c422e809100c6080a038c09100e2018c008871717a21b6c50640a5996632ec13e8c7c812301c4031801100b6282416c86db179a016c1d7845d060a02aa040c6e10dc6126a038c3ad00b601c40318bb080e30eb403187171769018e1d783ad03960f84031807100221c5c38c80811806117432e8bfd17e2024403e8beb0402285a048c0710e2e072c1f08081077a018c38c8c030cba2fc422e8bfd072a2d4417b886902ca2fdc261901117d50206038871700c600440bd83bd072a0c9c0ca82e30b720bd417b87630eca1d9c3cd87930d721dc41b783731f220d6c124826f0aee14c410b835502be20ec0408b630db627e2040c01105d20bac06280e90cd2124462f86db1475018e03883bd0022024427787b51fc6468406287bd074e1ee4326839515a615c438b80e700c602041d483a3014a27e451d8fc11455039e0388091072a1c5c0bd82e30e323f82052c55f1ffa042c810409180e20c0c031c1cb23e21c5c497845d075a018a038c07100220ef402d8091060a02ac1d68c01032a290c4a2845d18cd0246038817b00b60e541d682e3180101f618c856d0c6e13f4313865b0caa12ca038c09100b60e540088715015601f403883ad169e262422e83190cba2fe45f680a517ce09940d881b7033a053a052c01100b6080450940918dbe05ec1de839505ee279c56987b50af63f8c3c582cb1e9e4682038c1cb00b61b7c1ca817b00221c54055807d077a040418189e70f6a1edc7f1878b0c4646841af80cd075a0314008805b05e22fcc22e8fc1208e2fe45f3835917da0d2c822401181d6016c50080eb00b600445388b83072a0294012807101210296075805b002229c45c18395075a0ebc22e8b7517460d940ca81dd0ec60bdc1818b4112e219745d583e1172a1bd41048885173902461d681dd16e901c602d80eb17060c141d74011875e016c0758b83140200444b88b6d02ee0e540388091173a03cc5a082fd07760fbc3dc864d0ed62e342b687bb0e8e0314073868f09c618dc415828d008a) (ReplayFast.packedGroup 6 0x4b609681c682ff424c162905682f305fc0ec41238056266a03ac42f1032206c3e187390b7a029c03a40898112035e06b8cab069a332a06bc3430682329203fc02d00fe025618c82b904fe0a0466340899a1a333c1a38cac80bb00ac4a14059805624ba02ac05d004d00ae1c2802b0d5a015438b886f12fa0efc044800100220ebc1d6907b131211744ae892b0dea1b7c2ad817708260162044c8ad073a048a02ac02b0d5a1174490896712ba05a401589970b26015435f82d70fde1cbc490896704c225e202ac02b0d5a2574490896702d2015202cc1690a1a167436f83cb064e05dc12888a70f2a1b0c36087a10f4a1ae40cb81990f361e4c10f87f310820d541b781890e22081432080590c02171202ac9970cb6197432a8991093e3e1c3ba898e805700ac2d3818f0e2a24842d3802b031e1c544b3856b10d600ac2d3818f0e2a094c4ae893900aa169c015818f0e2a24e4129895d012a260202ac5c10d7e18d44bc402b80d219744c8885f0d1e016c2d38385203e1df415f83ff0e3612b4273898f0d7e25740d188491096264c2ac8791162a143439f87e70fd606343e788c11612465c02a80890e1a19c4015880101ae05e43c4438590ee0e1438b8860870b21c42b5838510d621421c2c87110c2213c1c2825312ba0e2c42d86db10ad0e2e4388861109e0e14129895d0b82215c35f898710ed0e16438886100d221da1bdc38506f6143c29185f8870b36d41bdc38500861ad41bd433b8b12161c289851506760e4a1c2c5390a860df631e844a86f701242c4835b075e071a1b9cc7919260d2c644435b8a2a143c8a6435784ea31fa18fc3571d960a0418f431986320ae21acc58f22ee071c2c485e886af32d413c831e84e309c41c54331834a09c46f0431f996a375c13a8dc48633321413d8c7e85fb3cdc1408eda85d736ec6d483491b5d0ade05b801084e309fc1388dd6823304641f842af813a0a1a0c2c83503090a3614684b9099e2e72146cb8d097a2e2a143cea11d7609d4747410b8a8e150c28a810a84c714f42a0806a845b252455b80cf14c907fe32387cd0bde1f1a0e6c4ff070a07320fec6af042107b63c185ac839b13fc2e68c7504c5064e024805122ed05be010801715fd046608c827f04f609c474180491b55046674d827904ea36b40248e8481db0a1c13d8eca80ff40f428f407d8df62b2c849407b80f627ec03e807f16f601cc0768b8309a20464403801107fe19745c08af3086501fe03d8b8700fe2dfc0088045945e18dc271856d051a01141ff84be80ff046440182cb031a01ec0768b8300fe0bc403e816d0aee0abc5b5411980f603b45c189fb0abe05bc03e40ed80f601f40808019125229a43be8b7f13f61e3c5bd407f80fa040403d801100fe2e0c32e801916fa29a43be89fb16f601cc26380ed0f1e2dfa076c77d09ce19fc2d6800503fe14f48bf808480ff01ec03f8a6900fa00445c388ad07fe2e04076840716fd03b62c9855700fa01ec32e8b7d0996029c4a688050faa08548918af3063d01fe008807f062e035606a824f0c4a19f408382a481ab1b34369849b111e295a03fc31700f600441ff8b81115a12b403e81010b4e01fc22f815f210e086441e89df0bc101fe03d801107fe2e044fd80a300fe02fc03d8b7d00fa0c7c86182b715e501fe05184ad00f600441ff8b81207e200c2868b870abe166403e810116d61b7c0bb8787082e197483c86a316fa03b48618b7e80fb01ec00882eb00fa29a403f8319001e07c423f8d8280ff01ec03e8a6905d600440fa8b83045a07c417b83131b062dfc5be81ed016a11fc2f284b103fa1ad409288a480fb01ec17e8b8303960bac008807d16fe13ac5c383ff0cba01fc5c08b7d16f6455c57984c301aa0bc41ec8f7307c60d5c2e040d589d60c644d9867f0d62116c25187cc80fb01ec17e8b8300220ffc5c38b810a1a155c32e8b7d00fa2dec0c9811910061c2c386818d0f121fe40e688c080fb01ec17e8b8305d619745be84b1170e01f406a82f080ff18dc2b683ff0cba3f24517807f20310bf63b082eb80f6259a159c5cf05d509a604c851e849f0acc384407b915a01ec09185a70022000438b87b280f700441ff81230b4e01ec0d0865d0b821b34288905705fa07e41f6851f203a421c22f412380f600440918bab12e2093c53883c5115a10d45ba83ff03421bec32e85c117462e5435f86cd04d2029c24d8511173a446433d91eb0f562e32175c5d50935093e456824f00f6048c008800107322dd41f6865d0b821adc288424f915a048c00883ff17460004500819b00f60e645ba86fb0cba17045ca86bf0d9a165c5b6851102ee0e4c127901d02be117a091c07b003201a453a89751252407c5028ba109f21e3c5c8407b86e60d6c1ac833100221d84500817507fe19742e086cd17462e5435f849b0b2e093c312815f22ee0bac7c083610bea048c09d86b107a61c843348b8d00f62e721b9c359066200442d3871714ea28141ff865d0b821b3432a849b174e2e6435f84a305821e7c5c8815f09fa15b420e82eb08990d868bb813d1f010d7e33d867704190d6e198835e86b30d6c1ac435f94ea01a4538435b80221d84000839911590d665bc80690e2e2dd2198c22d06620d6438b801105ee07c40cd8b7917422e642588313038a0e6423f8eba86b30cc4008876116ea)))) (q (q (ReplayFast.packedGroup 6 0x42f422140f592b2048a027c1710082013c47d4065804a1c5438c8bab203e3ef401d886d12ea29d407a81a314ba0edc03283aa81eb009438a8719175621b453a8a0502ea3ef44ba830900f6094c5d3803b203e004407a83b716f23ccc12b81950ec61d94326876b213a2e4479784ed09c20dac5cc8885174103d600880fd03421cf4148825d038e0bc429380f52389068e0d18b79050a03f20d1ca0502ea009412b81950ece1dc44ee82f103ae032c5c884ed09c22e6485c8ba0807700ec15981a3203e168463b81ff08fa151428441a38076192480f8fc70566094c0d186d30f8e11cc380805b0b420d6402881ad210e2b342c885e10a3e05fc04a41a380760acc129805b0b420f0c0d1908706b107fe80f81ff0da6192423e87c683ff407c2b583c308fa3c542e3847a80770b9415f82b300b60c747e38253067200ec024902510da06e40ff81d907c20ae4076c0ed21a500ee7e382bf05ca0acc02d831d0672094c43681b903b20f840ff8239204a390c120823f05720a0413a8e5505fa3cac01d8f2685033bd47238efb1df22d9c6a941ff85ca21b41f081d9057e3f1c80f82b300b616842fb847d0e0207fc1418281005d0b9680f8fc7057e04f402d86fb078611f40b781af08d10afe02d82bf22ee068417285c0857f21b415f805b03b20f8411c8318857f016c10c82fa8567016c15f901f05660bac0fe851704720bee862812d10da07640d242eb85660afc2b5901f058e016c2d0835900a2027e273865d013e016c2d086af06b21c0404a90d48567407c32e856b058e0bac15f86d30bb20acc273807b0372016c2d080ad01123362175c65d0ec205ba0e4c1c91616071208ec2eb075e06c40f881bb0e0e004418a80bb0472047438281590f4e153c19c42eb862a1d6a073c0e7002101d62ef80748487090c54b42df83b20f8408e42db85b60b7c1a98f771bfa1dec7bd42df9dea37143bd8ef685b7354c1a98d7c83a3074474542d785ae35dc7b9842f1ef10b5e16b8d7508623dd216bc42d08550b46236846f08a6306c1fe8c0684e344142b78cb1197209ec65f41a5834a09c4198428d98ee0e243a7426f851a00920abcfdf0386055c3df424b86a639720e8ce3906a63b020c0c18103a1079613e826f1b31051e02d824a81d714f42b680ea8227051c4f28a4c821f043c6a281131a51043e08a810f1b45045e2a1851303c900f601e8c1481e3045c07880aa858b382c3fe416b899205aa075c4a901d50b0e3a08b5918262f7a07fc0ff093a1e62139c011016e06fc175424b9442018c4e8420b802202ec1f18ad0804b01ec01241d583aa39a41a68ee483ab0d0c1a08e4883a30d4c0c8418184fa09bc1a98d9882b7096409588c306920d2c1fb414793e2283c1e78a2480eb10bc2ff80750c3d049e41e8908823705a402c405d828e2464091806300b901fe017812704de09cc63f40658a660a541b485b4809b013434781a1075a170403f80fd20ae0f6c032836922ee3e0409d81f880ff1a3c2e086d3075a06840268649093e08343e3807f05920b140bf82c3023601f41b4847722ed046e2a486eb0c2d01fe03f8a970b821afc1b88c23170630ac5de8635144101fe34785c10da619243e383ad063a1bec0d0804d185616941ed83ed05ee25dc09180f305be0c1c60e80f10cd63d246848428809b1a3c0e8804d023616940cd815b075a019480e807e80cb17041d6905709ee01920adcb59009a0bec0e88c2b0cda2f7c1ef818082372d6402682fb03a230ac336834f01af0eb42e086fb07ca0dbc16880fc809b07445ac8c2b009a2a5c2918c1501ae0f9408d40d781ae170437d804d075e0dbc2df40d798562d640268a9707b20ebc0e88bdf07c6148c60a811b166a035c418870902be1bdc0ad8a2118160b6c88191210ec6278c611411b87b219b4347812302360c048aa833c81af0e2c026cb59185607545ef83cf0d1e0c4c0918301075e00040e88523182a046c02687090dee056c28583df1e8101361898523182a046c24185a5075e1afc36a8701041a308c5c1824b009a028c8128299016202f4699848f181615b431582b1041614540ac804101ad013660a86d51846165c35f819b0b4a08440e3804d02be05c40b08a2106b60b5c00583750fd6114458091748497066c80e826b210e071a0eac3710b82148c5c18c230d7e3054510855b02d20e8a0e8c68f03aa0ebc0e8828503421704172835483ab1a3c1918b83049600041cd8bdf0b8207541c2424b875a07460e883af052a0e9c41881c703360e2a0e8cb5918562f7c1e7855504962e0c1cd80010e0e08e45de83df064e07441d08dd0874f057c5ac8c2b17be0f3c37a866d075e108c2918c15074e1c2437b815b18161b5c8908c23208a1f9c16587110dbe2ef21d3c523182a057c35f86d518462e0c510855b07472bd43f7872f20e62ef21c5cbdf152e148c60a86d518462e0c35f8c2b144240ac57a43858d1e1bec1aa836f87ca0da480a4355a2ee3e0414a813b064501961d681a104220e4465b863300c90d3e5ef83e30303060442e400d801a1c221a2cf33068a3cba18fc31f1df60d14771431f869e0d047ac4319863e32d217ecf271aba10bc79442b99cda3d347b185a91eb50a0666982751a21094618383050245081617e8de283471bec2e94199867605620cbcc05096a301a0c4c3e90001) (q (ReplayFast.packedGroup 6 0x15c0089185028e03447a385191211004602b8043006a016c1d7800f047a03bc382819b0b4a17cc81b87c70852014402481650d5a36d411d8707112623ec890801102d2019c48482e880af003c02d8035075e1c1c6da912102120042021c03500b60ebc007823d01de1c140cd85a50be640dc3e3842900a201240b286ad0e0e36d4890823b00220c0c1288231021d00d638286550cba003c1d786b50086005400980170e0e17cc0248639093e08ac1d680ef09e21bc414b84a10a760a9423887f1033606c4458805c8067003c1d78db500a2012400b80910412397a00bc239001f005c0198315075a003c1f1807e80670eb401980a3006a1c1c13980570caa1c1c38281590066005c05c81b700c618e42798247112614ec19f91991371015e0198017166a02e4383854f0672023a019c0bb029e00d405281c0801f00cc00b8035014a059405a847f01b2003c5df4033802e00d4052807102c9005e1d78035002e0eb43838033048229240f481d900ad00ce1d68707006a029404880330dba02fc05b4017802e02ee383808f806a029415b4017806a052c42c8377066e169400e8021002e030c235407f8176015e01a80a500221c1c0e84035875e015c0528115037a01fc073819b0b4a018c02d81f1048208bc07787050e0e0eb408d808f01d60c8c356829d014e00d408880d30852142a01ac0a500c602440088d3d1a7e081c01a40d39a8a39fc74081871ca1023e052809100c6016c32e83170d5e0f7c08e82c301ea044c05385e700e613446a24057814a04540de807f01ce066c2d282411b4a02941178d970bfe018c69480570022365410381fb0122366463c87050e0e20ec1d681ef0692367419b8339002e1acc069808f1b46368434c83f31b2609343fd4115824201fc17a80e7014a004402d839510760eb40f88115025604cc055814702d2308c5e68c4102ba2fe20a3c05b13da2882099c011121205a40cf8719046904ae073819b0b4a01fc0f8824101de404c228870714920044052883b022a0eb409081bd05ea018c02d865b0cba0c5c357840d07be0b6c91482c3022603140b488f11205048603f80e70336169403182410e0e046e2b680ef11261bc481b844b0be2127a084c19f040602aa03fc091024206f403f80e703361694052801100b61c1c81b901304b220ec0f881150212029c08d81690a3204ac50d8a350e2e28c2095c0a5012200443838259030211d409583031db1046e0088121014a20ec07381f1022a066c0de80910b4a01fc81b90130212029c383825903021c1402d89030cba1e9c214890905c608dc26080aa822b046c4ae410980c6029404880110e0e09640c08d2d1b7e0454181810903ae04ac6c58497229d04860528091037a1ddc0f28190823b048472a40e9802203a408e890902d2067a090ce4704ee367a08ec01101d2242438c871302d22892073c1bd014a024400880e7075e1c1c0ad814b11120eb40ec40eb8be20ebc0d89037105e1f1a073c70700b607e40a2812f075a029400880e7023a090418a82df02661a2407584f281cf016c19081f8814b06ec0738121075a0f8438383ad014904e60c287a70d11029609080a50742082a052c12107420292073c0e7075d04861d6812081df15140774121824206ec0da81bf0b4a018c3838a7707be0a5c09c81470a8e154481b8310828f16941d780630122079c17082cf00fe083c1239037042d04e62a086ef03ce0b841678246824316940da869d0a8e40dc2a885410376426c1d683370351039e04881bf0db9018e0318091037606fc1d7823f0db9018e38383af075a0914031823f024200fc05bc091002202dc64380e70185048604886dd075d018e1d7823f00c503a6008805b028e05a412b8c2280c709140ff806d00220e54124813923a6048403180e9152a309c50f83ad17ba254c05b40e9a3a6018c05c81b70022016c07481d31522090c4e48a9902d209944eb8a8e83a7004404881d3144a05a43d48e3083a702e40db91d3075a074c132840f04aa097450d8a1909862b2212ed085080638ea0e9c71300220e54498819f17c20b142db40e98022016c0a38a97075a05a42ad915d0b762f7a031c0b9036e004402d806304ae074c074814715821c5405582650aca2a8a0e9c06300221c6438b81d315862754132816913ae2a9a12bc06300b6242c55c425580220d4c906424981221b74122c091002206f41228141075e056c1d681f1029607644444245837a024400883af047e056c12283ad066e13cc00e801711c507fe04881ff037a0ebc11f825883ff08fc04888b9075d07be1fa8e4a83af371c1a98dfe835b133426580aa82570244382807f00b619743d3847301e208da069c6af0852153a047c82f2031015601f808f00a9030e0db87050e9e030a048c3af06fe0eb438285050bc2034c0488809210d02461d685e101221c147ea87070a961e02069c3ad01220a3c38282930a0a095404c8c7706fe016c0e0831503f1029618a805b03f2104400840998b4a066c06940918e0e06b400885c10a0a0dfc2f08705002a480c04c80a50b22024409588c504fa31ec1a38c8a814b00440ac88c906e609f40954099835a1704282837f0bc2026400a9203014a00840eb40a58e0a1e0c2d78809037602920ebc1bb0082092402e41ad8e0e170463b40d381a607ba0d1c88f093e) (ReplayFast.packedGroup 6 0x7aa028cc150d7e1b54611859700e205cc1968a20805f01c42d1813b0da600bc36a8050805f00441cd802f015601345ef40518dca1b3409c841b0b460c6c2e78121009e0dd47fd813f017a02c42fa84af08960f840ec823b00be0142027c51506f605640278088827f106c09f80d30892016c2728fc90b1a209a09fc155009d0486366831b0b9e04e40d0812106ea3fec3bf80bb0a660a441f281df21c1048628a837b009e45dc0448291024100be09e85090f8e0dec0198649005d04f61cd82ab0c2104ee008800d0b8201fe03f8610827317ac375862b026f11ec0454133841a022a097c2c106a21dd203ac1a100b6010c2e0403580ea1a4401a412d9c561a44714400f801e07f2095c00f02ad04a600781c88243003c0cc411d801e04b208dc00f0311046600787a2822f003c3964089801e022208ac00f0675044e0078344801b003c0064111801e05fa087c00f06dd042e0079014808b003c02240d5801e035203ec00f00f9021600780848213003c10c4105801e0ca207bc00f05ed03d6007824e81e7003c30640ef801e0e42076c00f034903ae007841881d3003c1ee40e7801e427206ec00f06390366007883081a7003c22f40d1801e360a061c00f0e0502ee007905680df003c03740b9801e390a05bc00f0b1d02960078d06813f003c65b409d801e14b204ac00f1bb1024e00782108123003c837408f801e119a045c00f0e11020e0078f5a80eb003c7134067801e071202dc00f038d015e00781c2806b003c7124031801e0e4a000c00f006201d42918b1b01720004108839d0cba0c7401a844f00b604bc0a28dd900ae10542b6862b1f31015e22a91a4806b003c0a084851fe900c6291807500ce015c32e8035064600ec0078709000200c43084067801e00d429180570cba0c8c384807500d60004041803180ce0f6c01840578a4600ec00780570df601d4291800101070e7403fc39b05562f7a02bc0750a46003c37d865d007618440004035801e01d4291821100fe229423b865d006a1bec02b869f0076003c00084190c1d015e00787010422020c0dc8118806b003c1c88cb70b22003c108819b00ae00d2041c00f0872234c45a824a80ff003c23e8210805f003c01784a704f20d5a03cc421020901c6038802480eb0094035807180e21c6415e407182520092035c03b0a45019e00781a120ae1adc1b881f902ad018e007811880b7003c1c14051801e01441698e6c80ab042c4f4806a80a3014472383431dc501461a6908c808f0164091801900d2250c3be89a70cba26c480f804712ba080403d4047801e1abc32d88ad0efa19742b18fd116421a1c1f3809f0421010e0078517008602543808047190208442f481a1105e1e9c2148649071a19740168055203e003c000805101e20e7403283db03f101560078b1b000208341538051082a0e741374051801e081413d827f1b8d011e0078517008608446408095005a1c042f4825f0c9217bc3e38e37216a011c02884eb01a901460078211125207e41c64047801e0fb41ed80f30811010e2f78043008e00cc3e34047801e1c0428b8477037209c2021c0470a2e010a023c0470c920832023c00f0a2e011c028839101aa4072028c0470e02145c52b800f0cba173c33e867b203a32dc0d989b8808f197438080470a2e17bc35186ab00a2003c02a80931f75015600786ab0d4617442e7804715fe06cc27589b90a96152465b86170c0a407416a829a80a3003c2e785450a2a0e4408b8093044e4072025c00f03120db201fc00f01d900ce02d85890b0619142418657006645f4025803f00a2195401d80830c7a489a019c64909060154028813f009200ca02dc00f00a2120c32485c900b604fc03190370bb232da031c00f00a2016c09f84830c920caa02dc00f00aa070c02386450c8e1e0c02886570906190c32a8603058e255202ac0510cae191c24186430caa191409e81af02de435c3c190371012409402d80550076255202ac54300aa0df202dc13d0076142a028c6470c8a014402bc5b1035e07b2028c00f0cae191c24186430c9219542e48057161a176402d8051055d017600781d5165d014600786570c8e015c02e819d036601e405a8645015e014441d90190815017600786550906195c323864300ae2c342e485d900b617b405a8645015e01443248783038640dc65b8137088e0e1c384405b801e19240d7805b013a04ec1c8808a80b7003c32386490c8a03dc02d8cf5206d016e00791c080af012400786570002003c32286470b921954324848300ae002c321805d00b600bc141828680b7172432286550c86120c323864900ae002c02d805d8076017405a82a880bb00dc06e82a880b7003c13a80f7035e0a1a02bc00f0b42168c28080370bb2442a028c54900160d9a021c1b9006500d60fc8033801e228a00bc00f016a02bc59a847f03361294247897b01ca147c02488a480230004007c00f006a0ebc3838db5224208ec1d6804900a208f4115801103b203a41f08e7d1b3e39ec6a18e7700ea393a008c035075a0ebc00784f1052e08f4077822b0e0a17cc028823b002e1c1c2d2819b206e1f1c2218463054a04e414e8043002200cc7308d41030e3932008c043006a016c1d7800f047a03bc382819b0b4a17cc81b87c708521e9c028804902ca1ab46da823b002e1c1c44988fb2242))) (q (q (ReplayFast.packedGroup 6 0x197404b4029803a2dec0148bd70022000c1cd88ac8053035c00e801b0005005e068801d01ee005c602814d00ed00762b5801d0666263a00ecc0f00d63014014801d143221b45478175032e00bc5a9801b005201ac080856b12dd00be06688110ce24592014cc0f00521b7c5db402990da2a3c0148bd7032a01ac6028a19181e2c4c3b1859f0dea0f444948c0d04a6302489284510ab614348ab84e9131e036c38f88470eca05d438887f50cd219b434b841716a612ac0629169014e11944ee8232805300ec2e086bf00d6301450c886d151e05d44568253181200145bd40278016302a011c8ad00050076603801d187630fc03487151879007660385a70015006e00d86a3062e035200dc6390102006c376853d217a03d200dc3170c723c5437886b1003622b415980430cba1954366849b034601e421282230a92107478c850309160d8408e826c803718e4588400d807a132c114400b800600440a088ac8013007400840038006148c00680090ace15b429d853900e2000c008839d00fe1bec2e081a10f4e1d3c35f841500b6057c09340098022006c004813907321c6438b8c028013006c004800a80370044038839d00360134055401b80361c4c011801100e20e7401384cf06e224242c98135144a05448d7401b86e22424011801100e20e7406e8003089e195c2e086bf23da06840cf816920e2188c402802900661bac01790bd003500ce2108415207d00a606e86fb0cae170435f81a106e200bc8d3801b0a422a6416e8977022d008e008800d00460e7438c80248047003400191f301ba0044038813b027a06848f6844f0cae18ac20e802f003642f43408023059200a402180f11f2e016a00dc267203a006a017c00109ee02ea014c1a10df60b2416e80430216046402d828d0d6a11f40524023834215fc2c2837b00020b7403e400d81560024026800b80fe2e0a004c1410021000e008800b001a02ac38a8003073200cc60040038016003405587150006004400e8c0080070034005811b000617041b886bf0d9a0c6c20e807100121694090400d8046003400587170e32004462c819f01161afc36a890900e20e748f08313035a1ab2011c00b0e2e1c6400886fb180600761cb8070801b002c38b871902362b0c0cf808b0d7e1b5448482cd00e1002e09f800b000615b400686d51212000c2b6800b055a003435f86cd063618ac20e802f228240fc41e880502be188c28d83fb088a141c0be80228017000c60a856d003a1694510813f001a002c36a86cd02e601c418d82b10c561074090804e803b2a5c51081750006305409f800b8ada003435f86d5184601c4002c5970659000e0a280050df6170400184df02160a441b49176801302ac38a8ac114860b3463340078e321c5c6244003828a00142e081a100062774142808906a9000e0a280050b821b3418d8371000604ac1c080070b7e477407940078d9a1cc41c084830da6127c37d81f90b4a069c08a8f1908422ce2001c145000a1704366831b090612040d083710df602ec2998291007243848bb810f013a0c4c0ef81e10d5a0aa428591870006091c63986ed000d00160a280710016022c24184230dee11ec24f848114be224c19c804b000a0f841ef8313044642f4356850b05ce002411d9187017100261238049005100160a280710016022c37b848309020ce40258423093e297c8ab847b0022001418f8213045608ec76780490252002403c8c33003a03ac01382d705fa142c09882a3053e384a00ec1131e89002601b850100110016005808b0dee051424184811492030c08d81d9004e007418992290d5a0aa42858085000a01cc0508a248097004411c89dd07be0c7c08d801d98660b0c08691ae80170074005850b05520514366807100220ce4025829900ba05e40a3404b8d9a0ce4376801d0016142c15481450636173c36a80710022006c0698527009608e44ee8701028e046c0ec805f08c203e404c404b8daa002c0a286cd0636006c376801d0a160aa431685cf0012046c0ec90f700be01440cd84610a86087200ec00b0a160aa435681450d9a0c6c31686e30b9e1b5403883e103360ce41ef89dd044601e400e80d300ce461c4b08028803b169436a80bd003a05c43808f18803b02c405e848f13ba066c2d2805d00ae0e3c11d828900a60154176400b828a0c4c1f081450d9a0c6c371862d0daa002c00e8079006e2b5c18981d90013455c7bc8f411ee61a6c0758008803b1b54366831b166a006c56b83130c5a1b8c2e7826b01e6084c380804b003a1094112828b0c2e038c344404b8036023c22b835b02c21bb411d80ff0291009e6068c0f0e26302a005c6d5028a1b3418d8b3500362b5c189862d0dc6173c35f80710a02168c03c8c3307c6012c13580f304261c0409481430262053c013800b092a0aec07582a10d3602ac0a5819e829f089415a826301d6017a00dc01b002a421c047414b984a469c54c41479eae0d0477b4145802204fc0a0c39d00e104fe019813980e201fe03f8010806717040d086d30f8e00cc324917701130da405d405f8b4600bc366831b0842014636a86bf00e200440288909055a017c28d8623100a02240978c0c811305ac81f405f92120ff40048713181d014636a91570dd61b940558c15160205ac02885810aa616142c48d211a4a142c34d852f028a) (ReplayFast.packedGroup 6 0xdc03040758e2a0092038c027141e1c5450b406b80b23f1a033c1630f61018e2c4805a804f009c0124061807616ca012c02500bf21b4000405d820203ea002cb35000901660fb800480af11741294055801a14ca029c00d035501460068482809f0034211404d884e1032003c43f000d01262208006808b18ac00340438c62001a01fc43d000d00be20e80068057003418d4025804a00240c740258086067c0ba802f0056000401286f30df62f84498819522061d8c1298c25003e305c4428c1f1f621dac0034025808600ac0cf803f00021f9c00682530786148c61286bf182e2bd4012403f985a067c0ba800d1fc61e2c589881117c22d6c37d8533061e14ac19283b1213d00be02187551fc614ac0bd878b005600341bc85b916b62f8461685330dbe0f5c3c2402b808600ac498852b07c200bc000819f001a15ac1298bfb004a039c16682970d7e120c3098310805f00fc012402b808600040cf800d0df60f0c35f852b005614cc017800d0a460dc4012804518d100be00680010df60f0c1b4917701620c940ba8573000a120c29185a109ea1e9410f88ed000e3ec48ed802e80571bec006810f07ca00ac8bb404582ea0b3419683c50b2e3162021c00d033e00041298abb0086148c2e08025155a1afc2cb80df0a55010e0128a8b153214ac1f0803f81ce01ba018c73d006100ee00384fb000900b627c8006804f0034456401f801a148a00dc4ed000d005e2fc801188ba094c000400f8b420002006c03b0001002e27080068013169c00040038ac20bcc28e40018012170400188ad0012002c00083210086006c024901d01de027c76e83e50b950026005800300020c8400888ad18ee0024021801b009203a4006400980060024007400b8012000c005800f8fd203d2005c00300020c8400788ad0086006c07485550015003e0018001064201d445640098006000419080110a7214ec456800900ea0c8408288ad003600b4005c3cd07c603b2004c65d0caa0c84004800b18ee0124456801b001b0f341f1803e801714ec29c83210df617040d0813313721ba401384eb020d000600188ad0006000432e845d0016006c002808b0d9a126c00781a1032600346138c2312062d5c17780a709960be400f8135008a168c1af8421009a005c86d859109561abc13480ee809b1cdc6114045800e0b4460d83350fa5007e00d845d16ae240c0228c1b143e033c2af804c801b000404580030d7e1974005807b000a007c60a80a72232001c022800d183a288422981690ab63faa00fc0010116000c32e800b00f6001400f804f012e0114006404f8d7e478450d401f8d7e01ec05384cb2232001c02290c323c22872007c00101161afc001865d00f600441cd845d0016006c0028bdf17ba2d345f18bd90b26029c2659119000e01145ed8453103a05b2000c00300f600441cd845d0016006c002858b0df6007c5ef8bdd009e000432e8bd9099608e4007404f800601ec008839b08ba002c37d8bdd17be006c00f858b000a000408480b6800301ec1cd8b4d05f2155c051800117b2013409780c504421d640034001800202fc35a404d899616544a3400983e20022025c1a10061004e009848c808f112c003403d9f62001a011caf5043610ea004c0af016a2cd42d284a507f212ec07281250a2a073403140058012170400280230c1200240d090e1007a14cc048403d80120684002836900ad00ae14880fc804700240d0800500ae008c015803d06460da4088403d8012068401180050086015a015c123008e002a011c5c10011001609180050076002a002c523001222b401181f3007a094c2e0895d0d7e00ac4a189b112ea05d400240098056012c4c680090245012e025802b131a0164023812304a60182025c02b10da250a01bc569000d00ce4218006805f118471b40298efa001a013c67b0a7d003e0078094803b1b540454017842a029c4564007802e002c0138007003a3122013c2b3004d00660fa8018804f001c00e88ad1891001e00e8033000e009c515802f02be00a406085b50bae14946228169172100a600e8037134e005c1848a2b0052072c5f583e100730b640324037800e3ef4013402f802e00740038027145600a45e283bd00661a3c1298c450ab616ec5f58523005e1702014c01d000e00a40134033802e002c00b801d0aea00747de89a7002e00cc5538a2b178a0ef418281dd07de2fac3da87b703421bec7f187d523423e2406285710af218748b58c371f8a150c3d34033800e21b401340078d1e001c00b401d803a005c7e3800a803b007401c8017006e07dc012830912d1007600b801d0066002a00ec04d003a012c00b803700d2094c0f1404d802e002c00e804b002e0f1403486fb04a60f0c4d08c428097005c0268039002e0c24025803d83ee016201cc0170e2a00e400b803700d207cc01e8aa50a56094c2e0802518861afc31a4039802e00e400b804f003a0144552404f802e014c027801700061c5401e82d90049014e00b805180d2002a027c71517d1013601e804b8e2e009a01ec069033d00e60f9800a806f002c00b4033802e01a40f98715154900be35f801d188a30dc2cb8b91065e28aa014c86d154d007638a8017803a000c00b845d1811005e5bd801d004e000c00b898f005e155c2c98a1902a22eda00bc01d000600a40f88016805f)) (q (ReplayFast.packedGroup 6 0x16480f856b00ae001c55e803f0016008453a80110d7e1bc4027802c801700140008003001200bc02c8057157a011453a40038006002c000800d001e00f40128051012e00dc2d68007058e1164015804100260a4404f91db0095002e000800d000a000c01b85ad000e018401980470ece1d1c00d8001000a000c030803300aa00f40048ba0800700140008175005e016400580350072000c0af8015008e1d9432688ec802b01a400986bf0146016a005c001000a003480f800708b200c4017805900e6002c019800916c62e9c02a8018800b017c002800913a9001600081cb000a010c00a8061007a017401489f50042009a00ac00d000a407c00380150012072c00b8459008628fc01c8083003e281200ac00d203e001c22c8031000a072c01280690d7e002451f803b014601340094005803200740e580150092014c002401d80122832005c00b019600741ae401180460042002c0650009016e88c801080ab0b64002405380de0012023c3650009010e8ce8004807734cc008403987fa004201ac597002100ce04a8004806301e4008401f872e001200ec3c10009002e033800480130154002c01100023f1c02c8005144a407c0048c21001621b454d817500ae309c2cb83fd000605a45c34009802200040028a2510da2a6c0ba8009032a3f1c02c901f095a15ac229808d039e481c00380930e86006e01f80a080130024002800d00363f1c615401b80120094008800518562e1c2b5886d00ae407c02c83c3144a2a6c61380070d7e05d42cb8169007e16aa002c011005e001437a801f000207cc02c80871392065480f8057143e14342cb818b143a002c50386df02f63ffc3b187650c461ae4822879115da27ea002c005003300ec012801b000201a480f85a10ad6013c02886cd0032476c24f873100e100160008011003e27c40068005004a01a400e886d203e1afc50f89c90132032c1ec86230f22002c010802900ba009e1f28026803f0004006802f00b207cc2d0856b203e001c22c803500360094034804f00a21b3424f803f00722a540198b570062014c00c91db0e62016c00f82828073004401780590ad6003480f8007007e00d403486bf004a006c03b81f30b42165c01c8175006616ac0af816900b60bc405180311a66476c005809a807f01b4039802a80730044006901f000e15ac5348169008a2bd401587ef00da1cbc0c14035801a407c0038459005e01640f98035007229a4022800b007e010a022c5c30021010e008802f03e600e4534901f001a001c22c80350dea016403b8a930122010c3aa818d059647a4244404384c229e201cd01f001a001c22c80350ad600bc02c817516261d9404e864d11da002c0158b7f00da054a01ac02f00b207cc54a817516261d9404e864d18361dac005402f9f8e0002008c05f005e01d4008807f00fa02242ad802f010201ec1cf86350d7e01a2019c03300c6032c1ec835c805f000401c806a800b001402c8034805700ac010c0210086011409b402b808e224c01786cd005501c62c8801f8b0a124c00f4039800200e402a856b10d6022a01cc08f077a0154038805700fe00e403486bf059a021201cc1cb012a005401c408f80aa023a013c12d004d007e00f90b4811b023401340a181c2009a04fc01f164d02761868026813314d40134097803e3c62014c029004d0256184802681271a5c01340918cd6009a047c01f1791022e00f8aae8113007c60c4085803e2e62040c01f16f901fe00f890280fb007c548407b803e2ee203cc4c5004d01de266802680eb007c50d4071803e28d2033c2ff004d018e180802680ab1c5401340338002009c26984ad00650086366804500550066010801880a7014c00c403180620062025c04b00310136087801880930d8c073403f86c6076201dc055003100d6870801880531a3c34440258df6006200dc1a10031005e1b183e2802b0d8c1f04013a2ee0062003c01100020094009801b227a00540038049002e00a44ee8092805b014424f402984b60a1406c80a90419009600980010036009400585a1007e40940318fd0804b17c42879025009900560098001002a00b40058688802b004c000800b007600fc435805d005a00940038015016600a4116803507d20f9409640158002004c01f886b001600ec02e802d004a001c00a869b06020c240338e2f019a298a00ac0130002002c01d803f10d6017400d804900e200541b8902480e30f341f18f43052a01c2031d0250372026c38085ae809b143c8408062802b45ec2da40138be211e4026873b002a004a038cd7b1bf6040c7154017803e005a034c5c10031014e1b4803080430084056805280cf0c241808b5480c30164030402980d201d200cc06700521c5400c8bb480cf00a400c8025000201a45da4029975e0066033802900320002014c07715060764000807700ce01c432e892900d600a45ec8bdb019a047a03bc06700e200040348019125201ac0148a8d0f1e2fda033c07700ce009402f8715151901de033805f1505019e000806b03960f840ec802500e2407c256807706121c5446d88d9001a007c02b8bf117fa019c0058bf71f3a1d54582806480cf05dc03982010616076c41c80c70192019c1d24077a03e01c40e581d917c6007c02b8bd917ba01dc5ed800b00e615945b94077819a059c82d922e80c3) (ReplayFast.packedGroup 0 0x2f8005001a00040048003005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27363 : (runProg 6 (evenMask 217) (s27363,get4 s27363 0) p27363).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4986 u76 76) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R Z5746 u127 127),Z1754,Z1754⟩,⟨(R u49 Z2587 49),(R Z7053 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4092 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1112,(R (R Z5257 u91 91) u127 127),Z1112,Z1112⟩,⟨(R Z1991 u110 110),Z6044,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2832,Z7278,Z2832,Z2832⟩⟩,⟨⟨Z353,(R Z4648 u127 127),Z353,Z353⟩,⟨Z1211,Z5458,Z1211,Z1211⟩,⟨Z2096,Z6464,Z2096,Z2096⟩,⟨(R u126 (R u118 Z3189 118) 126),Z7504,(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4849 u96 96),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1503,(R (R Z5611 u90 90) u96 96),Z1503,Z1503⟩,⟨(R u109 Z2320 109),Z6866,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z968 84),(R (R Z5016 u76 76) u96 96),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u107 Z1827 107),(R (R Z5773 u96 96) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7137,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z244,(R Z4329 u96 96),Z244,Z244⟩,⟨Z1150,Z5279,Z1150,Z1150⟩,⟨Z2041,Z6160,Z2041,Z2041⟩,⟨(R u118 Z2867 118),(R Z7326 u16 16),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z380,(R (R Z4741 u76 76) u96 96),Z380,Z380⟩,⟨(R u84 Z1246 84),Z5481,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2201,Z6630,Z2201,Z2201⟩,⟨Z3319,Z7600,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4870,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1541 u62 62),(R (R Z5637 u90 90) u127 127),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6910,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z5047 u76 76),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1876,Z5802,Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7190,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4480 u91 91),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1168,(R Z5306 u127 127),Z1168,Z1168⟩,⟨Z2059,(R Z6260 u16 16),Z2059,Z2059⟩,⟨Z2956,(R Z7375 u16 16),Z2956,Z2956⟩⟩,⟨⟨Z396,Z4780,Z396,Z396⟩,⟨Z1312,(R Z5516 u90 90),Z1312,Z1312⟩,⟨(R u107 Z2230 107),Z6752,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3388,Z7661,Z3388,Z3388⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4897 u127 127),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1580,(R (R (R Z5671 u91 91) u96 96) u127 127),Z1580,Z1580⟩,⟨(R u49 Z2499 49),Z6935,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4011 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1083,Z5224,Z1083,Z1083⟩,⟨Z1939,Z5843,Z1939,Z1939⟩,⟨(R u126 (R u118 Z2777 118) 126),Z7233,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z332,(R Z4560 u96 96),Z332,Z332⟩,⟨Z1191,(R Z5437 u90 90),Z1191,Z1191⟩,⟨Z2080,Z6366,Z2080,Z2080⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7435,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z462,Z4822,Z462,Z462⟩,⟨(R Z1385 u28 28),(R Z5571 u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2251 43),Z6812,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3460,Z7773,Z3460,Z3460⟩⟩,⟨⟨Z758,(R Z4957 u76 76),Z758,Z758⟩,⟨(R (R (R Z1621 u91 91) u96 96) u127 127),(R Z5713 u96 96),(R (R (R Z1621 u91 91) u96 96) u127 127),(R (R (R Z1621 u91 91) u96 96) u127 127)⟩,⟨(R u49 Z2525 49),Z6974,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z904 u20 20),(R (R Z4997 u76 76) u91 91),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1771,(R Z5755 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R Z7062 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4108 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,Z5263,Z1127,Z1127⟩,⟨Z2017,Z6058,Z2017,Z2017⟩,⟨(R Z2837 u127 127),(R Z7298 u16 16),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z359,(R Z4672 u127 127),Z359,Z359⟩,⟨Z1221,(R Z5464 u96 96),Z1221,Z1221⟩,⟨Z2100,Z6482,Z2100,Z2100⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),Z7534,(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z589 u28 28),Z4854,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1510,(R Z5617 u90 90),Z1510,Z1510⟩,⟨(R u109 Z2324 109),(R Z6885 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3521⟩⟩,⟨⟨⟨Z35,Z3842,Z35,Z35⟩,⟨(R (R Z988 u81 81) u91 91),(R Z5025 u76 76),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z1841,(R Z5779 u96 96),Z1841,Z1841⟩,⟨(R u84 Z2661 84),Z7147,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z269 u14 14),Z4351,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1154,Z5286,Z1154,Z1154⟩,⟨Z2047,Z6182,Z2047,Z2047⟩,⟨Z2876,(R Z7334 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z384,(R Z4745 u76 76),Z384,Z384⟩,⟨Z1257,Z5488,Z1257,Z1257⟩,⟨(R Z2206 u110 110),Z6714,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3323,Z7607,Z3323,Z3323⟩⟩,⟨⟨(R u109 Z663 109),Z4876,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u78 Z1553 78),(R Z5643 u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R Z2457 u16 16),(R Z6917 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3887,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R Z5209 u90 90),Z1042,Z1042⟩,⟨Z1886,(R Z5813 u127 127),Z1886,Z1886⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7196,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z305,(R (R Z4512 u91 91) u127 127),Z305,Z305⟩,⟨Z1178,(R Z5421 u96 96),Z1178,Z1178⟩,⟨Z2063,Z6304,Z2063,Z2063⟩,⟨(R Z2971 u62 62),Z7414,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z402,(R Z4801 u91 91),Z402,Z402⟩,⟨Z1316,(R (R Z5522 u91 91) u96 96),Z1316,Z1316⟩,⟨(R u107 Z2235 107),(R Z6766 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3399,Z7675,Z3399,Z3399⟩⟩,⟨⟨(R (R u78 Z723 78) u110 110),(R (R Z4927 u76 76) u96 96),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨Z1584,(R (R Z5686 u91 91) u127 127),Z1584,Z1584⟩,⟨(R u113 Z2507 113),Z6941,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4025,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1093 u81 81),(R (R Z5237 u90 90) u96 96),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1964 u54 54),(R Z5859 u127 127),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2787,Z7242,Z2787,Z2787⟩⟩,⟨⟨Z336,(R Z4576 u96 96),Z336,Z336⟩,⟨Z1195,(R Z5443 u91 91),Z1195,Z1195⟩,⟨Z2084,Z6404,Z2084,Z2084⟩,⟨(R u124 Z3092 124),Z7453,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z475,(R Z4829 u90 90),Z475,Z475⟩,⟨Z1471,(R Z5583 u127 127),Z1471,Z1471⟩,⟨(R u107 Z2273 107),Z6823,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3465,Z7779,Z3465,Z3465⟩⟩,⟨⟨Z773,(R Z4961 u76 76),Z773,Z773⟩,⟨(R u64 Z1629 64),Z5721,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2532 49),Z6984,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R Z5004 u76 76),Z908,Z908⟩,⟨Z1780,(R Z5761 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2614 113),Z7086,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4216 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1131 118),(R Z5269 u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2022,Z6070,Z2022,Z2022⟩,⟨(R u64 Z2845 64),(R Z7305 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z366,Z4696,Z366,Z366⟩,⟨Z1225,(R Z5468 u96 96),Z1225,Z1225⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6570,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3237,Z7570,Z3237,Z3237⟩⟩,⟨⟨(R u45 Z631 45),(R Z4860 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1516,(R (R Z5624 u90 90) u127 127),Z1516,Z1516⟩,⟨(R (R u109 Z2328 109) u110 110),Z6895,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1022 84),(R Z5031 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1856,Z5790,Z1856,Z1856⟩,⟨(R u124 Z2668 124),(R Z7173 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4384 u96 96),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1158,Z5292,Z1158,Z1158⟩,⟨Z2051,(R Z6234 u16 16),Z2051,Z2051⟩,⟨(R Z2891 u128 128),(R Z7345 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z388,Z4769,Z388,Z388⟩,⟨Z1278,(R Z5498 u127 127),Z1278,Z1278⟩,⟨(R u43 Z2222 43),Z6722,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3333,Z7641,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z700 78),(R Z4882 u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1572,(R Z5658 u91 91),Z1572,Z1572⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z6923 u16 16),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1064,Z5213,Z1064,Z1064⟩,⟨Z1890,Z5823,Z1890,Z1890⟩,⟨(R u113 Z2725 113),Z7209,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z315,Z4528,Z315,Z315⟩,⟨Z1183,Z5427,Z1183,Z1183⟩,⟨Z2067,Z6316,Z2067,Z2067⟩,⟨(R u126 Z2978 126),Z7421,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z406,Z4806,Z406,Z406⟩,⟨Z1326,(R Z5541 u127 127),Z1326,Z1326⟩,⟨(R u107 Z2240 107),Z6784,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3417,Z7699,Z3417,Z3417⟩⟩,⟨⟨(R Z747 u16 16),(R Z4932 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1588,(R (R Z5697 u91 91) u127 127),Z1588,Z1588⟩,⟨(R u113 Z2512 113),Z6959,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3660⟩⟩,⟨⟨⟨Z152,Z4031,Z152,Z152⟩,⟨Z1097,(R Z5242 u90 90),Z1097,Z1097⟩,⟨(R Z1969 u54 54),Z6002,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2807,Z7259,Z2807,Z2807⟩⟩,⟨⟨Z344,Z4600,Z344,Z344⟩,⟨Z1199,(R Z5447 u91 91),Z1199,Z1199⟩,⟨Z2088,Z6422,Z2088,Z2088⟩,⟨(R (R u124 Z3099 124) u128 128),Z7458,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4833 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1488,(R (R (R Z5597 u90 90) u91 91) u127 127),Z1488,Z1488⟩,⟨(R u45 Z2301 45),Z6849,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3491,Z7788,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z4969 u76 76) u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1678,(R Z5731 u127 127),Z1678,Z1678⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7004,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),(R (R Z5012 u76 76) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u43 Z1789 43),(R (R Z5767 u96 96) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,Z7109,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z4236,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1140 118),(R Z5273 u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2029,Z6134,Z2029,Z2029⟩,⟨(R u64 Z2857 64),(R Z7317 u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4736 u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1237,Z5474,Z1237,Z1237⟩,⟨Z2175,Z6584,Z2175,Z2175⟩,⟨(R u64 Z3284 64),Z7580,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4864 u96 96),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1521,(R (R Z5631 u90 90) u127 127),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6904,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R Z5038 u76 76),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1867,Z5796,Z1867,Z1867⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z7180 u16 16),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4432 u90 90) u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1163,Z5298,Z1163,Z1163⟩,⟨Z2055,(R Z6246 u16 16),Z2055,Z2055⟩,⟨(R u113 Z2934 113),(R Z7363 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z392,(R Z4774 u96 96),Z392,Z392⟩,⟨(R (R (R Z1302 u81 81) u90 90) u91 91),(R Z5510 u90 90),(R (R (R Z1302 u81 81) u90 90) u91 91),(R (R (R Z1302 u81 81) u90 90) u91 91)⟩,⟨(R u107 Z2226 107),Z6739,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3357,Z7655,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z708 78),Z4889,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1576,(R (R Z5664 u91 91) u96 96),Z1576,Z1576⟩,⟨(R u49 Z2492 49),(R Z6929 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4004 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1070,Z5218,Z1070,Z1070⟩,⟨(R u109 Z1925 109),(R Z5834 u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u126 (R u118 Z2769 118) 126),Z7225,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z328,(R Z4549 u127 127),Z328,Z328⟩,⟨Z1187,(R (R Z5433 u90 90) u96 96),Z1187,Z1187⟩,⟨Z2076,Z6342,Z2076,Z2076⟩,⟨(R u126 Z2989 126),Z7427,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4814 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R Z5546 u96 96),Z1371,Z1371⟩,⟨(R u43 Z2244 43),Z6800,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3434,Z7710,Z3434,Z3434⟩⟩,⟨⟨Z752,(R (R Z4953 u76 76) u90 90),Z752,Z752⟩,⟨Z1592,(R Z5709 u96 96),Z1592,Z1592⟩,⟨(R u113 Z2518 113),Z6965,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3679⟩⟩,⟨⟨⟨Z174,(R Z4048 u127 127),Z174,Z174⟩,⟨Z1103,(R (R Z5248 u91 91) u96 96),Z1103,Z1103⟩,⟨(R u118 Z1981 118),Z6034,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2817,Z7266,Z2817,Z2817⟩⟩,⟨⟨Z349,Z4624,Z349,Z349⟩,⟨Z1204,(R (R Z5453 u91 91) u127 127),Z1204,Z1204⟩,⟨Z2092,Z6438,Z2092,Z2092⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7463,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4839 u91 91) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1494,(R (R Z5607 u90 90) u127 127),Z1494,Z1494⟩,⟨(R u45 Z2310 45),Z6858,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3498,Z7803,Z3498,Z3498⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (R Z4978 u76 76) u127 127),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5738,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),Z7011,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,(R (R Z4987 u76 76) u90 90),Z883,Z883⟩,⟨Z1755,(R Z5749 u127 127),Z1755,Z1755⟩,⟨(R u49 Z2588 49),(R Z7054 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4096 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1124,(R Z5258 u96 96),Z1124,Z1124⟩,⟨Z1996,Z6050,Z1996,Z1996⟩,⟨(R Z2834 u127 127),(R Z7294 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z354,Z4652,Z354,Z354⟩,⟨Z1215,Z5459,Z1215,Z1215⟩,⟨Z2097,Z6466,Z2097,Z2097⟩,⟨(R u126 Z3191 126),Z7531,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4850,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1506,(R (R Z5612 u90 90) u96 96),Z1506,Z1506⟩,⟨(R u109 Z2321 109),Z6869,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z969 84),(R (R Z5017 u76 76) u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u107 Z1828 107),(R Z5774 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7139,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z247,(R Z4331 u96 96),Z247,Z247⟩,⟨Z1151,Z5280,Z1151,Z1151⟩,⟨Z2043,(R Z6170 u16 16),Z2043,Z2043⟩,⟨(R u118 Z2869 118),(R Z7329 u16 16),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z381,(R Z4742 u76 76),Z381,Z381⟩,⟨(R Z1251 u96 96),Z5483,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R Z2202 u110 110),Z6632,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3320,Z7602,Z3320,Z3320⟩⟩,⟨⟨(R u109 Z657 109),Z4871,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5638 u90 90),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6911,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1034 84),(R (R Z5050 u76 76) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1882,Z5803,Z1882,Z1882⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7191,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z296,(R Z4484 u91 91),Z296,Z296⟩,⟨Z1175,(R Z5309 u127 127),Z1175,Z1175⟩,⟨Z2060,Z6298,Z2060,Z2060⟩,⟨Z2966,Z7402,Z2966,Z2966⟩⟩,⟨⟨Z397,(R Z4783 u127 127),Z397,Z397⟩,⟨Z1313,(R Z5517 u90 90),Z1313,Z1313⟩,⟨(R u107 Z2232 107),Z6756,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3392,Z7664,Z3392,Z3392⟩⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R Z4900 u127 127),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1581,(R Z5676 u91 91),Z1581,Z1581⟩,⟨(R u49 Z2500 49),Z6937,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4012 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1089 u81 81),(R Z5225 u96 96),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1943,(R Z5849 u127 127),Z1943,Z1943⟩,⟨(R u126 (R u118 Z2778 118) 126),Z7236,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z333,(R Z4564 u96 96),Z333,Z333⟩,⟨Z1192,(R Z5438 u90 90),Z1192,Z1192⟩,⟨Z2081,Z6368,Z2081,Z2081⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7436,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z463,(R (R Z4826 u90 90) u91 91),Z463,Z463⟩,⟨Z1466,(R Z5576 u127 127),Z1466,Z1466⟩,⟨(R u107 Z2269 107),Z6820,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3462,Z7774,Z3462,Z3462⟩⟩,⟨⟨Z764,(R Z4958 u76 76),Z764,Z764⟩,⟨(R (R Z1622 u96 96) u127 127),(R (R Z5716 u96 96) u127 127),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u49 Z2526 49),Z6976,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z905 u20 20),(R (R Z4998 u76 76) u91 91),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1774,(R Z5756 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2605 113),(R Z7065 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4120 u76 76) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u118 Z1128 118),Z5264,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2018,Z6060,Z2018,Z2018⟩,⟨(R Z2838 u127 127),(R Z7299 u16 16),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z360,Z4676,Z360,Z360⟩,⟨(R Z1222 u20 20),(R Z5465 u96 96),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2101,Z6484,Z2101,Z2101⟩,⟨(R u64 Z3213 64),Z7536,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4855,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1513,(R Z5618 u90 90),Z1513,Z1513⟩,⟨(R u109 Z2325 109),Z6886,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R Z5028 u76 76) u127 127),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1849,(R (R Z5782 u96 96) u127 127),Z1849,Z1849⟩,⟨(R u124 Z2662 124),Z7149,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z270,Z4352,Z270,Z270⟩,⟨Z1155,Z5287,Z1155,Z1155⟩,⟨Z2048,Z6190,Z2048,Z2048⟩,⟨(R u118 Z2878 118),(R Z7336 u16 16),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z385,(R Z4746 u76 76),Z385,Z385⟩,⟨Z1260,(R Z5493 u127 127),Z1260,Z1260⟩,⟨(R u43 Z2212 43),(R Z6715 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3324,Z7610,Z3324,Z3324⟩⟩,⟨⟨(R u109 Z664 109),Z4877,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u126 Z1554 126),(R (R Z5646 u90 90) u127 127),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨Z2479,(R Z6919 u16 16),Z2479,Z2479⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3888,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5210 u91 91),Z1044,Z1044⟩,⟨Z1887,Z5817,Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z7200,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z308,(R Z4516 u96 96),Z308,Z308⟩,⟨Z1179,Z5422,Z1179,Z1179⟩,⟨Z2064,Z6306,Z2064,Z2064⟩,⟨(R (R Z2972 u60 60) u62 62),Z7415,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z403,Z4802,Z403,Z403⟩,⟨Z1317,(R (R Z5531 u91 91) u127 127),Z1317,Z1317⟩,⟨(R u107 Z2236 107),(R Z6767 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3412,Z7676,Z3412,Z3412⟩⟩,⟨⟨Z724,(R Z4928 u76 76),Z724,Z724⟩,⟨Z1585,(R Z5689 u91 91),Z1585,Z1585⟩,⟨(R u113 Z2508 113),Z6944,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3652⟩⟩,⟨⟨⟨Z139,Z4027,Z139,Z139⟩,⟨(R Z1094 u81 81),(R Z5238 u90 90),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1965,(R Z5865 u127 127),Z1965,Z1965⟩,⟨Z2795,Z7246,Z2795,Z2795⟩⟩,⟨⟨Z340,(R (R Z4588 u96 96) u127 127),Z340,Z340⟩,⟨Z1196,(R (R Z5444 u91 91) u96 96),Z1196,Z1196⟩,⟨Z2085,Z6406,Z2085,Z2085⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7454,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4830 u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1473,(R (R (R Z5588 u90 90) u91 91) u96 96),Z1473,Z1473⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6830,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3467,Z7782,Z3467,Z3467⟩⟩,⟨⟨Z774,(R Z4962 u76 76),Z774,Z774⟩,⟨(R u64 Z1634 64),(R Z5724 u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7001,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z921 84),(R Z5007 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1781,(R Z5762 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z7087,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4220,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u118 Z1136 118),(R Z5270 u96 96),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z2023,Z6094,Z2023,Z2023⟩,⟨Z2847,(R Z7307 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z369,(R Z4708 u127 127),Z369,Z369⟩,⟨(R u84 Z1228 84),(R Z5469 u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6573,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3272 64),Z7572,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4861 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1517,(R Z5625 u90 90),Z1517,Z1517⟩,⟨(R u45 Z2330 45),(R Z6901 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z5032 u76 76),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1859,Z5791,Z1859,Z1859⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7175 u16 16),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u78 Z282 78),Z4404,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1159,Z5293,Z1159,Z1159⟩,⟨Z2052,(R Z6236 u16 16),Z2052,Z2052⟩,⟨Z2893,(R Z7347 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z389,(R Z4771 u90 90),Z389,Z389⟩,⟨Z1279,Z5499,Z1279,Z1279⟩,⟨(R u43 Z2223 43),Z6725,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3339,Z7652,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z702 78),Z4883,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1573,(R Z5659 u91 91),Z1573,Z1573⟩,⟨(R Z2486 u128 128),(R Z6925 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,⟨Z1065,Z5214,Z1065,Z1065⟩,⟨(R u45 Z1892 45),Z5824,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z7215,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z318,Z4532,Z318,Z318⟩,⟨Z1184,(R Z5430 u127 127),Z1184,Z1184⟩,⟨Z2068,Z6318,Z2068,Z2068⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7423,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4807,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,(R Z5542 u96 96),Z1327,Z1327⟩,⟨(R u107 Z2241 107),Z6785,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3418,Z7700,Z3418,Z3418⟩⟩,⟨⟨(R Z748 u16 16),(R Z4933 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1589,(R Z5698 u91 91),Z1589,Z1589⟩,⟨(R u113 Z2513 113),Z6960,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3671⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,⟨Z1098,(R Z5243 u90 90),Z1098,Z1098⟩,⟨(R u118 Z1972 118),Z6006,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2809,Z7260,Z2809,Z2809⟩⟩,⟨⟨Z346,Z4604,Z346,Z346⟩,⟨Z1200,(R Z5448 u91 91),Z1200,Z1200⟩,⟨Z2089,Z6426,Z2089,Z2089⟩,⟨Z3105,Z7459,Z3105,Z3105⟩⟩,⟨⟨Z512,(R Z4834 u90 90),Z512,Z512⟩,⟨Z1489,(R (R Z5598 u90 90) u96 96),Z1489,Z1489⟩,⟨(R u45 Z2306 45),Z6850,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3493,Z7797,Z3493,Z3493⟩⟩,⟨⟨(R u78 Z807 78),(R Z4970 u76 76),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5733,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7006,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z958 u20 20),(R (R Z5013 u76 76) u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u107 Z1815 107),(R Z5768 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7110,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4240,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R (R Z5276 u96 96) u127 127),Z1142,Z1142⟩,⟨Z2032,Z6136,Z2032,Z2032⟩,⟨(R u64 Z2858 64),(R Z7320 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4738 u76 76) u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1239 84),Z5475,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2176,Z6590,Z2176,Z2176⟩,⟨(R u64 (R (R Z3290 u60 60) u62 62) 64),Z7597,(R u64 (R (R Z3290 u60 60) u62 62) 64),(R u64 (R (R Z3290 u60 60) u62 62) 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4867 u96 96) u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1524,(R Z5632 u90 90),Z1524,Z1524⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6905,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R Z5041 u76 76) u127 127),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1870,Z5797,Z1870,Z1870⟩,⟨(R u84 Z2673 84),(R Z7181 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z289,(R Z4452 u90 90),Z289,Z289⟩,⟨Z1164,Z5299,Z1164,Z1164⟩,⟨Z2056,(R Z6248 u16 16),Z2056,Z2056⟩,⟨(R u113 Z2937 113),(R Z7364 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z393,Z4775,Z393,Z393⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R Z5511 u90 90) u96 96),(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R (R Z1304 u81 81) u90 90) u91 91)⟩,⟨(R u107 Z2227 107),Z6742,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3375,Z7657,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z709 78),Z4890,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1577,(R (R Z5666 u91 91) u96 96),Z1577,Z1577⟩,⟨(R u49 Z2493 49),(R Z6930 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1072,(R Z5221 u127 127),Z1072,Z1072⟩,⟨(R u109 Z1930 109),Z5838,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 (R u118 Z2771 118) 126),Z7227,(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨Z329,(R Z4551 u127 127),Z329,Z329⟩,⟨Z1188,(R Z5434 u90 90),Z1188,Z1188⟩,⟨Z2077,Z6344,Z2077,Z2077⟩,⟨Z2999,Z7428,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z449 65),Z4815,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1381 u28 28),(R Z5547 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2246 43),Z6809,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3436,Z7769,Z3436,Z3436⟩⟩,⟨⟨Z753,(R (R Z4954 u76 76) u91 91),Z753,Z753⟩,⟨Z1612,(R Z5710 u96 96),Z1612,Z1612⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6969,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4056 u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1106,(R Z5250 u91 91),Z1106,Z1106⟩,⟨Z1982,Z6036,Z1982,Z1982⟩,⟨Z2819,Z7267,Z2819,Z2819⟩⟩,⟨⟨Z350,Z4628,Z350,Z350⟩,⟨Z1205,(R Z5454 u96 96),Z1205,Z1205⟩,⟨Z2093,Z6442,Z2093,Z2093⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7466,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4843 u91 91),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1497,(R (R Z5608 u90 90) u96 96),Z1497,Z1497⟩,⟨(R u45 Z2311 45),Z6860,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3500,Z7806,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4981 u76 76) u90 90) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z5739,Z1731,Z1731⟩,⟨Z2575,Z7013,Z2575,Z2575⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z900,(R (R (R Z4990 u76 76) u90 90) u127 127),Z900,Z900⟩,⟨Z1768,(R Z5753 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2602 113),(R Z7056 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4100 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u118 Z1125 118),Z5259,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2006,Z6054,Z2006,Z2006⟩,⟨(R Z2835 u127 127),(R Z7295 u16 16),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z356,Z4656,Z356,Z356⟩,⟨Z1216,Z5460,Z1216,Z1216⟩,⟨Z2098,Z6468,Z2098,Z2098⟩,⟨(R u126 (R u118 Z3193 118) 126),Z7532,(R u126 (R u118 Z3193 118) 126),(R u126 (R u118 Z3193 118) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4851,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1507,(R (R Z5613 u90 90) u96 96),Z1507,Z1507⟩,⟨(R u109 Z2322 109),Z6871,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z972 84),(R (R (R Z5020 u76 76) u96 96) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u107 Z1830 107),(R Z5775 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2659 124),Z7140,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z259,(R Z4332 u96 96),Z259,Z259⟩,⟨Z1152,Z5281,Z1152,Z1152⟩,⟨Z2044,Z6174,Z2044,Z2044⟩,⟨(R u118 Z2870 118),(R Z7330 u16 16),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z382,(R Z4743 u76 76),Z382,Z382⟩,⟨Z1254,Z5484,Z1254,Z1254⟩,⟨(R Z2203 u110 110),Z6634,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3321,Z7603,Z3321,Z3321⟩⟩,⟨⟨(R u109 Z659 109),Z4872,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1544 u14 14) u62 62),(R Z5639 u90 90),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6912,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R Z5053 u76 76) u127 127),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1884,(R Z5806 u127 127),Z1884,Z1884⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7193,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z300,(R Z4496 u91 91),Z300,Z300⟩,⟨Z1176,(R Z5418 u90 90),Z1176,Z1176⟩,⟨Z2061,Z6300,Z2061,Z2061⟩,⟨(R (R Z2967 u60 60) u62 62),Z7411,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z399,Z4799,Z399,Z399⟩,⟨Z1314,(R (R Z5520 u90 90) u127 127),Z1314,Z1314⟩,⟨(R u107 Z2233 107),Z6758,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3394,Z7665,Z3394,Z3394⟩⟩,⟨⟨(R (R u78 Z721 78) u110 110),(R Z4922 u76 76),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1582,(R (R Z5679 u91 91) u127 127),Z1582,Z1582⟩,⟨(R u49 Z2505 49),Z6938,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4020,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1090 u81 81),(R Z5234 u127 127),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1950,Z5853,Z1950,Z1950⟩,⟨(R u126 (R u118 Z2780 118) 126),Z7239,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z334,(R Z4568 u96 96),Z334,Z334⟩,⟨Z1193,(R Z5439 u90 90),Z1193,Z1193⟩,⟨Z2082,Z6372,Z2082,Z2082⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7438,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z473,(R Z4827 u90 90),Z473,Z473⟩,⟨Z1467,Z5577,Z1467,Z1467⟩,⟨(R u107 Z2270 107),Z6821,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3463,Z7776,Z3463,Z3463⟩⟩,⟨⟨Z767,(R Z4959 u76 76),Z767,Z767⟩,⟨(R (R (R Z1623 u91 91) u96 96) u127 127),Z5718,(R (R (R Z1623 u91 91) u96 96) u127 127),(R (R (R Z1623 u91 91) u96 96) u127 127)⟩,⟨(R u49 Z2530 49),Z6977,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z906 u20 20),(R (R (R Z5001 u76 76) u91 91) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1778,(R Z5757 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2612 113),Z7073,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4204 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,(R Z5267 u127 127),Z1129,Z1129⟩,⟨Z2020,Z6066,Z2020,Z2020⟩,⟨(R Z2839 u127 127),(R Z7300 u16 16),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z363,Z4680,Z363,Z363⟩,⟨(R Z1223 u20 20),(R Z5466 u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6498,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z3216 64),Z7567,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4858 u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1514,(R Z5620 u90 90),Z1514,Z1514⟩,⟨(R u109 Z2326 109),Z6889,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1018 84),(R Z5029 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1850,(R (R Z5785 u96 96) u127 127),Z1850,Z1850⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7152,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4368 u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1156,Z5288,Z1156,Z1156⟩,⟨Z2049,Z6198,Z2049,Z2049⟩,⟨(R u118 Z2879 118),(R Z7340 u16 16),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z386,(R Z4747 u76 76),Z386,Z386⟩,⟨Z1275,Z5494,Z1275,Z1275⟩,⟨(R u43 Z2214 43),Z6716,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3325,Z7620,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z698 78),Z4878,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u126 (R u78 Z1555 78) 126),(R (R Z5649 u90 90) u127 127),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z6920 u16 16),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3970 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z5211,Z1046,Z1046⟩,⟨Z1888,Z5818,Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z7203,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,Z4520,Z309,Z309⟩,⟨Z1181,Z5425,Z1181,Z1181⟩,⟨Z2065,Z6308,Z2065,Z2065⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7417,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z404,(R Z4803 u96 96),Z404,Z404⟩,⟨Z1324,(R Z5532 u96 96),Z1324,Z1324⟩,⟨(R u107 Z2238 107),(R Z6770 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3413,Z7697,Z3413,Z3413⟩⟩,⟨⟨Z735,(R Z4929 u76 76),Z735,Z735⟩,⟨Z1586,(R Z5693 u91 91),Z1586,Z1586⟩,⟨(R u113 Z2509 113),Z6950,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3654⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,⟨Z1095,(R Z5239 u90 90),Z1095,Z1095⟩,⟨(R Z1966 u54 54),Z5978,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2796,Z7257,Z2796,Z2796⟩⟩,⟨⟨Z341,Z4592,Z341,Z341⟩,⟨Z1197,(R Z5445 u91 91),Z1197,Z1197⟩,⟨Z2086,Z6414,Z2086,Z2086⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7455,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4831 u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1477,(R (R Z5593 u90 90) u91 91),Z1477,Z1477⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6833,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3488,Z7784,Z3488,Z3488⟩⟩,⟨⟨Z775,(R (R Z4965 u76 76) u127 127),Z775,Z775⟩,⟨(R u64 Z1640 64),Z5727,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2551 113),Z7002,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z934 u81 81) u90 90),(R Z5008 u76 76),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1782,(R Z5763 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z7098,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4224,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1137 118),(R Z5271 u96 96),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2025,Z6118,Z2025,Z2025⟩,⟨(R u64 Z2848 64),(R Z7308 u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z372,(R Z4720 u127 127),Z372,Z372⟩,⟨(R u84 Z1233 84),(R (R Z5472 u96 96) u127 127),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6578,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z3273 64),Z7573,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4862 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1519,(R Z5627 u90 90),Z1519,Z1519⟩,⟨(R u45 Z2331 45),Z6902,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R Z5035 u76 76) u127 127),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1862,Z5792,Z1862,Z1862⟩,⟨(R u84 Z2670 84),(R Z7176 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u78 Z284 78),Z4408,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1160,Z5294,Z1160,Z1160⟩,⟨Z2053,(R Z6242 u16 16),Z2053,Z2053⟩,⟨(R u49 Z2902 49),(R Z7351 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z390,(R Z4772 u91 91),Z390,Z390⟩,⟨Z1299,(R Z5502 u127 127),Z1299,Z1299⟩,⟨(R u43 Z2224 43),(R Z6732 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3351,Z7653,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z703 78),Z4884,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1574,(R (R Z5662 u91 91) u127 127),Z1574,Z1574⟩,⟨(R u49 Z2490 49),(R Z6926 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3996,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1067,Z5216,Z1067,Z1067⟩,⟨(R u109 Z1918 109),(R Z5827 u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 (R u118 Z2762 118) 126),Z7219,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z320,Z4536,Z320,Z320⟩,⟨Z1185,(R (R Z5431 u90 90) u91 91),Z1185,Z1185⟩,⟨Z2069,Z6326,Z2069,Z2069⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7425,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4812 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1328 u28 28),(R Z5544 u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2242,Z6787,Z2242,Z2242⟩,⟨Z3432,Z7703,Z3432,Z3432⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4936 u76 76) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1590,(R (R Z5704 u91 91) u127 127),Z1590,Z1590⟩,⟨(R u113 Z2515 113),Z6962,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4036,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1100,(R (R Z5246 u90 90) u127 127),Z1100,Z1100⟩,⟨(R u118 Z1975 118),Z6007,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2810,Z7263,Z2810,Z2810⟩⟩,⟨⟨Z347,Z4608,Z347,Z347⟩,⟨Z1201,(R Z5449 u91 91),Z1201,Z1201⟩,⟨Z2090,Z6428,Z2090,Z2090⟩,⟨(R u45 Z3121 45),Z7461,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4837 u90 90) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1490,(R Z5603 u90 90),Z1490,Z1490⟩,⟨(R u45 Z2308 45),Z6856,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3495,Z7798,Z3495,Z3495⟩⟩,⟨⟨Z812,(R Z4972 u76 76),Z812,Z812⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5734,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),Z7007,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),(R (R Z5014 u76 76) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u107 Z1818 107),(R Z5769 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2651 u20 20),Z7112,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4252 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1148,Z5277,Z1148,Z1148⟩,⟨Z2035,Z6140,Z2035,Z2035⟩,⟨Z2859,(R Z7323 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4739 u76 76) u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1240 84),Z5476,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2177,Z6592,Z2177,Z2177⟩,⟨Z3317,Z7598,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4868,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1530,(R Z5633 u90 90),Z1530,Z1530⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6906,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z5043 u76 76),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1874,Z5798,Z1874,Z1874⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7186 u16 16),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4468 u90 90) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1166,(R Z5302 u127 127),Z1166,Z1166⟩,⟨Z2057,(R Z6250 u16 16),Z2057,Z2057⟩,⟨Z2942,(R Z7365 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z394,Z4776,Z394,Z394⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z5512 u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u107 Z2228 107),Z6749,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3378,Z7658,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z711 78),(R Z4893 u127 127),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1578,(R (R Z5667 u91 91) u96 96),Z1578,Z1578⟩,⟨(R u49 Z2495 49),Z6933,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R Z5222 u90 90),Z1076,Z1076⟩,⟨(R u109 Z1931 109),Z5839,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 (R u118 Z2774 118) 126),Z7229,(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨Z330,(R Z4552 u127 127),Z330,Z330⟩,⟨Z1189,(R Z5435 u90 90),Z1189,Z1189⟩,⟨Z2078,Z6350,Z2078,Z2078⟩,⟨(R u43 Z3015 43),Z7429,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z455,Z4820,Z455,Z455⟩,⟨(R Z1382 u28 28),(R (R Z5550 u96 96) u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2247 43),Z6810,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3437,Z7770,Z3437,Z3437⟩⟩,⟨⟨Z755,(R Z4955 u76 76),Z755,Z755⟩,⟨(R (R Z1619 u91 91) u96 96),(R Z5711 u96 96),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨Z2522,Z6971,Z2522,Z2522⟩,Z3682⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4076 u76 76) u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1107,(R Z5252 u91 91),Z1107,Z1107⟩,⟨(R u118 Z1985 118),(R Z6040 u16 16),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2820,Z7270,Z2820,Z2820⟩⟩,⟨⟨Z351,Z4632,Z351,Z351⟩,⟨Z1209,Z5455,Z1209,Z1209⟩,⟨Z2094,Z6458,Z2094,Z2094⟩,⟨(R u109 Z3150 109),Z7492,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4844 u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1498,(R (R Z5609 u90 90) u96 96),Z1498,Z1498⟩,⟨(R u45 Z2312 45),Z6861,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4983 u76 76) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R Z5742 u127 127),Z1742,Z1742⟩,⟨(R u49 Z2576 49),Z7014,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z901,(R (R (R Z4992 u76 76) u91 91) u96 96),Z901,Z901⟩,⟨Z1769,(R Z5754 u96 96),Z1769,Z1769⟩,⟨(R u113 Z2603 113),(R Z7059 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,(R Z4104 u76 76),Z194,Z194⟩,⟨Z1126,Z5260,Z1126,Z1126⟩,⟨Z2015,Z6056,Z2015,Z2015⟩,⟨Z2836,(R Z7296 u16 16),Z2836,Z2836⟩⟩,⟨⟨Z357,Z4660,Z357,Z357⟩,⟨Z1217,(R Z5463 u127 127),Z1217,Z1217⟩,⟨Z2099,Z6472,Z2099,Z2099⟩,⟨(R u126 (R u118 Z3202 118) 126),Z7533,(R u126 (R u118 Z3202 118) 126),(R u126 (R u118 Z3202 118) 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4853,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1509,(R (R (R Z5616 u90 90) u96 96) u127 127),Z1509,Z1509⟩,⟨(R u109 Z2323 109),Z6872,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3519⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3830,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z981,(R Z5022 u76 76),Z981,Z981⟩,⟨Z1837,(R (R Z5778 u96 96) u127 127),Z1837,Z1837⟩,⟨Z2660,Z7142,Z2660,Z2660⟩⟩,⟨⟨Z263,Z4349,Z263,Z263⟩,⟨Z1153,(R Z5284 u127 127),Z1153,Z1153⟩,⟨Z2046,Z6176,Z2046,Z2046⟩,⟨Z2872,(R Z7332 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z383,(R Z4744 u76 76),Z383,Z383⟩,⟨Z1255,(R Z5487 u127 127),Z1255,Z1255⟩,⟨(R Z2204 u110 110),Z6713,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3322,Z7605,Z3322,Z3322⟩⟩,⟨⟨(R u109 Z660 109),(R Z4875 u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1545 u14 14) u62 62),(R (R Z5642 u90 90) u127 127),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨Z2435,Z6915,Z2435,Z2435⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1038 84),Z5208,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1885,Z5807,Z1885,Z1885⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7194,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z302,(R Z4500 u91 91),Z302,Z302⟩,⟨Z1177,Z5420,Z1177,Z1177⟩,⟨Z2062,Z6302,Z2062,Z2062⟩,⟨(R (R Z2968 u60 60) u62 62),Z7412,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z400,(R Z4800 u90 90),Z400,Z400⟩,⟨Z1315,(R Z5521 u91 91),Z1315,Z1315⟩,⟨(R u107 Z2234 107),(R Z6764 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3395,Z7667,Z3395,Z3395⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R (R Z4924 u76 76) u90 90),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1583,(R Z5683 u91 91),Z1583,Z1583⟩,⟨(R u113 Z2506 113),Z6940,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u81 81),(R (R Z5235 u90 90) u91 91),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1956,(R Z5856 u127 127),Z1956,Z1956⟩,⟨(R u118 Z2783 118),Z7240,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z335,(R Z4572 u96 96),Z335,Z335⟩,⟨Z1194,(R (R Z5442 u90 90) u127 127),Z1194,Z1194⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7442,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z474,(R (R Z4828 u90 90) u96 96),Z474,Z474⟩,⟨Z1468,(R Z5580 u127 127),Z1468,Z1468⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6822,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3464,Z7777,Z3464,Z3464⟩⟩,⟨⟨Z772,(R Z4960 u76 76),Z772,Z772⟩,⟨Z1627,Z5720,Z1627,Z1627⟩,⟨(R u49 Z2531 49),Z6980,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z907 u20 20),(R (R Z5002 u76 76) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1779,(R (R Z5760 u96 96) u127 127),Z1779,Z1779⟩,⟨(R u113 Z2613 113),Z7074,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4212,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 Z1130 118),(R Z5268 u96 96),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2021,Z6068,Z2021,Z2021⟩,⟨Z2840,(R Z7301 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z365,(R Z4692 u127 127),Z365,Z365⟩,⟨(R Z1224 u20 20),(R Z5467 u96 96),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6500,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3220 64),Z7569,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z618,(R Z4859 u96 96),Z618,Z618⟩,⟨Z1515,(R Z5621 u90 90),Z1515,Z1515⟩,⟨(R u109 Z2327 109),Z6892,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z5030 u76 76),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1853,Z5789,Z1853,Z1853⟩,⟨(R u84 Z2664 84),Z7164,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4372 u90 90),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1157,(R Z5291 u127 127),Z1157,Z1157⟩,⟨Z2050,Z6200,Z2050,Z2050⟩,⟨(R u118 Z2882 118),(R Z7341 u16 16),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z387,(R (R Z4750 u76 76) u127 127),Z387,Z387⟩,⟨Z1276,Z5495,Z1276,Z1276⟩,⟨(R u43 Z2216 43),Z6719,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3326,Z7635,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z699 78),Z4879,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u126 (R u78 Z1565 78) 126),(R (R Z5653 u91 91) u96 96),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R (R Z2484 u110 110) u128 128),(R Z6921 u16 16),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3975 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1063,(R Z5212 u96 96),Z1063,Z1063⟩,⟨Z1889,Z5819,Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z7207,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z310,Z4524,Z310,Z310⟩,⟨Z1182,Z5426,Z1182,Z1182⟩,⟨Z2066,Z6314,Z2066,Z2066⟩,⟨(R u124 Z2975 124),Z7418,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z405,Z4805,Z405,Z405⟩,⟨Z1325,Z5537,Z1325,Z1325⟩,⟨(R u107 Z2239 107),(R Z6773 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3415,Z7698,Z3415,Z3415⟩⟩,⟨⟨(R Z746 u16 16),(R Z4931 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1587,(R Z5694 u91 91),Z1587,Z1587⟩,⟨(R u113 Z2511 113),Z6951,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3656⟩⟩,⟨⟨⟨Z150,Z4029,Z150,Z150⟩,⟨Z1096,(R Z5241 u90 90),Z1096,Z1096⟩,⟨(R Z1967 u54 54),Z5994,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2797,Z7258,Z2797,Z2797⟩⟩,⟨⟨Z343,Z4596,Z343,Z343⟩,⟨Z1198,(R Z5446 u91 91),Z1198,Z1198⟩,⟨Z2087,Z6416,Z2087,Z2087⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7456,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4832 u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1487,(R (R Z5594 u90 90) u91 91),Z1487,Z1487⟩,⟨(R u45 Z2299 45),Z6848,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3489,Z7785,Z3489,Z3489⟩⟩,⟨⟨Z776,(R (R Z4967 u76 76) u91 91),Z776,Z776⟩,⟨(R (R Z1646 u16 16) u28 28),Z5728,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7003,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R Z5011 u76 76) u127 127),Z936,Z936⟩,⟨Z1784,(R Z5764 u96 96),Z1784,Z1784⟩,⟨Z2626,Z7102,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z231 65),Z4232,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u118 Z1139 118),(R Z5272 u96 96),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2026,Z6124,Z2026,Z2026⟩,⟨(R u64 Z2849 64),(R Z7311 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4734 u76 76),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u84 Z1234 84),Z5473,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2155,Z6580,Z2155,Z2155⟩,⟨(R u64 Z3274 64),Z7576,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4863 u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1520,(R Z5628 u90 90),Z1520,Z1520⟩,⟨(R u45 Z2334 45),Z6903,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1025 84),(R Z5036 u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1863,(R Z5795 u127 127),Z1863,Z1863⟩,⟨(R u124 Z2671 124),(R Z7177 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4420 u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1161,(R Z5297 u127 127),Z1161,Z1161⟩,⟨Z2054,(R Z6244 u16 16),Z2054,Z2054⟩,⟨(R u113 Z2928 113),(R Z7362 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z391,Z4773,Z391,Z391⟩,⟨(R (R (R Z1301 u81 81) u90 90) u91 91),(R Z5505 u127 127),(R (R (R Z1301 u81 81) u90 90) u91 91),(R (R (R Z1301 u81 81) u90 90) u91 91)⟩,⟨(R u43 Z2225 43),Z6736,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3352,Z7654,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z705 78),Z4885,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1575,(R (R Z5663 u91 91) u96 96),Z1575,Z1575⟩,⟨(R u49 Z2491 49),(R Z6927 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3999 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1068,Z5217,Z1068,Z1068⟩,⟨(R u109 Z1924 109),Z5828,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u126 (R u118 Z2768 118) 126),Z7220,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z321,Z4540,Z321,Z321⟩,⟨Z1186,(R Z5432 u90 90),Z1186,Z1186⟩,⟨Z2070,Z6328,Z2070,Z2070⟩,⟨(R u124 Z2986 124),Z7426,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4813 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1330 u28 28),(R Z5545 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2243 43),Z6797,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3433,Z7706,Z3433,Z3433⟩⟩,⟨⟨Z750,(R Z4952 u76 76),Z750,Z750⟩,⟨Z1591,(R Z5708 u96 96),Z1591,Z1591⟩,⟨(R u113 Z2516 113),Z6963,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4047 u127 127),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1101,(R Z5247 u91 91),Z1101,Z1101⟩,⟨(R u118 Z1979 118),Z6008,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2816,Z7265,Z2816,Z2816⟩⟩,⟨⟨Z348,(R Z4620 u127 127),Z348,Z348⟩,⟨Z1203,(R Z5450 u91 91),Z1203,Z1203⟩,⟨Z2091,Z6430,Z2091,Z2091⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7462,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4838 u91 91),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1493,(R Z5604 u90 90),Z1493,Z1493⟩,⟨(R u45 Z2309 45),Z6857,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3496,Z7801,Z3496,Z3496⟩⟩,⟨⟨(R u78 Z818 78),(R Z4975 u76 76),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5737 u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),Z7009,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,(R (R Z5015 u76 76) u96 96),Z962,Z962⟩,⟨(R u107 Z1819 107),(R Z5770 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7115,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4328,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1149,Z5278,Z1149,Z1149⟩,⟨Z2038,Z6148,Z2038,Z2038⟩,⟨(R u64 Z2860 64),(R Z7325 u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4740 u76 76),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1243,(R Z5480 u127 127),Z1243,Z1243⟩,⟨Z2178,Z6620,Z2178,Z2178⟩,⟨Z3318,Z7599,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4869,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1540 u14 14),(R Z5634 u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6909,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R Z5046 u76 76) u127 127),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1875,(R Z5801 u127 127),Z1875,Z1875⟩,⟨Z2681,Z7189,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4476 u91 91) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1167,Z5303,Z1167,Z1167⟩,⟨Z2058,(R Z6258 u16 16),Z2058,Z2058⟩,⟨Z2946,(R Z7367 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z395,Z4778,Z395,Z395⟩,⟨(R (R Z1306 u81 81) u91 91),(R Z5514 u90 90),(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,⟨(R u107 Z2229 107),Z6751,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3382,Z7660,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z714 78),Z4894,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1579,(R (R Z5668 u91 91) u96 96),Z1579,Z1579⟩,⟨(R u49 Z2496 49),Z6934,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4009 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1082,(R Z5223 u91 91),Z1082,Z1082⟩,⟨(R u109 Z1936 109),(R Z5842 u127 127),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u126 (R u118 Z2775 118) 126),Z7231,(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨Z331,(R Z4556 u96 96),Z331,Z331⟩,⟨Z1190,(R Z5436 u90 90),Z1190,Z1190⟩,⟨Z2079,Z6356,Z2079,Z2079⟩,⟨(R u43 Z3018 43),Z7432,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z459,Z4821,Z459,Z459⟩,⟨(R Z1383 u28 28),Z5562,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2249 43),Z6811,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3439,Z7771,Z3439,Z3439⟩⟩,⟨⟨Z756,(R (R Z4956 u76 76) u96 96),Z756,Z756⟩,⟨(R (R (R Z1620 u91 91) u96 96) u127 127),(R Z5712 u96 96),(R (R (R Z1620 u91 91) u96 96) u127 127),(R (R (R Z1620 u91 91) u96 96) u127 127)⟩,⟨(R u49 Z2524 49),Z6973,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3683⟩⟩,⟨⟨⟨Z180,(R (R Z4084 u76 76) u96 96),Z180,Z180⟩,⟨Z1109,(R Z5254 u91 91),Z1109,Z1109⟩,⟨(R u118 Z1988 118),Z6042,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2823,Z7272,Z2823,Z2823⟩⟩,⟨⟨Z352,Z4636,Z352,Z352⟩,⟨Z1210,Z5456,Z1210,Z1210⟩,⟨Z2095,Z6460,Z2095,Z2095⟩,⟨(R u109 Z3151 109),Z7503,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4845 u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1500,(R (R Z5610 u90 90) u96 96),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6863,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4984 u76 76) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1743,Z5743,Z1743,Z1743⟩,⟨(R u49 Z2579 49),Z7025,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27363 ok27363)
