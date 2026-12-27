import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s41860 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457297) (lf 140753327358060) (lf 155653)) (node (lf 22542605918217) (lf 116561319460928) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 9372062974519473537064) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 765699906710355976) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370119) (lf 3457353) (lf 140750240481342) (lf 110511187370119)) (node (lf 1071961176731369614) (lf 1144037459110920227) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192777) (lf 1144027563506122816) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389501029) (lf 765699906978791436) (lf 8389501029) (lf 8389501029))) (node (node (lf 46730922074117) (lf 3252619) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524816023577) (lf 918817895189413912) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288981) (lf 9150593980134220103758) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107209818288) (lf 6125057700878335901710) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1269907) (lf 918841536971112478) (lf 1269907) (lf 1269907)) (node (lf 117111747289221) (lf 9371864810638310735902) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 116010826072120) (lf 1826975) (lf 1826975)) (node (lf 9445854496202495295672) (lf 765703206855852070) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 1062946280089419812) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 918844288233209928) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323589) (lf 9371846809433940754486) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487820840) (lf 792727002032717832) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5033517067) (lf 3375445) (lf 1153029269094957112) (lf 5033517067)) (node (lf 2007219) (lf 7822131139562495524888) (lf 2007219) (lf 2007219)) (node (lf 1080987069898670284) (lf 8265060189303468556360) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826438291535) (lf 792724803277864972) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (node (lf 8254808107) (lf 9371954879332323426328) (lf 8254808107) (lf 8254808107)) (node (lf 15101272217) (lf 1144030862041382996) (lf 15101272217) (lf 15101272217)) (node (lf 13724936101522781798484) (lf 8707691943194918322190) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10551960965571011592206) (lf 1144001175226703902) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 1080950780309930014) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 122607359016998) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 1062942981286101034) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3522861) (lf 8707691956389057855526) (lf 10000375941)) (node (lf 8560118009301034107016) (lf 1008918479804039244) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028197523471) (lf 954863184882860086) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108474212521) (lf 8707691939896383438856) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13758472331) (lf 3473761) (lf 1153049061109858372) (lf 13758472331)) (node (lf 34638441930791) (lf 819738699360550936) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 1008916276016054344) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718415) (lf 140749300662284) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671546515) (lf 918823944382414872) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672799) (lf 9371702681051725103134) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810635) (lf 140752454746120) (lf 1810635) (lf 1810635)) (node (lf 7986798647) (lf 801728704534691860) (lf 7986798647) (lf 7986798647))) (node (node (lf 123156108132504) (lf 100066497396790) (lf 123156108132504) (lf 123156108132504)) (node (lf 110514274869385) (lf 1008898681950699560) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 950363987328352312) (lf 1990819) (lf 1990819)) (node (lf 9445881521099197104318) (lf 936846589766008882) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 8707718980185845383210) (lf 13355786375)) (node (lf 11879637135) (lf 1008922877850550356) (lf 11879637135) (lf 11879637135)) (node (lf 44535523156041) (lf 1080973869248479296) (lf 44535523156041) (lf 44535523156041)) (node (lf 7181262891) (lf 1153055654153191432) (lf 7181262891) (lf 7181262891))) (node (node (lf 927828394254614662) (lf 3195245) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802505322663) (lf 1116976278525181976) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 9371900864724097204300) (lf 1777875) (lf 1777875)) (node (lf 132507192074417) (lf 1153035863212032012) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094446217) (lf 83571205759000) (lf 101715094446217) (lf 101715094446217)) (node (lf 1614019) (lf 1116979577060065310) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 122607358820366) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466033208) (lf 8707691946493453205524) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026913085091496068) (lf 1080971125167358006) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262138234951729288) (lf 8265069178910537269288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 6789032397843495747592) (lf 15638241445) (lf 15638241445)) (node (lf 3260675) (lf 140750240350270) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 792724804888477732) (lf 1106053)) (node (lf 57727112241161) (lf 123158389325888) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 927841584031465526) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 855771899257929736) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111941) (lf 3375437) (lf 1098992670099800144) (lf 110512261111941)) (node (lf 16107577512) (lf 1117024662070427760) (lf 16107577512) (lf 16107577512)) (node (lf 114912858317001) (lf 116556554731584) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057873101) (lf 882793497290637324) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10182981044251920580612) (lf 3449251) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 8855364980474223640600) (lf 12416639129) (lf 12416639129)) (node (lf 6510288969) (lf 9372026966613175435342) (lf 6510288969) (lf 6510288969)) (node (lf 16846315699) (lf 7674584203072756809742) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805797005) (lf 1008893184392323102) (lf 10805797005) (lf 10805797005)) (node (lf 8412634141899923931268) (lf 927828392979054622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 122608701145156) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1024123) (lf 882796797167697958) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 8707691955289546227748) (lf 2483101701)) (node (lf 128104984289445) (lf 1008916274136809539) (lf 128104984289445) (lf 128104984289445)) (node (lf 130305886822541) (lf 9150503894947532996662) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205353373736) (lf 828759097586679816) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476770955) (lf 3490133) (lf 8707908139066776682552) (lf 11476770955)) (node (lf 1515669) (lf 711652312329994264) (lf 1515669) (lf 1515669)) (node (lf 1745107) (lf 9371864833728054919240) (lf 1745107) (lf 1745107)) (node (lf 132507192090831) (lf 6789167508031340363788) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 1414197357364723738) (lf 1116976278794076184) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 778333) (lf 1117015861212676192) (lf 778333) (lf 778333)) (node (lf 16712114405) (lf 8707800029585975410702) (lf 16712114405) (lf 16712114405))) (node (node (lf 86441664369572064459407374) (lf 107213658521640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486430125394151096454) (lf 1144001175227432990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 140752455024682) (lf 1925349) (lf 1925349)) (node (lf 14093884494345342271550) (lf 97868347342898) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 8707908129171172032550) (lf 13221666949)) (node (lf 128654337392778) (lf 112161125793868) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644900102929432590) (lf 1008906380411404342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835670185) (lf 1153025967338799112) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2080497675) (lf 3162467) (lf 1153051260938453072) (lf 2080497675)) (node (lf 34638307680295) (lf 7822239225953552613400) (lf 34638307680295) (lf 34638307680295)) (node (lf 729171) (lf 9372026963314640552008) (lf 729171) (lf 729171)) (node (lf 62129856946257) (lf 7674674273965792755724) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159239) (lf 954870333587488792) (lf 12282159239) (lf 12282159239)) (node (lf 17114325151) (lf 7822239229252087496734) (lf 17114325151) (lf 17114325151)) (node (lf 2056415) (lf 122607358803980) (lf 2056415) (lf 2056415)) (node (lf 16712130743) (lf 1044923084413141012) (lf 16712130743) (lf 16712130743))) (node (node (lf 417827) (lf 900827140072210486) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 1144006672785080360) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852597349) (lf 140752455188542) (lf 7852597349) (lf 7852597349)) (node (lf 141304358969569) (lf 140749435043890) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 1153051258388316202) (lf 13356032135)) (node (lf 16040468623) (lf 116561319788628) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412361) (lf 927853678659469376) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726059) (lf 792711609138135052) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435924489) (lf 3342703) (lf 5435924489) (lf 5435924489)) (node (lf 9076626847213796245654) (lf 7600959361861928157208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 9371954907919625748556) (lf 1777815) (lf 1777815)) (node (lf 132507057856721) (lf 738678309348737038) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969714099905612644488) (lf 1143997876692082712) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 7600959365160463040542) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 122606285127700) (lf 15101305037) (lf 15101305037)) (node (lf 141303956299961) (lf 765702107344224292) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10847144904496058220550) (lf 100066497888310) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 8265096200508301541416) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 1152998479547695112) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 1098986071956291652) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 6789167521225479897124) (lf 1138823)) (node (lf 57728185999369) (lf 136350381572160) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827885064449117683724) (lf 1116992771199598646) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500755017) (lf 1062937482117349384) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900812293645844612) (lf 3490125) (lf 1099008063262589036) (lf 900812293645844612)) (node (lf 12282388627) (lf 1144050657881211000) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 123153624596544) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080994218402152652) (lf 140748226920460) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10268876947) (lf 3187075) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297241) (lf 8265096191712208519192) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973286937) (lf 8855446078252865290324) (lf 5973286937) (lf 5973286937)) (node (lf 66528306159701) (lf 8560036925811680657422) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805747853) (lf 1080953531370700830) (lf 10805747853) (lf 10805747853)) (node (lf 5302198343) (lf 9150539910550412492830) (lf 5302198343) (lf 5302198343)) (node (lf 123709622460577) (lf 134154579869812) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114816747) (lf 1098969579281874982) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 8560226089090658467876) (lf 4630618117)) (node (lf 128105521225897) (lf 1117002671837872200) (lf 128105521225897) (lf 128105521225897)) (node (lf 8707800064226900869260) (lf 8265069186607118663734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915977) (lf 1062946278210371592) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624270987) (lf 3490135) (lf 8707746012778725933118) (lf 13624270987)) (node (lf 2007205) (lf 7527028270378879615000) (lf 2007205) (lf 2007205)) (node (lf 1744981) (lf 9371873840927309676616) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 801737500090843148) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691192343) (lf 13086752803) (lf 3691192343) (lf 3691192343)) (node (lf 4362592287) (lf 756691603112132638) (lf 4362592287) (lf 4362592287)) (node (lf 761883) (lf 9372063014101892137072) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 8707908115977032499214) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104918) (lf 1008898686447255592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 8855256902879259574312) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 116012436815952) (lf 1925351) (lf 1925351)) (node (lf 141304358985919) (lf 114361021759568) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1006706695) (lf 3178809) (lf 1044931881982558250) (lf 1006706695)) (node (lf 7315169293) (lf 1008919579315667022) (lf 7315169293) (lf 7315169293)) (node (lf 131405666967695) (lf 9372026953419035902006) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150634525732254580904) (lf 8560226073697495678984) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5301854223) (lf 3342691) (lf 1153055660864077932) (lf 5301854223)) (node (lf 101717107957927) (lf 819738703387082776) (lf 101717107957927) (lf 101717107957927)) (node (lf 680007) (lf 7822347340931912024140) (lf 680007) (lf 680007)) (node (lf 1657386792662171728) (lf 8707718963693170966540) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 31337759301641) (lf 1008913529116033048) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926223028280) (lf 819742001921966110) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056395) (lf 1004417075508805644) (lf 2056395) (lf 2056395)) (node (lf 17114783927) (lf 6125057704176870785044) (lf 17114783927) (lf 17114783927))) (node (node (lf 1466531) (lf 954870335600754742) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 9150485872852442087464) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 140753327874156) (lf 7315693637) (lf 7315693637)) (node (lf 141304291852512) (lf 1044936279357980728) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 1677795333) (lf 3227973) (lf 936849889374634040) (lf 1677795333)) (node (lf 16040419471) (lf 1117015860944044067) (lf 16040419471) (lf 16040419471)) (node (lf 6510223439) (lf 1117004865827602496) (lf 6510223439) (lf 6510223439)) (node (lf 16846250155) (lf 8781289767206029213708) (lf 16846250155) (lf 16846250155))) (node (node (lf 149538950201352) (lf 3457393) (lf 149538950201352) (lf 149538950201352)) (node (lf 35737953558569) (lf 9150485864056349065240) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827015) (lf 1117004866096398412) (lf 1827015) (lf 1827015)) (node (lf 132507057660081) (lf 828750301896310798) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161560200) (lf 878301993499017246) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681079912863791333380) (lf 9150485867354883948574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810637) (lf 122606553661476) (lf 1810637) (lf 1810637)) (node (lf 141303956185273) (lf 855774099891798052) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15503532199) (lf 109964249595968) (lf 15503532199) (lf 15503532199)) (node (lf 99740291179273090748661770) (lf 8855446054063609479208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944167) (lf 7674485120582419595272) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 1071971071261786192) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 828759099465728036) (lf 1204363)) (node (lf 128104447402149) (lf 8322048064) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 8265042165009354391606) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 792723703497785352) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 3440975) (lf 8707908135768241799218) (lf 1138699)) (node (lf 1089971177395601554) (lf 711652308303462424) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353741) (lf 1144046255204073536) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 7010501415318493364236) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 3416479) (lf 14295441557) (lf 14295441557)) (node (lf 136901614182553) (lf 9371900836136794882072) (lf 136901614182553) (lf 136901614182553)) (node (lf 16711885013) (lf 1080980467123880020) (lf 16711885013) (lf 16711885013)) (node (lf 66528306045013) (lf 936845489046421518) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1220749) (lf 1116979577060089886) (lf 1220749) (lf 1220749)) (node (lf 5302181895) (lf 9150593953745941037086) (lf 5302181895) (lf 5302181895)) (node (lf 8302034753247350751392) (lf 116010289233956) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1711436586065756252) (lf 828755800662409258) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 801737501835673638) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 927853686511222860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 9371873831031705026614) (lf 1695823) (lf 1695823)) (node (lf 132506789388489) (lf 7010591485112017682440) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 106507) (lf 3318163) (lf 1153051259730493502) (lf 106507)) (node (lf 34638441930803) (lf 8855193843688383250456) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632852) (lf 954873080487510088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485263) (lf 936845488912203788) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268893331) (lf 878301993096364056) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 8264898036627138740254) (lf 69823350956063) (lf 69823350956063)) (node (lf 614427) (lf 122606285029384) (lf 614427) (lf 614427)) (node (lf 8121147447) (lf 738678309751390228) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829785) (lf 92369916493864) (lf 10805829785) (lf 10805829785)) (node (lf 99135754527523827993837576) (lf 900812289283194920) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990891) (lf 129757338796140) (lf 1990891) (lf 1990891)) (node (lf 140204578889919) (lf 134152231059572) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 8707664936990316838954) (lf 4765048839)) (node (lf 12819243179) (lf 1144027568137027662) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125297806) (lf 918844280247222336) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480967) (lf 3260777) (lf 10671480967) (lf 10671480967)) (node (lf 101717107859607) (lf 927825091357048856) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 8265096220299510841420) (lf 974919) (lf 974919)) (node (lf 141303419363565) (lf 1153029266142167052) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560988180) (lf 1116982327987077144) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1597507) (lf 927828389891932190) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 140752454778892) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 1153014973027663892) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10773348921001831055364) (lf 1008913531129298998) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906121) (lf 7822338313941447966760) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778560549) (lf 720652915320127496) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 882809991307231294) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899282953) (lf 3211591) (lf 936853187909517374) (lf 4899282953)) (node (lf 16040583311) (lf 123153624596515) (lf 16040583311) (lf 16040583311)) (node (lf 5436448841) (lf 1008919572671742016) (lf 5436448841) (lf 5436448841)) (node (lf 8389501035) (lf 7231790286609372577804) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013723795) (lf 3195253) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 7822338305145354944536) (lf 66524279136297) (lf 66524279136297)) (node (lf 1630359) (lf 9150539936938691559502) (lf 1630359) (lf 1630359)) (node (lf 141303419117745) (lf 1044923084010487822) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 253979) (lf 900809546275553310) (lf 253979) (lf 253979)) (node (lf 125907840344261) (lf 8265060166213724373022) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 14161412256) (lf 778271) (lf 778271)) (node (lf 9445854497302812360888) (lf 1062939682751217700) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15503515783) (lf 113260637044800) (lf 15503515783) (lf 15503515783)) (node (lf 15772278987) (lf 9150666016837537234984) (lf 15772278987) (lf 15772278987)) (node (lf 6912794663) (lf 720657313366704136) (lf 6912794663) (lf 6912794663)) (node (lf 3457291) (lf 1099005863165591656) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 548869) (lf 3490065) (lf 1099009161700474990) (lf 548869)) (node (lf 57727112241189) (lf 123151745286179) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710789) (lf 1144006672785571880) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 96767761776648) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261111943) (lf 3490121) (lf 936856486444400708) (lf 110512261111943)) (node (lf 1071961176731336846) (lf 1144037461594194016) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510223433) (lf 1008922871206674496) (lf 6510223433) (lf 6510223433)) (node (lf 7315693645) (lf 96767761809420) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243006692703223812) (lf 3375481) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279021593) (lf 9371864807339775852568) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385289) (lf 1008919574550937678) (lf 5973385289) (lf 5973385289)) (node (lf 9445818464106941382832) (lf 6272631653468280750094) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269899) (lf 927831144039825438) (lf 1269899) (lf 1269899)) (node (lf 125907840311429) (lf 7822347315643144585246) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 122607895838776) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 96768164626470) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3473695) (lf 1098975077108449316) (lf 1089541)) (node (lf 128104447402121) (lf 927851487487967304) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724033677) (lf 7822338321638029361206) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807456308923179341512744) (lf 6789167505832317108232) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 80396297311661228071944203) (lf 3391829) (lf 8560226100085774745656) (lf 80396297311661228071944203)) (node (lf 16443138213) (lf 8264852997332330070040) (lf 16443138213) (lf 16443138213)) (node (lf 1080987069898670280) (lf 8855355999663247949896) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13503584177088541573222) (lf 7674593209172499939340) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408773) (lf 3359103) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371210584090) (lf 9150666008041444212760) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 16711885001) (lf 9150666047623862812768) (lf 16711885001) (lf 16711885001)) (node (lf 13724936103172250566740) (lf 1153025967741452302) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10551960982613777399830) (lf 1144003926154002462) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 9372026940224896368670) (lf 13490512007) (lf 13490512007)) (node (lf 942183) (lf 140752454991910) (lf 942183) (lf 942183)) (node (lf 14093884496544902529118) (lf 1071950180540858410) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 8560226090190170095654) (lf 11074117765)) (node (lf 1400875) (lf 1080976068271767587) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 9371900852629469298742) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 9002839845076273135624) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13758472325) (lf 3490145) (lf 8707908152260916215888) (lf 13758472325)) (node (lf 65425170178103) (lf 7379517368183718068248) (lf 65425170178103) (lf 65425170178103)) (node (lf 9003002018649834406036) (lf 9371954905720602493000) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017742) (lf 8707664920497642422284) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282159251) (lf 918841536568459288) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 819741997895434270) (lf 12819292319) (lf 12819292319)) (node (lf 2056413) (lf 1004380791624548364) (lf 2056413) (lf 2056413)) (node (lf 16712130803) (lf 828750302298963988) (lf 16712130803) (lf 16712130803))) (node (node (lf 303139) (lf 100060054945846) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 1080956277062369320) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 950373882933149752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881518900173848766) (lf 1044932980823097394) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10134610055) (lf 3440961) (lf 7674728333653995716650) (lf 10134610055)) (node (lf 16040468647) (lf 1080980471888609364) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412365) (lf 1117002666804314176) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960235) (lf 6051171644292049518604) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739465) (lf 3162479) (lf 1006739465) (lf 1006739465)) (node (lf 7010591510958326464662) (lf 83571205734424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 8855446073854818779212) (lf 1827033) (lf 1827033)) (node (lf 141303419363505) (lf 1153051256375050252) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715631349897) (lf 107212585271320) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630403) (lf 86869740617758) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 1004407180038225934) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543862660726840) (lf 8707800032884510294036) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368103) (lf 1116992771199516707) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 9150512894450206359592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 7674476113383164837896) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 936856485370658884) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 7674593222366639472676) (lf 1138821)) (node (lf 31338833158153) (lf 131948912050211) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 954863182198341686) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 882793497022201864) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261243017) (lf 3391821) (lf 140751448440912) (lf 110512261243017)) (node (lf 1466419) (lf 131954482577520) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 1144030862041055296) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057823949) (lf 1044923083876270092) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1243039678052057092) (lf 3473785) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622839) (lf 9150512885654113337368) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 1117005965608026190) (lf 8120967257) (lf 8120967257)) (node (lf 9224480056519836713138) (lf 8560027918612425900046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319067) (lf 1008895937332641822) (lf 1319067) (lf 1319067)) (node (lf 8412670170696942895236) (lf 9371873817837565493278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348688) (lf 129753110380627) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1040507) (lf 936839992696242214) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 1153022670682914852) (lf 4630585349)) (node (lf 101716168319113) (lf 1008916280780783688) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629901) (lf 918834387863830582) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803303) (lf 855780695350951944) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3359063) (lf 1153049060304551992) (lf 13624254603)) (node (lf 2007225) (lf 9371657641756916432920) (lf 2007225) (lf 2007225)) (node (lf 1728707) (lf 7822347338732888768584) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 7010528436916257636364) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677910035) (lf 3473791) (lf 1677910035) (lf 1677910035)) (node (lf 11585104751532353863706) (lf 9372062965723380514840) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 761939) (lf 9372063005305799114848) (lf 761939) (lf 761939)) (node (lf 16712114389) (lf 8781587005880947834894) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282383) (lf 918841537642201128) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646665) (lf 819747495453573160) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 122607895969848) (lf 1990885) (lf 1990885)) (node (lf 115457101795695841518534718) (lf 101166882226232) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 828759099868381226) (lf 13221798021)) (node (lf 2885984269) (lf 112163273277516) (lf 2885984269) (lf 2885984269)) (node (lf 100949364644899552838074382) (lf 9371954895824997842998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579048063176) (lf 7674728314962298044424) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301723147) (lf 3195235) (lf 1153052360450097232) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 8264961083723387158552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 1117002667073142856) (lf 729159) (lf 729159)) (node (lf 62129722695761) (lf 8707691942095406694412) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6715326495144419672198) (lf 1008889885857439768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 139650796011678) (lf 8264961087021922041886) (lf 139650796011678) (lf 139650796011678)) (node (lf 1826971) (lf 1004403881369075724) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 1062937482922655764) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351843) (lf 918834390481076278) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 7527172394363048755240) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258181) (lf 1099000917779185732) (lf 7047258181) (lf 7047258181)) (node (lf 141304358904033) (lf 855785095008075832) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1062947380406353970) (lf 1122313)) (node (lf 12819194023) (lf 1144030866671910996) (lf 12819194023) (lf 12819194023)) (node (lf 62127843434569) (lf 954875276826345536) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846282987) (lf 7674485122781442850828) (lf 16846282987) (lf 16846282987))) (node (node (lf 149534520999944) (lf 3375473) (lf 149534520999944) (lf 149534520999944)) (node (lf 9076653869361651826838) (lf 7822320290746845429784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 9150666036628746534988) (lf 1728711) (lf 1728711)) (node (lf 132507057856689) (lf 747685508603494414) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161576596) (lf 1144021517937393688) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 42336097181701) (lf 7822320294045380313118) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843421) (lf 950373880517230612) (lf 1843421) (lf 1843421)) (node (lf 136905775456441) (lf 96768030408740) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88859811120682653817520134) (lf 107214598537270) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181279307) (lf 8855392010868080934952) (lf 7181279307) (lf 7181279307)) (node (lf 16443547813) (lf 720654014831771656) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 140750643003460) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 7010528450110397169700) (lf 1204359)) (node (lf 97318121824421) (lf 136352529055808) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114947084) (lf 100063880151094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642341) (lf 1071944681372106760) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454317793297612932) (lf 3539277) (lf 140753327489132) (lf 7379454317793297612932)) (node (lf 16308953267) (lf 139651063988348) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353743) (lf 1144037459110920256) (lf 132506252353743) (lf 132506252353743)) (node (lf 131957302051020) (lf 792723703766220812) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1220755) (lf 3219847) (lf 1220755) (lf 1220755)) (node (lf 12416524441) (lf 8855392002071987912728) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 9150593983432754987092) (lf 8120901657) (lf 8120901657)) (node (lf 68727329415253) (lf 7674611224670521081870) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1319061) (lf 1080971123556745246) (lf 1319061) (lf 1319061)) (node (lf 6912811079) (lf 954849990743326750) (lf 6912811079) (lf 6912811079)) (node (lf 141302345441441) (lf 134155385176180) (lf 141302345441441) (lf 141302345441441)) (node (lf 139654823035114) (lf 140748629737510) (lf 139654823035114) (lf 139654823035114)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 8707800041680603316260) (lf 2483200005)) (node (lf 128104984289417) (lf 109962102538312) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898132620) (lf 8855364996966898057270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915945) (lf 1098975075229401096) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3359067) (lf 8781587032269226901566) (lf 11476885643)) (node (lf 2007189) (lf 7600815246673852039192) (lf 2007189) (lf 2007189)) (node (lf 64327135043605) (lf 8265096218100487585864) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735759) (lf 828759097855115276) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080563219) (lf 123158389325859) (lf 2080563219) (lf 2080563219)) (node (lf 8523358271) (lf 7379454321087469649950) (lf 8523358271) (lf 8523358271)) (node (lf 680011) (lf 1144046255204171888) (lf 680011) (lf 680011)) (node (lf 8121147507) (lf 8781695092272004923406) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140627843104910) (lf 1008913530189774888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 9150404808059149271080) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 122609506582608) (lf 1990887) (lf 1990887)) (node (lf 141304358953199) (lf 127555161292904) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 1062946280492073002) (lf 2617319431)) (node (lf 164933992267788) (lf 1080977173353726030) (lf 164933992267788) (lf 164933992267788)) (node (lf 131405532684431) (lf 1116992771468492854) (lf 131405532684431) (lf 131405532684431)) (node (lf 9150666052579047833768) (lf 8707800026287440527368) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10671480971) (lf 3178857) (lf 10671480971) (lf 10671480971)) (node (lf 105015777091751) (lf 9371765728147973521432) (lf 105015777091751) (lf 105015777091751)) (node (lf 974931) (lf 8265069198701746569292) (lf 974931) (lf 974931)) (node (lf 1657386792662138960) (lf 1153025967607234572) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 31337759285257) (lf 1080953530968047640) (lf 31337759285257) (lf 31337759285257)) (node (lf 21475369022) (lf 9371765731446508404766) (lf 21475369022) (lf 21475369022)) (node (lf 1663131) (lf 1044957718492545036) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 7231862348601457147924) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 1008906378532012067) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 900812292772921384) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 140753462091886) (lf 7315693605) (lf 7315693605)) (node (lf 141304291786976) (lf 1062950677867495480) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 40133852209157) (lf 3260741) (lf 1062950678941237304) (lf 40133852209157)) (node (lf 12819161231) (lf 1117015863829921888) (lf 12819161231) (lf 12819161231)) (node (lf 7583965263) (lf 112158508154944) (lf 7583965263) (lf 7583965263)) (node (lf 15772246187) (lf 720657313635139596) (lf 15772246187) (lf 15772246187))) (node (node (lf 149538950184968) (lf 3482023) (lf 149538950184968) (lf 149538950184968)) (node (lf 35737953558553) (lf 900803496679899160) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023647) (lf 9372062994310682837068) (lf 2023647) (lf 2023647)) (node (lf 141303419314385) (lf 855771899660582926) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269787) (lf 89620801388574) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 900806795214782494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 122606687879206) (lf 794719) (lf 794719)) (node (lf 141303956054201) (lf 882795697656070180) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 127005875314855) (lf 112161125400640) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893214411) (lf 9150593959243499175976) (lf 13893214411) (lf 13893214411)) (node (lf 7986815079) (lf 8559928836122088685576) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 1098992669026058320) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3522841) (lf 855780697230000164) (lf 1335435)) (node (lf 101716705222823) (lf 13087244352) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912724082829) (lf 8855337975369133785142) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 7674584199774221926408) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885787659) (lf 3457359) (lf 7674701319752812838968) (lf 2885787659)) (node (lf 1515699) (lf 7379409281792660979736) (lf 1515699) (lf 1515699)) (node (lf 132506252353737) (lf 136347764326464) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856929871) (lf 7231862344203410636812) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10268876933) (lf 3441021) (lf 10268876933) (lf 10268876933)) (node (lf 1116994424628641944) (lf 8855446045267516456984) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14564368537) (lf 9372026969911710318676) (lf 14564368537) (lf 14564368537)) (node (lf 68727329300565) (lf 1062946278613024782) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1810573) (lf 1116999920575774750) (lf 1810573) (lf 1810573)) (node (lf 6912794631) (lf 1008893186271871006) (lf 6912794631) (lf 6912794631)) (node (lf 9445746397716005191840) (lf 122607359000612) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1711436586065690716) (lf 882798996190953514) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 1044931881714122790) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 954875284275494988) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028331806795) (lf 8265096208204882935862) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789388457) (lf 7231952413996934955016) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5167489035) (lf 3375457) (lf 1153052359242137662) (lf 5167489035)) (node (lf 31339772796967) (lf 9150341748868272947224) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 9371900862525073948744) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718443) (lf 1062946278478807052) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671562903) (lf 89620398735384) (lf 10671562903) (lf 10671562903)) (node (lf 4228309023) (lf 8855193846986918133790) (lf 4228309023) (lf 4228309023)) (node (lf 1007643) (lf 116010289004552) (lf 1007643) (lf 1007643)) (node (lf 8523800691) (lf 747685509006147604) (lf 8523800691) (lf 8523800691))) (node (node (lf 15100813471) (lf 107213659013160) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877768) (lf 918826688061112360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925315) (lf 17181597872) (lf 1925315) (lf 1925315)) (node (lf 140204578824383) (lf 17181311136) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 7674674290458467172394) (lf 9597689991)) (node (lf 11879669903) (lf 1008922871206674467) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125265038) (lf 927851479636181056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742763) (lf 8781695088973470040072) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955783) (lf 3309929) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802102669479) (lf 954846689523925016) (lf 135802102669479) (lf 135802102669479)) (node (lf 581655) (lf 8855392030659290234956) (lf 581655) (lf 581655)) (node (lf 132507192107185) (lf 8560226075896518934540) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573028832560988168) (lf 1116976278525206552) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 954849988058808350) (lf 565315) (lf 565315)) (node (lf 6510321749) (lf 122606285078542) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 936845489449074708) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11342749829) (lf 1080963973643681827) (lf 11342749829) (lf 11342749829)) (node (lf 8560262142083443769540) (lf 8265060171711282511912) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 6051162634893771505672) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 1044939577892864062) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 1044939578966605886) (lf 40134926082057)) (node (lf 855780697633505422) (lf 123156242071648) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192781) (lf 1080977167783411776) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930637) (lf 1153002877862707212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 8265060162915189489688) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023575) (lf 954876379022393422) (lf 2023575) (lf 2023575)) (node (lf 9445818464107210014928) (lf 1062937482520002574) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 221203) (lf 900827138461597726) (lf 221203) (lf 221203)) (node (lf 112713432342661) (lf 8855355976573503766558) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 14966718624) (lf 1843423) (lf 1843423)) (node (lf 9445854497302812229816) (lf 1071946882005975076) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8486322021408760414342) (lf 113254932701248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 1080956277868068904) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 7674512142180183867400) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 140753058922600) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155655) (lf 3522833) (lf 140753864228980) (lf 155655)) (node (lf 31338833174537) (lf 123156241842240) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 900819985864589366) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 801728703729385480) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 3244363) (lf 140750643134532) (lf 92919001325701)) (node (lf 1071961176328683662) (lf 1144037463741677664) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 7583965257) (lf 1080980466318344256) (lf 7583965257) (lf 7583965257)) (node (lf 8389501005) (lf 801728703997820940) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182981044251920580612) (lf 3408249) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308765289750265880) (lf 7822347312344609701912) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901717) (lf 9371954909019137376334) (lf 8120901717) (lf 8120901717)) (node (lf 7852679219) (lf 792723703900438542) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579283) (lf 927848736225869854) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 8855364983772758523934) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 122608298491966) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523849851) (lf 801732003874881574) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 872488965) (lf 3490079) (lf 140749300858916) (lf 872488965)) (node (lf 101716705222821) (lf 954873085252239432) (lf 101716705222821) (lf 101716705222821)) (node (lf 121510062301325) (lf 8265060179407863906358) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751456828358694338600) (lf 7674611221371986198536) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3424597) (lf 8707800052675719594040) (lf 9597722763)) (node (lf 16443138197) (lf 8855148807692109463576) (lf 16443138197) (lf 16443138197)) (node (lf 1080987069898653896) (lf 9150503904843137646664) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503521126143666995278) (lf 792727002301153292) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1745045) (lf 3383707) (lf 1745045) (lf 1745045)) (node (lf 1414197357364789290) (lf 1080947481775046680) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 14564270233) (lf 1080987064193646688) (lf 14564270233) (lf 14564270233)) (node (lf 16712114419) (lf 7674728318260832927758) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551960982613777399822) (lf 1144021518340046878) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 1116979577328959518) (lf 15503843527) (lf 15503843527)) (node (lf 106994141370981130044981282) (lf 122607359049770) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 1098971778305130538) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 9002947947960004640806) (lf 13221601413)) (node (lf 352267) (lf 1080976073842098252) (lf 352267) (lf 352267)) (node (lf 100948774286038799349235726) (lf 8855446061760190873654) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905372803241) (lf 1153022668803866632) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112159649513604) (lf 3514795) (lf 9003056057440805912656) (lf 112159649513604)) (node (lf 31339772698647) (lf 7527091320773662916632) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 9150666034429723279432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1974385) (lf 1153019370537369612) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 927831143637172248) (lf 10671546503) (lf 10671546503)) (node (lf 17114325175) (lf 7379517371482252951582) (lf 17114325175) (lf 17114325175)) (node (lf 1810587) (lf 1004392886252634124) (lf 1810587) (lf 1810587)) (node (lf 17114800375) (lf 882793497827508244) (lf 17114800375) (lf 17114800375))) (node (node (lf 319523) (lf 107214598045750) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 1116985074618204200) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 1062972120357503038) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 1062947379332612146) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 8560226092389193351210) (lf 13355835527)) (node (lf 12819243151) (lf 1117009268907638868) (lf 12819243151) (lf 12819243151)) (node (lf 62127843434573) (lf 109959484866624) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846266603) (lf 6124958620587021942796) (lf 16846266603) (lf 16846266603))) (node (node (lf 5435940877) (lf 3244399) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651925158) (lf 1143997876692058136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 9150593979034708475980) (lf 1777863) (lf 1777863)) (node (lf 132507191877809) (lf 720657313769357326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119309428007049) (lf 1143997876691820568) (lf 119309428007049) (lf 119309428007049)) (node (lf 1663171) (lf 1144001175226941470) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 140752454795278) (lf 8389369933) (lf 8389369933)) (node (lf 13872496542763149099064) (lf 1153049057888632852) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10846928731713944436742) (lf 1116992771199623222) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560262142083443753096) (lf 927833890537193512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 8559919828922833928200) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 1044942876427747396) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 792727003911766052) (lf 1335429)) (node (lf 57728185999397) (lf 131952334995520) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947140) (lf 1008906378532094006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 936836692550746120) (lf 1908841) (lf 1908841))) (node (node (lf 756688309476966532) (lf 3440973) (lf 1062977067220303976) (lf 756688309476966532)) (node (lf 3691405331) (lf 1144046259834699888) (lf 3691405331) (lf 3691405331)) (node (lf 132505178595533) (lf 1080987063388209216) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080994218402152652) (lf 1062937482385784844) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1243039678253408260) (lf 3506553) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 101717107875993) (lf 927825094444171288) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288921) (lf 9372062995410194464846) (lf 6510288921) (lf 6510288921)) (node (lf 2007157) (lf 8707601871202370748430) (lf 2007157) (lf 2007157))) (node (node (lf 1269909) (lf 1008913529518686238) (lf 1269909) (lf 1269909)) (node (lf 8412670172895966150788) (lf 8265096195010743402526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315920) (lf 129756533358700) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1007723) (lf 1044926383753330726) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 7674701308757696561188) (lf 1409392645)) (node (lf 128104447385737) (lf 1080973869248479267) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 9371864823832450269238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 936845488643768328) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3408215) (lf 8781713129760258621496) (lf 10403045515)) (node (lf 16443187365) (lf 6715371531134182948888) (lf 16443187365) (lf 16443187365)) (node (lf 1990867) (lf 9150512912042392404040) (lf 1990867) (lf 1990867)) (node (lf 140203907735783) (lf 7674611223571009454092) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 1143997876692549656) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 1144037459111149664) (lf 761931) (lf 761931)) (node (lf 16443547861) (lf 9002947934765865107470) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014032031887) (lf 927848736896958504) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874309) (lf 7379517376979811090472) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 116011228856382) (lf 1876163) (lf 1876163)) (node (lf 141304358985975) (lf 104465417109566) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 855780697632653354) (lf 7231862348606289805445)) (node (lf 7315218469) (lf 1144026468625399884) (lf 7315218469) (lf 7315218469)) (node (lf 131405666967755) (lf 9150666024534118629430) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150666052579048063144) (lf 9002893888271801679880) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2080497671) (lf 3228003) (lf 1153055658985029712) (lf 2080497671)) (node (lf 93696104703966975552176150) (lf 8855256894083166552088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974937) (lf 9372062992111659581512) (lf 974937) (lf 974937)) (node (lf 1657386792662171752) (lf 9002839847275296391180) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1253401) (lf 1008895936929988632) (lf 1253401) (lf 1253401)) (node (lf 175926223028280) (lf 8855256897381701435422) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056403) (lf 950363984375562252) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 1098966279941685268) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368227) (lf 918841538581725238) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 7822320299542938452008) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258149) (lf 140751447679056) (lf 7047258149) (lf 7047258149)) (node (lf 141303956250849) (lf 882806692772347960) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1677795335) (lf 3178821) (lf 140749435174962) (lf 1677795335)) (node (lf 11476983951) (lf 1080987066810892384) (lf 11476983951) (lf 11476983951)) (node (lf 5436465225) (lf 1008918473160097856) (lf 5436465225) (lf 5436465225)) (node (lf 16040943819) (lf 8559928838321111941132) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080049508360) (lf 3408241) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653868811560468630) (lf 8265042148516679974936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 1080976069077368908) (lf 2023635) (lf 2023635)) (node (lf 141303419347153) (lf 765699907113009166) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7969822186296669536392) (lf 878294296917508126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734143692805) (lf 8265042151815214858270) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832804045) (lf 140752454844436) (lf 14832804045) (lf 14832804045)) (node (lf 141303956283625) (lf 801730904363253796) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10847144912192639614982) (lf 1144021519950659638) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7181295691) (lf 9150539916047970631720) (lf 7181295691) (lf 7181295691)) (node (lf 15369543845) (lf 6051171642093026263048) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 1044949473497514064) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 7674611236765148987428) (lf 1335431)) (node (lf 101716168335525) (lf 8322023459) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939107644646129676) (lf 1144014369366474806) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500738601) (lf 1098966279136378888) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 900812294652502150) (lf 3359055) (lf 140753864360052) (lf 900812294652502150)) (node (lf 16308920467) (lf 6198817661073102192664) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556937) (lf 1117024657037197376) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307833233612) (lf 6567779557548658819084) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268876933) (lf 3375485) (lf 10268876933) (lf 10268876933)) (node (lf 16711622825) (lf 9150539907251877609496) (lf 16711622825) (lf 16711622825)) (node (lf 15101272277) (lf 1008922873085821012) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867109) (lf 8560054940210190172174) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1319053) (lf 1116979577059827742) (lf 1319053) (lf 1319053)) (node (lf 4899528711) (lf 9371900839435329765406) (lf 4899528711) (lf 4899528711)) (node (lf 141302345375905) (lf 17181597856) (lf 141302345375905) (lf 141302345375905)) (node (lf 14020088513050675347548) (lf 96768433061930) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 1153035864822644772) (lf 4630683653)) (node (lf 128105521160329) (lf 109964250021960) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854107422429315212) (lf 9150512902146787754038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108608430249) (lf 140749300629512) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624500363) (lf 3391835) (lf 9002947961154144174142) (lf 13624500363)) (node (lf 1098979476094877844) (lf 7822176175558769311768) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 102762974726248130400632900) (lf 8855392028460266979400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 855780695619387404) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080563207) (lf 878288798956634136) (lf 2080563207) (lf 2080563207)) (node (lf 35738356211743) (lf 7527028273677414498334) (lf 35738356211743) (lf 35738356211743)) (node (lf 679963) (lf 1144050653250683000) (lf 679963) (lf 679963)) (node (lf 8523817079) (lf 9003056021156922195982) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843072142) (lf 1080971124227833896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 819747499480105000) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 127558315540584) (lf 1892547) (lf 1892547)) (node (lf 141304358953151) (lf 129754184548460) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 1098975077511102506) (lf 2617368583)) (node (lf 164933992218636) (lf 1117005970372755534) (lf 164933992218636) (lf 164933992218636)) (node (lf 8781650092566125297862) (lf 9372062982216054931510) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150666052578913616040) (lf 8781587002582412951560) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124955787) (lf 3211625) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015777091735) (lf 900803493190172696) (lf 105015777091735) (lf 105015777091735)) (node (lf 679959) (lf 927853681746493516) (lf 679959) (lf 679959)) (node (lf 1657386792527921232) (lf 7674728317161321299980) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10330428896601853558792) (lf 1080947480969371672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926223028280) (lf 900806791725056030) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056347) (lf 1062972117002059788) (lf 2056347) (lf 2056347)) (node (lf 9372063017957968363702) (lf 792724803814735892) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2751766533) (lf 1008906383028650038) (lf 2751766533) (lf 2751766533)) (node (lf 119311039013001) (lf 9371846801737359360040) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 140753864745076) (lf 7852564549) (lf 7852564549)) (node (lf 1157564758855909600) (lf 1098979474886524984) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 2751668233) (lf 3293509) (lf 1071957878195994680) (lf 2751668233)) (node (lf 16040583335) (lf 1117015860944044099) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395977) (lf 1144026463994478656) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224444023324234301610) (lf 6051198665889813790732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 9371846792941266337816) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826967) (lf 1144026463994871884) (lf 1826967) (lf 1826967)) (node (lf 141303419314353) (lf 882793497424855054) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080595987) (lf 107212987432990) (lf 2080595987) (lf 2080595987)) (node (lf 97926681115943859833552900) (lf 9371846796239801221150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 116009886548010) (lf 778319) (lf 778319)) (node (lf 136904835801273) (lf 936838893184614436) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282290311) (lf 112163272884288) (lf 12282290311) (lf 12282290311)) (node (lf 15772262603) (lf 1008898683830009896) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 8707502788712033533960) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 140751448309840) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597579) (lf 3359007) (lf 936845490522816548) (lf 1597579)) (node (lf 97318121824393) (lf 139648916504640) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 9150485880549023481910) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500509225) (lf 792724803009429512) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2885804043) (lf 3490127) (lf 8707718987882426777656) (lf 2885804043)) (node (lf 1466533) (lf 7526983234382605828120) (lf 1466533) (lf 1466533)) (node (lf 1008921229322191048) (lf 1144050653250650176) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826572574799) (lf 7674584201973245181964) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235077) (lf 3473789) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228276267) (lf 9150593950447406153752) (lf 4228276267) (lf 4228276267)) (node (lf 15101272265) (lf 1117009264142909524) (lf 15101272265) (lf 15101272265)) (node (lf 13724936103172250681444) (lf 7674674275065304383502) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 990879889287708812) (lf 89620801880094) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 98531217785703672605851654) (lf 9371954882630858309662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005126304) (lf 1004407181514620964) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 14020088513050675347548) (lf 936842191719497770) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 1062946280223637542) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 1008918473160097827) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028331806735) (lf 8855392018564662329398) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835899593) (lf 7674674271766769500168) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5167489029) (lf 3408225) (lf 8560226106682844512324) (lf 5167489029)) (node (lf 31339772796951) (lf 756688308603781144) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470204565) (lf 8855446071655795523656) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773452495) (lf 1071953477733564428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893319) (lf 107212584779800) (lf 10268893319) (lf 10268893319)) (node (lf 8523341879) (lf 9150341752166807830558) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608356753915930) (lf 950373879711924232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 765699907515662356) (lf 8523800679) (lf 8523800679))) (node (node (lf 123705863954585) (lf 1144021519011135528) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485861384) (lf 927833887450071080) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925283) (lf 17181696176) (lf 1925283) (lf 1925283)) (node (lf 9445881521099734106334) (lf 828760198708920370) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 8707691958588081111082) (lf 10134560903)) (node (lf 16040468651) (lf 1008922875703066708) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092016033906830) (lf 954873077803057216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960491) (lf 9003056017858387312648) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706439) (lf 3342697) (lf 13892706439) (lf 13892706439)) (node (lf 105015642841255) (lf 1008889885857677336) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 9150539935839179931724) (lf 974871) (lf 974871)) (node (lf 141303419363561) (lf 8707800028486463782924) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573028832560971784) (lf 1116999920173121560) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 1008893184392560670) (lf 581699) (lf 581699)) (node (lf 6510321741) (lf 1004392886386851854) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164312) (lf 1062946279015677972) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15369314469) (lf 1080963977066709046) (lf 15369314469) (lf 15369314469)) (node (lf 7969930299079227113608) (lf 8855355982071061905448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 6272523563778688778248) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 1062953976402378814) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605869319544422404) (lf 3408201) (lf 1062953977476120638) (lf 79791760605869319544422404)) (node (lf 1071961176731369638) (lf 123153624596547) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6510223437) (lf 1117005965339246656) (lf 6510223437) (lf 6510223437)) (node (lf 8389533805) (lf 738678309214519308) (lf 8389533805) (lf 8389533805))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 8855355973274968883224) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002143725928598) (lf 9371900865823608832078) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107210014896) (lf 1071944681774759950) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 221195) (lf 918821190502735902) (lf 221195) (lf 221195)) (node (lf 117111478853765) (lf 9150503881753393463326) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827023) (lf 116010423418930) (lf 1827023) (lf 1827023)) (node (lf 9187586568371679461560) (lf 1098968479770247204) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1384489) (lf 113262784528448) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 9372026945722454507560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577798375) (lf 738678308946083848) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 1071986464424575084) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 6272640672762163413028) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 123151745310784) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162629) (lf 918834384642506806) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 828750301493657608) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370117) (lf 3342667) (lf 1062963873080770640) (lf 110511187370117)) (node (lf 16174686377) (lf 1117024659922944112) (lf 16174686377) (lf 16174686377)) (node (lf 7584096337) (lf 1117009263874179136) (lf 7584096337) (lf 7584096337)) (node (lf 110016824881924623630630988) (lf 828750301762093068) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1243039678253408274) (lf 3424633) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 12416639145) (lf 8265069170114444247064) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 1080977168588996686) (lf 5973385241) (lf 5973385241)) (node (lf 16846332147) (lf 7010501416418004992014) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579275) (lf 954870333990141982) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 9150512888952648220702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 116011631378500) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615723) (lf 828753601639153702) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 8707664933691781955620) (lf 1409359877)) (node (lf 97318121808009) (lf 1008916274136809507) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323533) (lf 8855355989767643299894) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205487591464) (lf 1153014972222357512) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403029131) (lf 3473749) (lf 1153035866164822072) (lf 10403029131)) (node (lf 1515685) (lf 9150296712871999160344) (lf 1515685) (lf 1515685)) (node (lf 696403) (lf 918844283468480584) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 6567806579146423091212) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408773) (lf 3408255) (lf 14295408773) (lf 14295408773)) (node (lf 1414197357364789274) (lf 9372026936926361485336) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 16711884953) (lf 9372026976508780085344) (lf 16711884953) (lf 16711884953)) (node (lf 16443662549) (lf 8560226076996030562318) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777367054) (lf 878301994170105896) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 9372062969021915398174) (lf 13893165191) (lf 13893165191)) (node (lf 1892581) (lf 1004407181917274154) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 140748898172970) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 1153035864956862502) (lf 11074183301)) (node (lf 876587) (lf 1117004870861127756) (lf 876587) (lf 876587)) (node (lf 100949364644900102929465358) (lf 9150593966940080570422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789159081) (lf 7674701293364533772296) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 3539297) (lf 1153049061915164752) (lf 1171471)) (node (lf 65424767508519) (lf 7600878297068635340824) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1080973870054113352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946281) (lf 7010591487311040937996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282224791) (lf 927848735823216664) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 7527091324072197799966) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827019) (lf 116010289037324) (lf 1827019) (lf 1827019)) (node (lf 16712130791) (lf 936836693356052500) (lf 16712130791) (lf 16712130791))) (node (node (lf 352291) (lf 900819991971561526) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 92367298756648) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 140750239719486) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969585) (lf 1098976176351641650) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 1153035865225297962) (lf 11208417415)) (node (lf 16040583345) (lf 116559172304980) (lf 16040583345) (lf 16040583345)) (node (lf 5436465229) (lf 1144024264971190336) (lf 5436465229) (lf 5436465229)) (node (lf 15906726091) (lf 6272532573176966791180) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435940873) (lf 3285391) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651925142) (lf 7527172385566955733016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 1008918475039309900) (lf 2023641) (lf 2023641)) (node (lf 141303419347177) (lf 7674512145478718750734) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6789122479188201341064) (lf 1144003925751349272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 7527172388865490616350) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 116009215361044) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554793) (lf 747687708834709540) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10847144912192706764834) (lf 1116999922186387510) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663051) (lf 9371873823335123632168) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 8707493781512778776584) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 1062957274937262148) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 6567806592340562624548) (lf 1597573)) (node (lf 57727112224777) (lf 131954482479168) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344237589254090412032012) (lf 1080963973643763766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642343) (lf 1044923083607834632) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900803497552822404) (lf 3457357) (lf 140753059053672) (lf 900803497552822404)) (node (lf 11289920813158002606098) (lf 136352529088632) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085573321) (lf 1117015860944044096) (lf 123709085573321) (lf 123709085573321)) (node (lf 131957302051044) (lf 1098966279404814348) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268876947) (lf 3539321) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297257) (lf 9371873814539030609944) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901705) (lf 1144027563506499662) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867123) (lf 7674593210272011567118) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269901) (lf 1080950779503992862) (lf 1269901) (lf 1269901)) (node (lf 1630279) (lf 8855392005370522796062) (lf 1630279) (lf 1630279)) (node (lf 141302345441489) (lf 129757338665068) (lf 141302345441489) (lf 141302345441489)) (node (lf 17114816755) (lf 1062940782262845478) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 8707718976887310499876) (lf 2483134469)) (node (lf 101716705222793) (lf 1080973874818842696) (lf 101716705222793) (lf 101716705222793)) (node (lf 8117504253868195217548) (lf 7822347328837284118582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404841) (lf 1044931879700856840) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3424599) (lf 1153051259327840312) (lf 11476787339)) (node (lf 1351829) (lf 756688304577249304) (lf 1351829) (lf 1351829)) (node (lf 1728659) (lf 927851482723237960) (lf 1728659) (lf 1728659)) (node (lf 132507192058063) (lf 1153014972490792972) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677910023) (lf 3539327) (lf 1677910023) (lf 1677910023)) (node (lf 4362592311) (lf 6715371534432717832222) (lf 4362592311) (lf 4362592311)) (node (lf 1007709) (lf 1117024657305698416) (lf 1007709) (lf 1007709)) (node (lf 1117027414004498644) (lf 1153035863346249742) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8191075032088930599054) (lf 954870334661230632) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 8264961092519480180776) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 122608298623038) (lf 1876131) (lf 1876131)) (node (lf 141304358985967) (lf 107763951992900) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1105927) (lf 3522871) (lf 936845490925469738) (lf 1105927)) (node (lf 7315218445) (lf 954876383787122766) (lf 7315218445) (lf 7315218445)) (node (lf 114912858300559) (lf 1080963974449463350) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855486620552901755048) (lf 1153029265873731592) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5301723143) (lf 3309923) (lf 1153055660595642472) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 9150404799263056248856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 1144024264971616328) (lf 729111) (lf 729111)) (node (lf 13577312605488510992464) (lf 1153022669072302092) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759301653) (lf 1008889885857701912) (lf 31337759301653) (lf 31337759301653)) (node (lf 175926223028280) (lf 9150404802561591132190) (lf 175926223028280) (lf 175926223028280)) (node (lf 1728667) (lf 1004407179904008204) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 140748226986004) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400995) (lf 927848737836482614) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 8265042157312772997160) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852630117) (lf 1099008066416705644) (lf 7852630117) (lf 7852630117)) (node (lf 141304291852528) (lf 936849888300892216) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 4899020807) (lf 3195205) (lf 855785096081817656) (lf 4899020807)) (node (lf 12819193999) (lf 1080987068958376032) (lf 12819193999) (lf 12819193999)) (node (lf 62128917192783) (lf 1080976068271767616) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943787) (lf 8707502790911056789516) (lf 16040943787) (lf 16040943787))) (node (node (lf 149538950201356) (lf 3441009) (lf 149538950201356) (lf 149538950201356)) (node (lf 1515577) (lf 8855337958876459368472) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 9372026965513663807564) (lf 1728663) (lf 1728663)) (node (lf 141303419347121) (lf 96767761825806) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7969822190145161576584) (lf 819744752982736926) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412128261) (lf 8855337962174994251806) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810645) (lf 116009483894820) (lf 1810645) (lf 1810645)) (node (lf 141303956283577) (lf 828752502127525924) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282306727) (lf 109962102112320) (lf 12282306727) (lf 12282306727)) (node (lf 5302214667) (lf 954855488301465640) (lf 5302214667) (lf 5302214667)) (node (lf 1892455) (lf 792711608869699592) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 1062963872007028816) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3473689) (lf 1153014974101405732) (lf 1597575)) (node (lf 92919941079177) (lf 10939760704) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 7822320307239519846454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 140748226887688) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812294652502148) (lf 3408207) (lf 8707718984583891894322) (lf 900812294652502148)) (node (lf 133602945163411) (lf 6715326495137909162008) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178579145) (lf 131949717749824) (lf 132505178579145) (lf 132505178579145)) (node (lf 131957302001868) (lf 6789140486433576091660) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1253525) (lf 3391869) (lf 1253525) (lf 1253525)) (node (lf 16711622809) (lf 954846692208443416) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 9371954912317672259668) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867093) (lf 828759097989333006) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1810593) (lf 1116982328389730334) (lf 1810593) (lf 1810593)) (node (lf 6912860231) (lf 8855446048566051340318) (lf 6912860231) (lf 6912860231)) (node (lf 9445746397716005191888) (lf 17181696160) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1711436586065756268) (lf 801734202898137130) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 1153051257985663012) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 1144024269602144328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8707854109071898083468) (lf 927841587118587958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803301) (lf 7674647250169005228040) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3490139) (lf 1153035866567475262) (lf 1155085)) (node (lf 1499191) (lf 8264898033328603856920) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 9150539933640156676168) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194319) (lf 882802293383659532) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691241495) (lf 819744752580083736) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956087) (lf 7822176178857304195102) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 116009215262728) (lf 1007691) (lf 1007691)) (node (lf 8121147495) (lf 1153055654555844622) (lf 8121147495) (lf 8121147495))) (node (node (lf 8191210140077751713934) (lf 1116999921246863400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135164195684672269221896) (lf 9371765736944066543656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 129754184122451) (lf 1892515) (lf 1892515)) (node (lf 141304358887615) (lf 130853696176238) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 140749300908074) (lf 4764852231)) (node (lf 11879669927) (lf 113262784905294) (lf 11879669927) (lf 11879669927)) (node (lf 8191291231262545068174) (lf 1144014369366966326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1925227) (lf 9002947931467330224136) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3228009) (lf 13892706443) (lf 13892706443)) (node (lf 135802505339063) (lf 918817891968090136) (lf 135802505339063) (lf 135802505339063)) (node (lf 778263) (lf 9371873843126332932172) (lf 778263) (lf 778263)) (node (lf 132507192107241) (lf 8707745985290935238668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573011789929414664) (lf 1080971123154092056) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 21475369016) (lf 918821190502973470) (lf 21475369016) (lf 21475369016)) (node (lf 9224371956932425629850) (lf 1071979316256817164) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2039929) (lf 8560036929110215540756) (lf 2039929) (lf 2039929))) (node (node (lf 6778331173) (lf 1008906378532118582) (lf 6778331173) (lf 6778331173)) (node (lf 128107132035209) (lf 7600977385056530694184) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564517) (lf 5239505895649074839560) (lf 7852564517) (lf 7852564517)) (node (lf 141303889133792) (lf 140749837697080) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 4899151881) (lf 3342661) (lf 140749837828152) (lf 4899151881)) (node (lf 16040386703) (lf 1117015865977405536) (lf 16040386703) (lf 16040386703)) (node (lf 62127843418185) (lf 954876376337989696) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 792714907673067532) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 3178869) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 7600977376260437671960) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023623) (lf 8265096221399022469198) (lf 2023623) (lf 2023623)) (node (lf 132506789224625) (lf 936836692953399310) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595979) (lf 900806791724818462) (lf 2080595979) (lf 2080595979)) (node (lf 117111747322053) (lf 7822338308443889827870) (lf 117111747322053) (lf 117111747322053)) (node (lf 1040479) (lf 122606956314666) (lf 1040479) (lf 1040479)) (node (lf 9445854497302812360920) (lf 1044925284241702948) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15503646887) (lf 113254932676643) (lf 15503646887) (lf 15503646887)) (node (lf 13758980235) (lf 9371954888128416448552) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1152999579059339272) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 1062977066146562152) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597587) (lf 3408159) (lf 1044931881579905060) (lf 1597587)) (node (lf 128104984289447) (lf 139651063988288) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886871693) (lf 900819989354315830) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487820872) (lf 7674593206973476683784) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5033287691) (lf 3539279) (lf 1153025970560024632) (lf 5033287691)) (node (lf 1466517) (lf 7600770210677578252312) (lf 1466517) (lf 1466517)) (node (lf 1080978823360118984) (lf 139646433460288) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 69826438324303) (lf 1153011673955860492) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295441557) (lf 3506557) (lf 14295441557) (lf 14295441557)) (node (lf 4228210715) (lf 1008889887736987672) (lf 4228210715) (lf 4228210715)) (node (lf 16711950553) (lf 9372062998708729348180) (lf 16711950553) (lf 16711950553)) (node (lf 13724918087124272316500) (lf 8560117990604973473806) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1302559) (lf 107212987924510) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 9150666011339979096094) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397715736690848) (lf 140752454975524) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1711436585663037532) (lf 1044928582776586282) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 8707664934791293583398) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 1008918477656555596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61028197556239) (lf 9150539923744552026166) (lf 61028197556239) (lf 61028197556239)) (node (lf 136904835899561) (lf 8560117987306438590472) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 630797) (lf 3440993) (lf 9002947964452679057476) (lf 630797)) (node (lf 65424767508531) (lf 9371702677753190219800) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406084) (lf 9150593976835685220424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114718439) (lf 1098975075497836556) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282175639) (lf 900827138058944536) (lf 12282175639) (lf 12282175639)) (node (lf 8523341855) (lf 756691607138664478) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 1004417075240370184) (lf 1827037) (lf 1827037)) (node (lf 8523800631) (lf 96767761874964) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813465) (lf 100059853537315) (lf 15100813465) (lf 15100813465)) (node (lf 128106595147973) (lf 954855485616947240) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 140752455090226) (lf 1990851) (lf 1990851)) (node (lf 9445881521099733975230) (lf 882803394237464626) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 1153022671085568042) (lf 11208302727)) (node (lf 12819243175) (lf 1008922871206674499) (lf 12819243175) (lf 12819243175)) (node (lf 1712209) (lf 1008916274136809536) (lf 1712209) (lf 1712209)) (node (lf 8255266859) (lf 1153051256106614792) (lf 8255266859) (lf 8255266859))) (node (node (lf 13892837519) (lf 3178861) (lf 13892837519) (lf 13892837519)) (node (lf 105015642742935) (lf 1080947480969347096) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 954875279510765644) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 8781587004781436207116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715094462601) (lf 89620399226904) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 1080950779504230430) (lf 614467) (lf 614467)) (node (lf 8389402717) (lf 1004396184921784334) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164280) (lf 140749300727828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15369281669) (lf 1080963973643788342) (lf 15369281669) (lf 15369281669)) (node (lf 8560226109437932765320) (lf 918826691282436136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 792710509358055432) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 1071961175657136190) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325703) (lf 3424585) (lf 1071961176730878014) (lf 92919001325703)) (node (lf 1071953479747289230) (lf 123158389555296) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 7583965261) (lf 113258019799104) (lf 7583965261) (lf 7583965261)) (node (lf 7584194637) (lf 747685508469276684) (lf 7584194637) (lf 7584194637))) (node (node (lf 46730922074131) (lf 3342709) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023593) (lf 9150503878454858579992) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 8855446074954330406990) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 1098966279539032078) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302683) (lf 918823944785068062) (lf 1302683) (lf 1302683)) (node (lf 125908377247941) (lf 918821193724297246) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089183) (lf 122607493185586) (lf 2089183) (lf 2089183)) (node (lf 9445854497302006923448) (lf 140748495519780) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 31338833174565) (lf 116559171977280) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 1116985074887098408) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 747685508200841224) (lf 15638257863) (lf 15638257863)) (node (lf 3440913) (lf 1099008062188847212) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p41860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23462bd9130908b1d1439585190ef5210e28b856f098120ce2b6837709811826180851302b510a6304860709f90efe3a887be80d3073430480688003000471642c9921a0976462881883b3176c32641d78bbe0efc32841c3839e210a000c1d71c8e079c71b87dd1c36070c2148e570bae1c1418e8e2504b6095c12e8df11c3e395402a82c90bee07b441988351222244c4148845051e000407b81d91bf607fc1548e3c8d2f178c36d868e885310a472987dd1c3634f469f824d1c4a073c8ad82511bc510a60eb8e4703ce38dc2f19145063a38921c6c1c303b1075e3ee8e1b120238941268e531c5a0e3412f8e1f0406394437582671caa17dc32e82651be2027402a824b1bc6075c0ea81e71c6e070c7268e570e0a10a42d288d110ba20ec3f481ed051a001a214c5db06b6392c21486969c9b0e343ee8e1b04be387c0ff82ab1c790e361c68e1f04be38b21c6c7dd1c362404712838d049a394a1c6c9011c4a079c71b87dd1c36070c1258e2d1bc609941338df11caa19742fb912f106620d448889131052232c1c68e570bae1c140ec80030b490e363ee8e1b038634f469f838d0bc607642ec91570852392a480c2591c59079e0f38e2c90eb178c34a41e783ce1f7470d91531bc609641258e248857199421541e7a2ba07f43ee8e1b1c8e079c72885cd120220bc45c8875053608f48a38e5304ae38941258de31cb21bbc34982a1053e0ffc2148e4c92031f7470d81c31201079e0fe829b1c7a087c70f82c122f21f7470d81c303ce07942fb805522c945768ae829b1c7a1f7470d820d1ca245d472991618dd60a228aec7dd1c3645748b08e24a2bb0a6c71e915d22f320cc48888290fba386c0e182a1053e395c6fd85d7006607628bbc6eb0bb6180410f864ca2eb1f7470d829b1c7a07fc70f91478fba386c1269146920324040ec5173856e1d6c182511f89ca139c88f51718e9245be29186490ef945763ee8e1b04ae096470f8e4703fe45728b6c35b08160dd28b5c19b014d39367268e4aa2d322e443a5167906e20a2215c41f0856155a8b2ce5504d237c28b1c41d0aad458612591531bc544de1d18020a2230d6c2598372920300cc01791371bf50e362f187dd1c36008c01b8033005e392c6fd8de306c212f41c648ff8a2e13f2034c06903f51fae02491108f031fac47f47798ef2139c3c048d79202235a8afc6d90d1d1f663ec80068fbb1f74716515d838a0b040f381e50bee015472a82711be1456e054819b031e02d412486710aad456647c891311a9455e0cd818f22ab199c34a5153832a38328a8c361071b10a41c6514f86b617542598374908702a4124481b9222210a3f7c15b0fde206a8a6c5510865452e39088fd82161f9e3f388fc80cb019427e514986c20e3289cc06909f923ee43987e391ce23ea3edc0f70e0a072443688730fb61f8c421880b11f60a3c38f82fb021120de48888328fbf1f7c41b46038b4a1fac468445386c601942298603075123de34686678cca199c2ab47dd8fba44e43ee9147063a23da8a3c2571c491f763ee82b11cad451672c86690dde1a3a428c843122221428a1c361009617b41c451418b721a3a89fc361009617b41c547dd8fba387a406c1c503cd1f9e3f3880c8fbb1f7447bc29d1c6d1f760e282af1bf60a9c71e80f70e0a0aec14788430fb621b447b87dd0ce6392c1ad85d5006a12cc38f83730eae1d6c1d58e511cb21bd432947dd854e38f415d81c50e0a0abc6fd80f7051e21143ee883503fa08a472885f503cd44f641a913b9226211289cc25f1c8d44de6f181911c1910de274877c886310dc2a08430a26b145c899c56f098521c648088708ce7072c02585ed03c102d633980b5049123363ef88cd0b4944c62b385150b311a4e34985a90d2d44be0e3805503d144b60688c7ca2571fec894c92510392ab617f82f506022ab2893c2f906062b02892c0530bea07a2726c35b006e0dd41b88e4d075a12cc6fd4e4d9cae0eb47264beb97f62fe438b8beaa2471d8c890c355120e2424431511f8af6164c2c887bd0aa2115288cd11916662dc430c8b6ea23b23cc440511b95362a9430b8aa6a233446459e86171675446630d861d173d195637986538caa169c32951178af612a428a84fca22b15ec28f87cd0b35444e2bd848b07e6115a803c17f035d353e2be90fa879b07140e181c7200d0efe1e683bf09f935366a68d4f09f943a633686c287cb43a40db8187830e00821efc3e509ca0f7a888c361097a17a41c647d58f6a1f52336c66d0cd6155a887c52502d944360c081830041442e292816e8c5322f4313c9191145168631485a10c4d442648c88bca20f0fa4207510587f61172881c1cb039a08f244ec57f09fa1eb42ab47b98afe13f43dc85568fdb1fb444e51018626047c0b644d789ba135c3d250ff8afa0e7c1f9848908ad43f62bd848f21f70e7c22d50f9873e15ec2478456a1ef15ec24a85690b2d43d60ad90f3903a249440850f18622149c0b750ef8af205e43c581a521db1e940b8c825118a24b20b3c17109d2059a059c0b3049143ae2f8865d0d4943a60a08185036d439e2ee864aa1cb022c1f050e38a260bec3b050e1866a436a86fc5730a02156c2c450dd82fe06c286dc137034543662b985751a01435e2b984870a1a163286ac55d0ae611f4869c50d0b09029e05380ab0aad) (ReplayFast.packedGroup 6 0x4ad629186430ef94ace07e819c8d5b1e443c786ad0c5646ac3bc41b78b0206da31bc57f065a18da261c5190ade12a409284c2a5630e8427e52af834214e422244c38e56130a956c13121a714342b9815b23b6434a3f7c50d0fde437a955c3f308651fbe3f788c6a553190c3bb52a780720232952c131059d12fe30e84bea54715f41cf84fca5431e843c287d30f32190c386877ca53f215c40f529d8cee10c2931c57b0ad212542cc487fa4c621fa94bc91f1123231444851e7912a247a8c4c57b23cd45761c89107076e230e8ae888a91031d1418b88198ef61dfc392862a902b15cc8c488c3117e2314484890d102a49b225fc4a900f6144c181929709ba13640ad8817103223cc4628881121a0ee43b283670e1a12fa936c513060601ec30e926c8b1315cc2c452958a164a5294dc2f90e721d8294cc7891cad493e096924ea52f12a428983030c3a4a5c3b184db1216243447988c5110220641dc815506ce03f426052978a260c0c03d861d02b60b243b15295922e1e62949c9050eb948ce1849232a52315e409681a2a51f47640ad528d81fa471a945c0fd02d54a26267881ca50f217c1a95285921221fa941d25b02b54a0640a890910c60d4293fc69904f949b6936815aa1f71adc87d522b8aee1e2c915527d8ec6240c491c9250aee248c3d251a98afe46a293dc78b0aee0cf439f87a4a343468493cc4cf099a43b28dfc677237d49ae03c926aa4ef0be493ac7390ec549c62c09270a4e7187403c836907790efe2c08347077d49c61a481b0a4df057443d50fb8b02037c87d44b7894e12da40ec57906aa217c43189251212207448381a324db13743b1526ba4b203c443f89090ffd49a61c883baa4cf05743fd52658daa241c931c90911dd49861788354a46b1d143bd518386721cd417f8579025a460c91a47e5800e22e43f251dd8af2477292fc12d02b1497603a815aa1b715e41a090daa39b0e7c8e648a989f205a244ac8c511512016435880482bb249444a415582ba133c0aa525ba3b2218a8e2c4a9238920ce2548832a4b318742878079072211b41dd5257918e4956434835691e323cc478525389d213ec3bd52518922353a927c7890e6a4902926c7270b8547562bc91d4a4970c2469e49178ec20b961728916a4930cc4923c12d06a2378c8b252458d8243f2921d17510c1490619f90ed8aee43b291fd2250ec1461e2bb9186a47b185c1dd523b87e6155a91cc8c51186435a91bc6b50fad48062b9855f0f0a480291ac81d1246068c29d87a485cb246448242e385c613ec17251efa3de1d72876d0ed034548ce08c813f2463146c0b5522f894e1c5c25c522d8a4247ae09f830923d548ae39a8333230d48a669f8352a44f44340ce52258c4e2412911c73522a5395e2b9850b0abe395a89ac4a922694886292816a90af246442b521f894e0da425a521d80720312425c9251095486e48287608d771aec90a5219a322240a90bc3911157249445584dea42b1d2c3a785c2a4270cd46fd91c2a26712a489952118a76462a907c4a90232146c261520d8e1a1d82905c57b093614742cb486990d621a2904c92b113723cc44d520780ee056a902c0771c51480e03b8de0a4031e948c98588a3ff143c30b8762a3fb018404851f58af606ec8fa45858a1212042c251fb8c02193a8fcc077000147de0538020a3eb051c1a190dca3e701dc70151f181a600828f7c4d9077547b6293877b09f647ae08b816aa3d31e148c551e78ad212642cb51e589b6055a8f1c07702ad478628484830b0d477e193828b05cd46c642f8867124a231440e88c32362068a8eed189025a231c0d1882790d6209a426c9091099476e45f91d9921220528ebc56b238d44c64929130a3ab37ec0d151d39232245c3cd51d190be219c49288c5103a230c0d185310b11473e19b9185231d34fe69f8922a39b1acc22a51a3a34620728e5c7910f1e170a8cbc4ad0f1e1c2a412c825232e0d4a8e4c4a90ada130a8e3c4a9098547161bb84bea38704dc8b251c18bb61a3a8dfc3e7086946f625484bea377231446151b9a1e605628dbc12d22c946d62bf83490c6f1ad43e14097874613f204ac0950012025a315c6370c5546ce34c86d2a363133c2c451af85160c441a28d3ca35b1834177877e8d7f1aec35f85c2a3571c9439485c2a3531ad43de51a78f121e62353c6a70d5a170a8d2c52702d546862bb91a0a347249445d51318aee44c28d0c58911762494898c81d124644c28cfc5271c9945fe2bb917ea28b141c2539144909f21ac427519da1be466e1a891999186465e4628866a32b148c321877ea32722ec8c8c9251245463e2bb873f066e1e928c6c8bb21bd462e2bb873f06821e928c4c50d0b11461e3d291859246460e492918190be0d428bfc55f1202454c48b84cd123222f42c4517d8e7e0cdc8a94115822a043c010517b873e0f8a8bcce550f3145d648c8916a2cb15e419881790345228e451915d923221f2452c9091149455e15082e6a2a715dc3c289010f4a451e48b8919124d451625c8159114624644095131834613743d25109827605aa72bc7990b12395688489168c571d142bf862b0b861e4435387bc9c9b04fc0b54e4b81a203c2723c70d0f3138b646288249c4b01ac0784e1f918623144864dfb86a2378e40e8d3f924a217a69ec13f0ea20b9a480c7850f31)) (q (ReplayFast.packedGroup 6 0x4bf6942888b25f94e1e1f9845ca70b17b48a4538389f605ba9c0c13b02dd4dfe26d8444a6e7045c9b9537d867605e495d52b7827a4ada276c4ed0aad4dee34e93798892111c26d853903414dde8c8815d0f0a1a743d184d908914dd63318690a6e70c5c0b3537180be08e29b7c3670e1a46f29b6c4f708b94dae1a381b0a6d312a42ab84c1033a011420e9210807700ec0ce536781a223829b2d23f09714d8e19f9290a6c3479c3ca535f910e189c20b84b7256702dc959535d8aee04c439f8879125a1e8a9adc3f30d6e11529acc44324121e8a9abd1d926394d5605280c4a61f12449875353893615ac28e8598a6a305fc0a3834303614d3e1c880d1263a4d3694283baa3cb4a141db43bd877a0eec25991e4a697051c3a8834705cd4c66288870d098e0d9c1de9319076d4d262a88434a68f00fc04753458ea20d1c3e25343818e06da966c17925994d0602d808ea66f1e1439a9336921304b40688908a67f1c343bd533d9136208a04bc063012d4cee3c287a2a67313743b053378d3a1e8a99ac30725854cce30683e0a66300fc01c8430a65f0fd42e1532d86864b0a995c74d05261c2a994c5370f45484605380c4a1b744a48c8921121b5244e28a89128d530fe43548454a64f1e14992c7350f454c7e25a838f263d4c8e25383e307be0e3c1b387f90c4e12d2164d309059249d2990c03b011d4c7e1b383da8b67177487385b30e5d4b5e1de88a3914612d20a1c14325ad4c2e060930aa63b208444c8908a6374c2416490e2a5e70d04979918aa633136c3ad815aa62f00e40628011011d4c5633b86d0a6271e2c988c7350f494a36386928ca4eb0bec93a530f873e115a986c0c100414c2e1fb842ea61304c417d815aa60f1cd4900530587221112981c621260322b446a52ff807e0e1a97ec71725f7185c8f752f98bc61df297bc5e30d1d24460a48910a5eb19dc37f52f3925a38b40d352f18d6e1162977c55b0e2e437c314c62909694bb645d92eba2520682974d1930b114b9e44788a6a5cb12dc31388bd0b0d4b8e29e892c8fdb1fb447a52278ad6489a91ec39124794b860a08020a5bf1cd496ec7850f494b6e2749006a39b148c32491cd07c14b661b48fe6a5af0a4407d52d58bd20e22912d22509694b4e1f98454a5a3031c1c88448a28b141c38b85630972451431384dd24354b3e2b58598a59b1e2c19d90eca59714e422252c9828203ea963c7e5115d4b162ef8388a58707bc1755295a52a1d72939c6170779478644591e124e60d9c38684c6a58307bc11f52af8fb2201a956c71721c54a5626c83b4a4e7185c3b2526ba252493e45d858ca3c34a144458617076a13643b151d187d2110a8e6c4f70ef946c61f38677086545b60f782e2a24f177c1c25125873e0f6a880c2f7255943be01d803f098124960a4891980c213f2489c5670b2d24460a1802090331f1c40c49098aea4aba440c5271101241e2af929491f311b493548f38ae64742474c57323610f962c083e491cf05e492748e38a0649ca315c7c70c55238619f90ee91bb12448e648cf8ae64782465c5d122d9232617f9126918b0824892486b8a3644020d2c579034907960e281e48b1b15cc2c6428f83920a3a0f4c1c503d107b60e281ec86e30d6c1b8437386b60dca1bac35b06e911162ba84448973129c25c44b5894e12d22c5c5730b151e962bb87a4835315e40d441a18af206820d3c579034d1e9e2bb87a68f4715dc3d147ab8aee1eaa225c575089511262ba8448888715d422144478aea111a420c86b1081216e435885a8a7b231429e4879918a21e2401c8c51005220e4628882915b244c45648b9922623e2437c91310dd202648988089057244c41548b792262382051c8f30145223e479888e907f23cc41f480191e6200226fc90909bd222e4848906910b246444248879232222a41ec91910792176492888690ab249442a47e990ba1fa245ac85d11d122ce42e88dc90ef217443b47f791721fda429c8e710a5202e473880a8b4b24442d247d992221f62458c91111c5169646485a4915f233c2d248ad9196169229ec8b70a79221e459853c910b22d429e44df915e137a43cc8b109bd1fe645684de87e322141f847e9910e0fc21cec8790739028e3fc80a2800f1fa400347e18fc2001a95fc73524831e2c0bc9240a57b17d40f5c1c503d516162b98584a57704dc0d1c57903454ae628685878ae6161a8e2c5170ada4712916c17f037204ec0d847a98aee1ea2871c73921c543862bc90e0a1f7124487d519f837e48b28b8c311233d210e2548842a29f00d48a75105861e45c2803c581200d38de2be9104870b0d841c2438b86c20e2a385c4ad0e1502ce0e780b281f712bc07d41e1839607820fdc1cd03f516762bd859c8b3715ec2cd45998af616622cbc57b0b2d131e25484c6898312a426044c5895213121fec36507f90e1e1b0838687130d841c444578afa115a2cfc57b0b3d0ea61b183a88493073c12444598afa116222ac57d08a9116e2be845a88bb15f422e47c58afe1f123dec57f0f791f062bf87c09c371f7470d41e783ce38da14cc1d1053143c609f90f0836b16040da50dd8b0243720d7c581035d06c62c081b0836716040d947bf8afe1efa3e1c57f0f85498e28e9262a32f1d2c8cb40b5839e02d287bc51d21ed4ade0108115027205a2939c47924e5) (q (ReplayFast.packedGroup 6 0x53ee2eb87050e3953e6199857f0b020cbc1988b52a9ef15ec2c094f5822e0702a79c55b27f953c62bf858129e22cc419f8bc8a9e315fc2c0833106662d02a77c4f30afe13d42c0834b04e60ba2a76c34b04be0ba20f5c05303d553862be858129c153ae0b181c0a9cf0154a7354e980aa07a2a73c5f703d1539618393f8a9c717d40f454e1814a535aa08c5012821537e26c87a497af15f42bf857b01a205e41988be717c22f5c3c5855d234153760f494db8c465366459883aa9af016c0704db59b6a36aaa6ac5210b35534e293877e9b6b36d41068d9a8127148c2938092a4d70344238926b034953461c8846908891abe35783a508a9533e1e885df007e0e2aa66c1bf26a54b9e28192e6a997176c2f18776a99314242348586a9471424a5154c78a121632a62cad5238a2b5aa61c4cb09b6161c8d181a2a983143c30b93b4a97f18fc3be54bd807e177c1e883889d4f04642604e1d81a223e270cce19041e080c70e4e199d4e3862a5dcf6d1f0a080c7e154b994ee185c51554b7802a005c90a4e798bce0782017c033006e00bc73c544194de28ac2358a50a0b3201446350278a025102807c48b0b2d402618e8fa68cdf02d433780b30aad3b0e1268f4a9d4f08248044e959d4e3a54126824b1d853a56813824f1d293a9e82c900f04a23a9aa5ac5670a2a166aa59c5fd0ea952c62858588a95f14b42c354ad89ce46d2a55c55d0b0d52a6286848300ee16348ed9308a6034c0431154a7808e012c26054538ade46f2a13c1370e72142c1a09453284e1622a52c78928e54a3644591d925190b360e281c90599528e2af8586a943208c44d88210af203441c884df0a661112a4fc51302b1527628982c8a51b144c94690e2a93714dc221528da51a05628f8c837100d048e0a0949321ba05fc0d98123028a47c2a4cc6b50f861f04273874f0a8613048e385e92395525e25184a11067145c4194041808201142604187828206d40d98145030d525690a87c2a92715bc86e814102fe13a40a281b3033a1304052804500411aee3df86bb0f8151be241946ea9231e5405f93b6a91f14342c4548d871a188ca45c8b310615076a0e8622a9131e2ca215487903e4df2a06c4e909f20f8295dd40d2575521639f9200a5934a7c1934185830a4b22a41c76105ca1e7a0a0c14121b952061f48446a8ff15443e052e1828a4b82a3ec5050a1e2baa43cc8790ec551ee27387bea42f15d490b523f8e2e48faa28c56928a151e633d87890f3551de28e849b0b3d48fe91f84b4a85350a40d452e78ac20da497354758a7a247a138c24904e21e443e254738d0a1e6aa38c7390e6a315aa35c50b28d546e609691b9252151be03b90d2a8db14bc2c4546b8a0a144c58843d38ac212e21e1c3d3078613f22ffc5ff0bfa13f2a34cb150a1a344aa33c8870825519639f9443a886161aa31c13102b151861b484b6a8bf479c48050b18d0a0da4858545da376161a70fc7611c3e161aa2dc7350e72312aa2cc513111647643b184dd02b1515e03b8e14a8ab124c2ce54538a6214bc876484f909e24ba9b2c5050e2e158c9b2545189321672a27c51d0b3551361b48fd8a897438c90cd21924f55126243858aa88f0cd409b88f306a1210e045830d027e442a1bec37d0246210aa22c0951bd1510e49188baa883468ca08543f8e2e1d82a1ec5230c860f6a356c7450f7e1ab43e1543b86f21a2c2165439a2ea207aa1bc00b011d4bae06892eaa86b45d43cc543390ee001a1f8c8cd07e150c630686d4a85f180c0368006a85b4c04312542b8ea2507aa14d33d08914976181925ca84f436c45d54258d6e508e2468458a54f017c953542186ca155aa0fc6b50f8550764598006a83701e40785419a82a12d2a0bc0b7282b0d9c2175413918e201407854118ab6161aa07c6b308a950368d190dea8171c5c98d54098efe1efc3e18729280f17ec8e5540589f606da164c0770c2e0b22a01d1cb0f79500686f93ff867605e445d912925754ff60bc833f0f1646829fdc7350ec14fe60f78238a7ef18d432085c2a583192496053f580ea0c0c86953f3915e45a41b853f18c820de41ed53b3873e4eca9f7c07527d60c0c48693ed84ba056a0edc1db00994fae18186190ec94fa606881a0a6c705e49b1442b87ea15c4217842d031210aa9f3c07522014f9684284b31ebd4f8e32287788d7b1af435c85c2a7c31ef43df8699065a4f5422453df875213f2966c13725994f7648a8794a7b7034498252e7896a4b9c20b53d9a2ea1fe29ebc78910b94f5644f8827034921e643c890ca7a71cfc26f8928a6ff4dfc0d053d18bd20e129e7c32d2585216e193885b12414f363e49234a797209c48753c9818206729e3d1bb0b114f161898166a78704f404853c191161d829dfc1ef04794ef61cf8454a77701fc09e8168a77315b48e484c10e1a0d9c94a53b78a6e104a9dac88b250a4a529d9c6c11c6d4ec61f4885ca75f139c27d8168a75b01141c353ab89f605aa9d4c55308654e9e06881a4a74b0e448e843198a4e191418c877ea5cb156c280847506d24b929d1c38b0bca10ca9d0c1b7273f034c06c8020a73b1d6c7e9539b8c3a49da9ccc48d07e64bc29cbc0790c3a47ba9cac7c727271d143bf539191a6188240cc74510314e3e3a287bca71b1cfc96e47e98fd2001a9c5c63f0b854e2606391b308b9) (ReplayFast.packedGroup 6 0x15e43c4916502f2135442e49178e6a245c48051098372442290cc3610ade468e09284c0a32712ac1b185270e8a13f28abc50d0a0e2982868d0d1149619fc5455151a8ba247a872c51928a54346342867d148940ee08b9170a04f19ec38b90d09b4715bc6d14f338a2a159c8de4ea78e2e433a73cc3611b4538663c985569bab140c2878a649ab71c5c6ad4dd38e6a52226e8c61710fd373e11381e09b971a740688f329b93257430b893e9b8b52e45374dbf8ab6510a6dec36106c614941f04db9a81a442a6dac1791b670cfc3d28daf89ba068a6d5c07521a536a6292836106c6191c8724da78afe12ac1b18d6d8ea235b26d2c33f274d368e28d8ea69b430d941b1940e9b3f3864717901f040240ea6cec36106c650f26cdc2290a9536160bc8d649b0715bc2604d738a4e12ac1b187491adb04fc27e4d65a04e068a6b1c14705d535865268a3706d229aa43fc46b24d221fc36a445787f6115a6afc7c7271d35769ba868d0cca1ef26adc56326c212e225ec56709810c9625e838a86470c9429d83229ab318cc9c545fb8bf619ac2e1479f8a3e1f243a2940927991e5e3cb852f0f3d355e33e86d09aa315aca6a4d4da32649ea6a5c60d29c935168d181a48d63144c90c92748d571ac435585c29a8707bc1744d41978a2efc38b8bc6918b034464044f3808613ca0e2c1c5118934e607b80270e0a452a5ebc1c5005217344628547a2ce0e3229fc1cf049216ec01044f58aba4ff2279c5eb03c113c62f081e085bb13d4278857f0b0214fc27184f317ae0a74150829f238e06546c2834b05ba0adc6b48d711ae600cc2a3838d105220dc0f2805300aa34e4a708d5a8a8f17142ec85d70ba6372c6e7804522a113ce27a854709e213cc271819529fe2f5c14e82a10ef6546ca888da105ba36ba5ebc54709e2065427a8d851a9635ea2a5c5e10086078227ac54709e213cc27a832d29f20bac17381ef053e53c45eb854b05fa06546c14bd789ea138c0ca816a8a8f14fc27182ef05520aac8e3854706620ccc2bf857b0b022e745ca925721bd152e198857f0b020ccc55545478a8e13c40ca8d848a8f15fc2bd858106960c2c2a387d11b79151e2c0857f06960b4c1858547056e0aac154829b04ca099ca8a8d6d1b7e37546d18d651ba603dc38280550bee0a3c89e81ec8a8f0a9c2a38d9f1ba209346de82591b51151e2bf857b0fa113c62a384f11ac235042788bd70a8e13cc27a854b1b5e36f4a938d431b7209446cd829d2a49350e279857f0af6138c3e887d30dce1df26a0c4f11a91152e6a0829d29dd13c62a384f109e613d4271854b1a8609941308d4d2a0a53e22a5c54b17ae15f42bd84f50b02138c6a281c129ee0994130825b02da541402d94f901c2369c005824b049e36746e282271cf135165eb854709e613d46a28d631aca53e48ab951a9a8b355c6a88d5c97af151c6a282a717ae358c6ae8d4329f2092c6b08d5f04ae54125ebcd45054e3564a82826d04c22f5a6acc2a71a8a13c427984f509c653e46a68d9d0496369c12d8dae9a8b0a9c2a38d411a8a09946ae4d458a8e35046a28d431aaf092c12c8d5e9a8b151c1328d419a92366c1258d6104de36922a3c57f0af6151c6a087d10fa60c2c27884f30afe13d42c084e3069653e46a682a71b3a36bc37782511b8935066ac85470a9636f46a28d41004a355c15382a905360aac6cf8d6d1b7e375438280f70bae36ac15b82d3051e368c40d820110520e326d5c57f0b020d2a6abcdc91ab20a9c6cf94f92a0a092c12b8da89a8b15ec2c094ea8a8f151c6de85471a8a354412c951f1ab1354614e8d4a97af35246cd824b1b49151e6a28d511aae36ac279857f0af613d42c084e306961f443e9877d05420ac41748db5039a09d413581f70a8e2f5a33ac1792521151e2a485470a7e53b437686751b6610d2a76c5470a7e10cc21786891b670d848d54dab89e615fc2bd858109c61f443be82b129ca0d2a6abcd570afe15ec3e886450fa5355e2bf857b0fa6151c379853f0dce10cc2a58d450b0215fc6a88d57032635541a5857b0fa21db46d58da117af16045eb8d49017e2cd26aac5e11aa9355e27a84e31aae064c0b64d578af616040e04d55845a00f40f04d538446540a6a8cd452a360a846a5c4f30afe13d42c094ec9a8b36cc6a48d591a9615fc2bd87d10fa6545ca8a951b0eae1b1437186f51aa235541588d571aa635142f88659087a173410686210d4a22c44694db3aa4236f4a9095232a4e13cc2bf857b09c61f443e9877d0de603946d9552789e613d4150952585ce53e2a91cdaf2a4313cc27a95212a2a546c15082b105ce53e46e282511b3954866e484f309ea53e4a8282e704ae0a74a8fcd9f049636a2a8ec5b10d21152e2a5853f033a0aa41598d971af6546e279857f0af6138c3e887d30dea1df2a8cc2330dee0a22a8bc57f0af61be43e955158afe15ec37787d2aa2718140fd54ff8af615fca7f55118afe16041a58dae83f316d40fc8020aa1f18040fd550d80be016c13f550b8afe160450f833f12e9541e0688d5aa9f315fc2c094f92a0e0cf4a84c33b16c9541ea7c857f0b022d0c19f8c14aa0b13cc27a82ed05360baa6d5c2dd05a60ad26d0cdab1b3607fc6d055038c02540602f81faa9ff1f446cb4661887a43aa32fc65f0cc251d43ce52cd8e7e4b32a7ed16729cd)))) (q (q (ReplayFast.packedGroup 6 0x2c641b48af4ab8b57047e955c38b5216e4397558f8e72563aae0cf4b02a63842adfc1430ea2244401081f505d556f62f48045229156ee09693e8ab73159420b92970f2956de3a887c2a7bb1e249eb93dcab6b1a4c80055b389c6155a054c57f016a02a42ab8791049156c62f185e5098d56be3a887c50f2254ac0f781c304f94f5e2bc93d6ab5b14142878cb2ab57118ca5555a9a8d648bc5885547aa8e1d82ad3c0a9018956962b79571a26a55c2ad1c3a708b9352e6a5875cab4315bc2ab559fa2ea51ca6e9c3e71ba5567639a956aab3715f41cf88feab3311e41c8955aab2f312ca2d9240ab131e14ac492deab2b1594a52559381ae116c06e8020ab1715bc263435d894e0f4c25a88ab01ee0dbc02c85f9020620241ae5589ab16249a9b8d371048155f603b8c1ea7f7222c9fd5579912a12d2abbc3a10c151a9e353941ea6e34dc404741438302050aabac33f2625546e38b957ca41b0bbc90650d38d0a02fc2094dd38922546a314d57721a6323408b922d0aba11f46e98c0f0e72142c2c388bf111606e464b95890ec24a6c1778bc32212541428d8c610c5232129aac03926a9434e56f8c8d2aea318403b90d3190a04942ae8c610a1611d42c388bf23b24a1445e807721a632142b793192922325a869c50b0aba11d42c388bf23b24a143148369077a0edc3ad84db21a555d6646855d0a16162445e86272aea03f40928c85245e325aabacc8d0a1655e464291350e1a55d2ac8c19d014a25c2abad575192d55e6abc8c969ba7142c19683471ba63262abcc7172af23232abac55d2ae9563e39a8c50aafb1e14abe558d93ba27840105577aaee325aac3c1a12b0b031c22e5577ab0a3234285855d16be0ffc3ab87d72b12561c607813f2aee318423a86290b0e321445f8da30ade146c08c953506ce43bc9da816d0c3a0c345e15577aaee3264ac487850a1615742c488bd2b1745d4abe55778a4a04fc5078a0d0afe1d440bc95770952368ca8188ff254617a41c783a118f6472c23180d127c155deabb8c84ab131c5cac4851b1909562638687172a063212ac3cc8d0aba2d7c646850b27fe1622ac2cadf192e32342ae90d5117a45d4a52558380be0242201d1750c4e15942828717096a100ca8f462988ea0da43148586aaff155c336957eab031a143cb557f8d820ff2abbc5650a16162425392ef0e2e55daabec6850f2955ee0fb91caaaf3159428595758b1255d445e5577917a45d445d85790aca05e43c4885d0807100c3ca557588fa5242ab9c717292345d444385650d0a5242ab8d143098d55be386956d8a36540a8edd1db291d55ae0969240aad30d3cab3d2430f2d51e62b294792acb490c1a9517b8a3a123c8bd509b9f96165484d528982f20cc4944955caab70fa406881a1267a1112932d2650ec5424eaad9092aac741c47d55561a8d2557e9218356aabb05e419891d4aab73ed42ca9086aaaf555c7e953b78a5e4edaaacc753074a445aa33c73512470ce41aa91d510be14ec491507786aa475443085310a72519a838d0710b2a41da879c331025a19d48798608aaaf42bc2ca90a4aaab44a48c881a50a764c428d1c56b0a2a468aaa9c51306021d8aaa8c67f21f243f41f3869908265524a9c554f82f255361989374aa9711fc05f867f082e1b54aa4c89111e9551e1728794aa8b073c91380a90041550e35a8345050550c6a18823caa831ce439a8c14aa0b045ca82553f90ba23aaa9ec0d116b554ee1b184ab09f954e633f86d0aa3b07642ed951caa6f54dc84786e9212554de37986ed211954d66d1851b25aa540a95bc4e9256d54ce12c825705d5415627084ef02d1408e8119091049a415283acebf096639da78bd0711e2e10f483a55318b5216c4328552f827203eaa96c4e109de05aa9d5c4e7275507e60fc81faaa57150c2aa819caa5307440e682e891531394454548986625222a88c56f0a365442a93c05b00720242a92c1171b4615bc28d95030bd20e2487795238556059a90ec183022e0c4c90e8166aa4306040e882990b7e4432a8fc4a70ac22212451c8a307691d7e3af84cd0ec9546e35b93bca9031a743d49209290148962b085050c2e0da49128764a7af05e49eb4d5b8a0a356a961c3450ea204fc18692c292e303140ce40d781ae38da4b7c96f12e20082a8bc99d133e0082a8ac13d010205a2a88cda30232540c2f4819d00820e22a82c08b2789540e08c9132a9ff045c189816aa9f30ccca7c51538e6a0ce48a954f98e6a158438b9152a9ef14742478598a9e31c34a75c56b29d553be2b2871706d2469c8f384b4a9db13942cc54eb8a2a04948e354e18ac25182a5cc5b7039a073c2de86c304f95226197833316a551f61b38f32a8d31594a3c4271815e09c292ec51324b94c6e289931aa7d7144c9f552f3826e4bca440c7c71101456e0e7915a83f307340fc5309a8d651a2977c50125dd49d62899274873b144c984435d86ba0e728c9c57f23250c962f48324a87b1e148c752a7843a4a9a807c569201d5026289947ca61715c498553cd8a3e4f329b5c14726d523762bf88dc919700c446544bd8a2a12f26a8c1bf1aa14e9e3c5833326214e2e34e949b0f4d36d63c2833923412166193885910ae38b44938db4a6eb20940d247c18b0a1204460874b91e21b52353c74f0e96472c35387c091ff12a447f5361a252) (q (ReplayFast.packedGroup 6 0x11fc6e988ed0da94f6e23384448a7b0fac29e8ae2a57f11e41f493da9ba7221c05f8685292255cc208870d28fa2b6a29ec3eb0aca15ac2bc81790f1258fcb188ae50e6a0cfc96f92bf11c224b426a80d10a7a374c56c563f87d658eeb1d8ad4ac7b1cd4470563b88f20fac05f86852b2a247c448841106ce0da48d18adaac73185c93a56378a2a475aaacc3f92ab2170aab3c6852ace0d5a89bc363226d566607788051125564e3fd80f08593144c1648c0aaaf3145402095deaaa302fc771554b832a3b8a9b7c5612bdd1d9644592850eca4dbc1da43ebac020faaa2ac751068a1f1288fc6170da927ee3a88345283d27de40080f08fff0e7cac9441583de0c1c11b44058f96507a1f5c12d0ad60fac0bc92bf193e10146448561082a3194b188c970ffe31fc1f480d10342207c443881388fe02fc33f84128fff04b495f8c9f080a15ac0bc8c89082a3194b188c970ac211fc05f9551018e0684309d12b01dd10562b0812d0ad656641b48c7f107e325c30b954a880b04b495f8c9f02f2285c50d85130ad612a4a7591a30a2a049438683672796304c3a8840506fa58c4b198c9718fe11fc1f480d12ab606841c784d9103e20844119117110e222c44d880102921d74223860d0d321b1c20880f1068a02dc03587c3244e16541f144058e1a0d9c09692bf193e05e4632807708f2566463f883f192e53043ff8401817e03ca1f5c56b082a55e4200856b2c621594096851302f21e2487c911f094e1c5c201881f0ffa068406380c9019a0fac9228c7b0cf611fc6ad93dd0f2a054c48f8895096a101407943eb8806204c4828717094e15940968513228a056c3af876101fe0404035860d0e6e1ccc8bd8c7b13ee27ec33d8613000e4f741f58602a23f04b42b2878902f243e463b911f103e50ae8ba9594a23f05e409681a1018e491241fc7cb0d66124ca2a911f0b2d1006aca891f100620fc05f84010e2e31748f7c07708f203ca200c0bf060605e40969595122a44a40d080c70cea0cb49be891b1116247c44a880311061a143c485650a2650ac8f784a71ab612d49eb8153080203ca8f7cc5d190a01dc8f7542b8f9658dc25a836928563012b1bcbbf181656e60f782872a8520fe0bc812d2b2a245489481a1018e19d4196937d123a20fc48f825d0d0a1e242b2851302b643e405f925d00ee316c1298c0517721b0412181ef050955e6abc87890a3a1594096875702f24afc87c8c8b1902100c247881f0b2e06843e780c70d6e43f2abcc565025a144c95f95951916319c48f871706d255e220ad4eb082a468a87cc5792c6d10561b3870d0a2a15acb1c868506ce1c3428a8565025a15ac0bc87892b2a245448f912911220684063963b2c6202fc06895b9082a11fc1f390f918f558ee34283670e1a02fcadc845f08fe11e42cb87cb18c158e63428565025a1d5c3c48795017e245448f95b92252224422f847908ce10542cb853907ce1f3c94881a1018e0cfc633930f190158de1f480d108ce556c0d084d1110a207ab1ac3e927b958ce3a8856b0af64a8c1cf848f029224442cb910d07f6155c3d78454ac631f2c905562f86ce1c34799562d8c8e1bfa0f9c751068a1f0a0bbc0e7034105d60f982e880af015c0ba81772c571f844058102ac531ce417a8760ac4f2b2cb12c2f52425192e2ed864aac471864944561f85ea583609b91d4ab3f567c56e96032c3e2c7c0bc87892b2a2454490885510d20c9c145960d1596588617a834eac1b0d141a782ef05fe5834171561fab3e2b7459093a7124e45d4aca8b1eac3b0fa4a8f5077817e19fc23f9076ac370494b09559fac02567ab0cc7170f3158462b29610ac2f218429d91d2ac230d44b0891d4ab3f3244acf82fb181a0c0c5e082ef033e1d5c0f788e719260d1417181c1068a0ffc14f95af0d0a1f5cada5615ac0e4b7c64956138e5a44caacfcc910aca1e24b0986752b3e207a91bc7bf246e1f12b09cc9111ce324c3c481790aca04b42898685294a245448f891b2252097444581a102b2056c06380fd2c260f9c1f48c790d82117403b839f18bd584e44881790af214f425384d32c0a1d843b1856f0e1a44d42638c5f06ce0ecc206561190c214ecacf560f8fca20e2971c78b25c64e9ab06c1ef156d582e8b48372ac13226c453560786620cfc64955af850e1ad4ad756058662320ab01c33115b958061809248abff10a40fd55fd8b5a16d432655fb8b6a16fc3aa953a9c3316fc2dd83651c3157e62d685b50c9557de2d785b7039a072c3258238abeb14dc20755f3844e13caaf8c1390041100e2bc81790f12100a55ac079156957be30b83692a954e261b484770c2e14142bc81790f164c444938929125624b4a8f928511e238b41f383b5071e136c9c481a8abdb012c9c255eb870e0e148a1803f0bbe0902af4c0771c2d579e04a8e16abcb19fc36a43a7874e0082195c3d70ca507260e381c90655578e2d485ab0f2557869b880830481577e28a91d725aa12f2aeec3cb21de0e22aedc67f017e3aea20bc66904911046208852d082d4f2e87193cb26f9439e12082370c02439aaecc74b12394b161e492c4abaf117caab55d583ea0bb2917c505245d113e2278556a3df143c30b847723dd2f3603b80751799574e27384e905cd57463838792ab9f034422255cd80b60232ae5c855064d572633d8ffeab8f) (ReplayFast.packedGroup 6 0xe340f281071eae3d441148f54a86b28a423c93c107fe14f48a9813f05de289c453875b2b5a025c94dc36919671cd49d392411252136cb294a2987fe14f48a9813f27820bbc5138097196653e46604a27823259ea453c0972c0e454c29e814d2b5a0dbc1e996571a290f4e23c87350ac20da425a88a1114e4a6c89491912aaa447407187a5076e14ec26d81a286df56b439a8a27145232cc9d388e12482158449380cd019204cc31384b507a60dbcb1552b18a1e598294dc8a1114e464444795f50f49454e04b853d22a650d49e09472a2a714f429291530e1a540c958853d0a4a454c3869503012e4f0417f929aa78348ac04b5153812e14f48a99435278251ce9098c4aa86b0bbc17f82f5175e022cacb81170252443a8a9c0970a7a454c69685652cbe045c17f966f17ed454e04b853d27820bfc08b966f22a62fd29d9d55d09ba5982958cd2d0e2e345a94dc0970a7a045cb378be92cb22fd23a9c753256147a606883e92ccd227e17f82f5175d115e33f835d8e72186417c9264817704dc39c85610a0a15e494d82f912062414894884b0c4e06a416782cb01a20d7204bcc910a7a02ec22b8c0d23d2025c6418403290d025e29295030e4e1c3408b961306fa12a42bf81370aca282450281790f124df487c881f104631e48ba889b073e1af43ca867b191a237424883f907f6116c90a80972be2227a8f4c457181a32442b28c9323d2249c8ba93b32a36320a9d9cc9108ae303464983410a7a02ec29285652a061c34ac444578a7a02ec64885651412281409f811702860c24b37910f1782021c040802108ae1e244528c830a0a1c5c201881f120a4ecc26e87610eba08343c48565017e1a14a398255108224829d9c17921f2068463c80c72765229608b96751b45115e29e80bb19220ffc649873508ae320cb0a8403124d115e08b813f0612443c04381431412281404080210a4a368c2b796132bba0f0447080c701a2115c63c489f895223fc951838f113e31e205dcc910aca281c501853d029a15e462f850f08f222946068739026e50d464184a706d21c5c05d84b5252a31e44508617232222ac64691e9071e324c3599585a25204dc0bc833b27ae06a41f39584a86b303428d95030e1a1e249be9435103d229629e811718be11e4648856507fe04fc18488a517821874b3d8c8306d21c5c94a567b8ade146ca9a90ef02d9229629e8c5f0a1e32442b283ff2cf2320c1b48717096a229448d9595192159e62b7851b023254d4877830cacef186417f9288aceb15fc09f8751061223fc1e0910ea9df17941c252958a1e4a52186c13f061a05b25e7d5ad17d22f3ca778bf4ace71ce4a415671ab023122b37c13f01160c34887564986963f82acfd17528c31594a3952458a1e34b4a778d16a24704fc184816c8a7b14f4acf5077866a448a1dac50f0ac20da425a875b0769374e0688b08913f0fa406893da817b1cd49b340bb8ac21414253846707d215e41c88369257e225c44c88870c4e137c2079461026604d405e80bb2c5514f61f5853d2c92227c5928dd320ee2c5c2b09245161a0fa4068959988fe02fcacc8812a48b491417a8ad126de2bcc24786c128aa15449de5245a512556430b80c7248a2bca83bc53d07d6592483b966d961a59a6068954eaab305e41988dfb034941de28a84a91ba60facb24889f164a11fc29e895f12c641dc17a8ad129d6468caac837d2c65556619883670e1a2c945799389a982218c1a950778a2a12a46e9853d07d6592444f8b2512be258c9c4837d2c662b4419a813720ed4e2629e83eb2c92227c5928af325c7185c9444dd38a7a0facb24889f164a11fc2b58757165a1f3c39a833925c62c346e99389290314742478596a7132c5c39a92e3161a4e245794dd39226123c6e952e388fe0344a404dd3a3460d9ca75870d15e6530449493a6913f14f4b2483eb0ad6227c17a8ad11ba62cb441f9631161a2bcc0bc833101a24f5495f4dd38e6a374caac8b170ac2129c24987350af205e447092e3018e0f9c9784dd38e6a374caacd3671619374ea7587270a2a0494b09849312be258c92088e10252031caac86ab08b1227e29e964907d615acb348b2d107e58c45868af307d2119c95f88971132227c443888b104e374c58b856106d202fc2074dd395e6143ca75870d1ba61d82b34c53d2c920fac19c96692cda2c34068966eacdb0ce435b966d15e659c487e566d962e0ce4249856108f20da4b369671818e59beaaa9180acdb1adc19c845907ce02fc207966b86aa21a444956698a7a53ac38693c18e6a4e9c9208929099e4f02b33c1a7267a4f6ab32c751068a101294ac4b5114e189c88e89052529598e30c875eacc344843b0565f8662469cb2ed24306a1596e2339106acb31c5c8a9c56522a5595e2b2964dac9a469ab2ac33925bd594e94283b4aca303441f485650af205e41988789034a43e440f84d51109593e4459338ac9b0cc4ab2564b8e1a469aa3cc33128f15926b21853cac8f1b5447691750f2d590e3429642ac8b090c19456438f120cc42b29641aaca1e6ab1dc86906a551f648d888b122a44a43ae8dd389ba459229ed63b07d62b8c29e8dd315bd3896a1c937c9ba711fc1f580bf1ba651f43fe88ed0c1a355c34c8e2515b203440774e25a1fa45ec0638e24ac7f13740d0563b87d658ec571547d8cf6))) (q (ReplayFast.packedGroup 6 0x531e206962f0f29529ea53804c907f20940d147bd907e1acc24985410a86115427b87bca74b11849d254878d7e5152a3ec1ef0ea20d141755473a9822ba2a23c50b22a550d6211819ca8330ddc6d153c189321f3a9dbc915123e4f5c9d9c89507ce506299cc4eb0aad21e628786170722129c43c4ca3a2421d7a5eec563234d2f2e5e58ca30c3a2f725e5c6190c2e2f2a971c3451fc14b663c495650f314ac62b4848b29da4b4a94dd47d0f314a2e0689374a4ab04a4945524589161662912c37f1e65486e43391bb23cb120ca6351d7a3ca22fa479c35d06a23104479956d025a2b42514c35110c628a447951538abe162270fc50b1c3d41de35a94548fdb1b4c3f68448921f49544874f578f9651427aac473090a2ba27a8caef08da2c226dbc4cf267133fe34280bf276e51821e9c58307a532ce2b2879b0a6e10325f0c8f1123928a6267964e8ecb185c287888b0eca13648ff4a2788ee0daa453c2f506022b4240ec33106a114f60bc833124d5115e17f835487f70cb41aa435d8a1602ee17a9446812f14f404b80bb0a4204640df83ff1b4615ac2cc91d70bd25774a9140bb81760f4c29e8097037e15ac0bc919f18160cec09b87390a4216646a883ff0eae15e4644845718ba143c40e87cf190a19ec6428c5d0a1e467c605811713fe2804290856b037e166422f8d510af6127c1ae8bbf062653fc9dd952d02ce13e409c80850042489c1fd9211014a1ebc22e481d88be067c2498c772a7a52840d44457837e15ac64487890aca14842cc845f07fe4d4ca8294f7190a2efc63b867b0c320fa434982891b6e54fc36a43d38a7a025c290856b037e16641ff811707a6368c8eb95250796548a1e9c53d012e06fc2b5919f017614842cc8d51103a0f4c17a947918810f4e29e8097037e3544290856b0b3202ec8cf83d3103a229c09b83350a7a025c8cf80bb2c22115a453d2e3182d207645382f5187a124c40e48a7914e484c61e48a7833e1f2c24986f90696207419a8fac87a714f404b81bf0ad6467c05d94f7103a0bd405d80970a7a467c0df856b29ee20749a99505026e0cd405d961107a520766209651185d128630b873924c9115e65c8c410a1e185c39c907687a72fbcb118d1886df0bbc8ea40bb8a7a025c290856b037e16646a8875701760dbc8cf87cf2a82124c1e9833f0af205e43c587a5124e100ca8f83e918fd0f4e64f87170936124c6338c8106d24afcb0484a086df02ec04b853d233e06fc2b5819f069614842cc8d510eae1f3c19886f91f5903361b484a08193303c17c8bc28177025c29e8d510f96158428285210ad606fc2cc845f019a032405d8717192e304c1b795ef18c90dbea828457178d02ee06480cd012e14f46a887cb0ac2129c290856b037e166422f857b07fe02ec177811702d6059ca9684f9027a0dbc40e867b06d60f4c17c88a7093e2ee44f789f10f124f74042879507ce443448a85570f5e5612453c1bf0ad61584253950529ee58d45de481d981e0be45e19505017e1a149738c6086df325c609836b05f20dbc63243d38ac2129c60293dd29ee0fa4604436b8ac20da430b92948177032406680970a7a35443e585610a0a129c290856b037e166405d83d3244a19ec1b543d38a0a303c39c8403243502ee29e8097037e03240668d510f96053464b8c13244a0cec0bc8c6501760dbea828bc686d71e249ee954707d21ce4604848f1809033629e8097019a0bfc8cf82f505de35443e58521037e045c0b3816b02520dac8b28403103d0dae25883ff189e2ed4a8280850d260e1c60f867f25b1033604b853d1aa21f2c29081bf01920f4c38b80cd2512557430c8129026e53fc5da40cda426313a064c097233e14f204bc0c90a7a0dbc386956d012e590c68a40c986de025c38b881d05ea312429e809701920dbc40e82ff019a1c34ab6836a903b0dbc38b8097103a484c624481d86de1c5c29e80cd0192025c660870d2ada56b49618bf502f20cc430e881c86df033404b836f0e720bd419a92b12ace33021b7c09706de595c624436f819a0ffc29e813f114e0bbc51380c9012e0bfc1b5d2c3179d033604b853d019a0dbc17a836b06de0bbc29e809705fe033417a8baf0116045c887812922ca207c8ba9670894314142b084b486df033404b853d114e484c1b5c70d2ada30ec38b8c48819b14f40648097019a0bbc17f8751027e149408b966f06620d14175836f06d651521b7c54d25462fd4b288be086d70ffc1b586b50d82098c2509078819b032429e88a70e1a55b4066836f0e2e045cb378bf4819b14f4453870d2ada032404b8a292ab24a2406380d10c3233dc06692511a2128a604b88a7019214f438b8525027e0cc4aac80d106121d441a28dc12546340a453c09707a70f4c267955c87a70cc49d9436fa5862fa21b5c46708fe033635a86c119fd032604b80c9019a589462540cda2a614f41ff813f019a0c2451340cda2a603249228cc28193454c04b853d01920334386956d2b5a0dac23c93c105ea1d6c94d8c3a86d74b3460c40cd81921cd4b039153012e14f40a683ff019a4f041778a2702524902066d5ad259a0dbc1e98c3a81931cd48a980970a7a05341ff82b7027e4f0417782ff144e56b4453875b145211e4a1a8a5b14be2fa447092411966045c06680c9026617541b587e50fb207bc4178839100e) (q (ReplayFast.packedGroup 6 0x489a514c5050ac61c5cb1482e5234d252e287939a922315c408b831302ce046c03f910d033a54bc98648f38ac62c42453c12d026e2b420f2c0290719015e02b8339026b48a49d34133a8da4c4202bc05702f207940998c5705ea23ca099c133026a1484453833106a6217c8949165025253fa453c1e500ae229c17f82f51769229e0f281790266015c94488f3176a186430e8c4f183e1f2ca3b413583ca04d2202d3a3085d0796099805703ca0c04202919f16591016099919f03ca0c0417f82ef00ae2af43a8833102f20d140f782eb025220fa0f2c13300ae07948cf938883cb0cc40f283310266015c944955d025a1d441a28fcb080a0c1c453411b810a046c0b348f3866a5832453cb250c322af2421c2311fb504ce02b813310865894624484380ae04cc696884305fe0c045fa92c3163d210e02b81331a5a0cc49248b1f03cb0c2494c41338eae04cc4a58135066205e4285805703ca0bbc17f82f5176a27a44f59505022e307c0b3806b00fe0214886926b090630dc2c688bb117e44a49429165034a04a426d80c729fe0eec27286170d82116c22e8c4f1c6e12342a0897083cb015c19881790a160d4451488e90e1a156c479413580ae229c1988dfb066205e4870867515a104ce28580570eae0adc5e79233061224443e88d211fae437c17f88bb117e300c89492851086333c8b284db026604d40f78f9303ca20d4404814d022e059c7a7806b020600d49e4c483076d47561a2922f24961e0c14583269223045c02b91d505fe0cc43ab891092d344ac078491192d21494184813f0ea254a491992c3068a48bc4dd8bef17a654ac48893ad289a2f7a8eac30923a92f3e02b8bcf2713580459652e383de550a5e7cbcf00ae4b8c1808b1702f20cc42ad936191d20d4a971cbcf00ae0cc40bc9249162e486e2ad88e9069d2f3e0928bce8c27184c0d251d586624a625e7c0570eae2f3c17f8301157a0cc497187d7068a56ba5e7c50b00ae0cc49248a2906a21c3489a921b15e5015e1e98056903b158c1b6c717234d015e02b8117179e4d9402b836d0662207417782ff05ea059c4ea89d9175e021403f809702f21e248868c250ae20674060802106a654bc42f828b2b95207640e93892c4a30ea40ec33102f220748ea88632ada222c3868db6979f4d9402b836d0eae0c245e787d11fae0bfc5fb8a8515060c2408b80970286059c674808500fe49525e7c057022e015c9b2836d26c20bfc5e752558042443492a4bcf92d21494184813f0ea254a49198757258648bc5e789b312222f6a9b0c057061248cc9b2836d26c24e262b19502a6c3581494cc3451f9549562b893c8a45f1d441a29236938f11f467f405780ae0db49b296012c4d252e0cf83310fa2592202bd60100ad24461a28751028654ac06080c32b7e2444010829b2ba90dfe396837f098d015e02b836d26ca252c590494f85fe0d5a4a5c94f1296580c0bc89c728d62c442b18717234e245448f912926c222548b281a52b5212d40998135013e00d4b1549c7812e2becb01812510662bb41a295af156e025403c8e0880af0db44e3922f2c02495438b805725322b2a92ad53d024a20ccb128acb159a4954561522fac021d5c1b687d7245e4d9628591532537231c434833106a5495630b855f0cfa1f02917cb212c064b8a70ec0fd28b1271e70e89c72c0258945624e1d8eae0db43eb89c72c024e2458149c7812e142c8a9942b11790dbe33e8cee86db0db42908e1d138e0db429092cf09320dba4e3c36d0a42271c70ec7170ac6469cb2f8915123e0bbc894889522ca495491749c786da14848cf836f0ad2166424581792c4a4a6cb12836d0a4215a42cc848b08be498c08f91c91cf212f438683670702108c210819d0556060c0c08e1d02d64eec094910d2b1a45944e394c110410dbe1b68521259e0db48cf858302f20cc4b12836f012e308a1b7c5210ace047c25e91c70bd257740b4816702520dba94dd29b185d0b362b484990b31015e38b85630a0a129c2bc873905ea0cd409b9629247e4d94481835b006a44a442588ab21c2069c16680569c9b201c0814e1d8512387433e8fb49c3b2ec46198e1d183525a61848e4c92cb05e46d2436d86da0f4eb2a892f10d20ce41a9436d87a6498ca39849928a223443e59601281225a44b28b1915ea158c38b81790662469c48a891f22524d8444a9165034a027c91784b5026604d41b6962aa8e70f4c2b4875728e61f3c2ce848b2c02546eb348b0ea8e75804a3995412a35551e06381a4aa83158ca9fc7172c99546e0bc95232a3554f6b128ac8aa471b04958551ba5362c12a81c7172cbd529e92d8356a8e72344a398301294d51ce468848b08be14542b492632a060bd48d194eb024a584c90c836708461c34393952b033a05cca399669158d51cea8d833106a64dd443180d128e5547e1a295beaa37254ca43550391a2529e8d194eb0846108415582b11d0e3f4c1288f6ea5370344aa64af7870243bca5343d395ee0f4cb008b0295ef0f4c57b87cb25364e2619892e2a537540c17a830115892bde2b583d32a360c0457e817906621e2457b8ae70a1e185c9c48af90ac61c5c94d5389a34653ac468845f27112bdea7b928b15ed4e26386836715fa4e24573551b87a6540e9248179066220748ea8863111636dc386871729d62be2a76d1d310c1) (ReplayFast.packedGroup 6 0xc364359699283255b405d8903279212a42b883a7061a46fc2be83f3091a10cc34495d10316155a186cda306ce55b4386811906190e9e45f928510d65a64a0c956d1b460d8405d890327920e0428581890182108cb4491bf0afa5a440a187270f2616f41d386a8a37f4d94687430d917e4a1445d851b0a1611a41c891bf076e1874035830d18064dfc72b56899b460d9c08c851b027e11a41c883b706125a229e4d365199d240e6d183672ada1c3408c851b027e142c19c89032d0a142c39a88bb117e44a48c8888b250a4c443b0853b05de068c0b684db00d64f22481c50b0e6a0ce49008da307020d84ab685e90e1a506408c851b027e15c4519969f120622ec3b0858d05de0bfc22f847102da2f4c657807f02861c9c1f986af0042170c060868908655a7e8c893a6aa8f38b4aa3569d9912120cb46cda306ee3192a8fc483090e31829dcc47118ed4c56aba8a1ca5df157c480508faaea322a435c50b25de5a1497780bb2d3222ec8c8886b2aea4c5430b83ab06121d5c2c18c9f0ea21b1409f87d725860d1432982eb0f86098c847531581765a64285886b11764644aba92ef193e22fc9428483192e4b0c5e3861d00f249641dd968d18fd21ae45e917525de5a6405d969310d546fe942888b0a364ee2435c57111764644aba951f237e4c5445f92850a16120c4358c8525862efc30e807924b20eec63b968d871e503a435c7510afe0eac184813f022e12a428d8da310d605b41c0892501214c563c488bb232255d42af88bf250a222c45e9175022e142c3ab85831932287450f87d11916120cab6851b2c261c9c38693b90d564e5c3ca860d262a2f22a8fc7890612045c06080c31cae1c3438b956d140227fca8f8c8a90d712a428d8da310d613f41b3806b071e0eda98ac677050e1bf2977d699022e142c977915321be31944198c88a5df02ecb4c8309027e22ec46388c12322201447892ef2aea4c2cb4681170ae23194243910f262a01ac7258c7ead1b0c2409f811702860304061968d0ea254a4b4f8525221e369cb4e569f93e2547a985c8bd22ea5a4a977c8bb232202ecb4c8309022e050caba930b25dd5a36b508c67010e443a977c13f0ae2325c6328a1b142e4bbc64f530b91764644aba813f0ae21e24b4f968d237e32144ff8a0118ba322c977c4970a4a443c040808720ee27ec010910d0a9a154444e83c1261546fe3c4855f117a45d445d84a70e2e4bbc9eb879506ce46fab4fc789027e030406196a10ea2395ca94870d0e2e55b4500969f18b95a866338a1d143e5a7e887969d81020082b49c55f28e1589e1f9845881775a4c1ae96930176142cb1393ffa7fe5a6e243858cac4f142c64b9153117644a4b1356998b06067c0e04d39a1be34e2b4bce550f355a564058872ad27142c05d96932d2a121c94d858cad2b4d9462756938a165a3e6098c0f2d0f157c8a99649917a56a68ba94718f12509633e879a9867121c2388c32a49f0fcc24684328177142c05d84dd0e72493ca388c132c921634ad488baa49f142c8a99365117644a42af873909a613740bc93d703420f9c06380d1284a302205dc19f0b06070408b850b2d1e5a1c05d969302f20cc447081a518ae44a4b24924ead0f304cb43937d106644a463288bb2d095a4e06380d1273230dab48c5710952458c6d1568f833e160c0e093650a16454c45d912926fa1e24b47964f18155a3e3c4968daada1c3472b568b8116443ab44c06b02d95a1e609940119115a16241858cad0746ec2c656818c8e0f6a9adc48d26b559fe063942387e6508a6a5c1ef1a960b8a91dc57d24754dfe23880d102ba44a429d853726fd593e38b8e56a82b437c2c6964f1a414e1e2ad8c40a6f71a641c793869a971c341518d4aa3c303449bd4af781862bda70ec50b0c2e57d424088bf1c3a47820c8c57101fa0644a0a84b6acfb21bc46a567581a24de20a1c11302854bee03b92faa62b0fcc24493bd08661a6498a56718cfa1b52b33c125098d598636093bd87e612249de565f8ea207bc141965984e209f2b2bc07701e152be4119129113622eca578444aca711c42ae8587117644a40ae83e901a24dfab27c57108be11c42418d0f199e0fcc1bb8833032210bab26c47119a959262388483186e590c60f540f87e61234a07564387e623728ebc46923ae5322b1ac55128a9410e72890310402410a08dc313023547de277813d23ed58be3608c76a707139c9c152778c3249dab15c139022205a2b13d37d181d588e2f29148ac2b18a46375611ab3a3262b06c0290ba60e32b04c83703d1581617a830115950c960248324ac0709447da55f5890216328edc5ed071546e68dc925f0a62476aaf8c8b51075130626092d5238d57be9e38866a4fb1cd493e41338a1604caaead19921bd04ce42f8867232246ec09955cb83a2073417655bf84d25152ad7c09715cd56a68949164ab2f09943e2558d812e31caac4c5430f7d559e1c88461076d55662c18096a37b17942f191bcaa9b192c2ed9472aa871794347553d8cfa3f4aa81c7c30d8231faa3bc33b23b951ce2d8868e8ebb24a4445875ca8db19a4059544d923e46eca23543fa61600829d1ceb3049e412a9cdc12d21ea06828eec55f23b94e2637a87d6a53f1bbc3495299a7ae0f9c2195289a53e0ca27edc30728f937ee282943e944f1c5c5134bcfa61a))))) (q (q (q (ReplayFast.packedGroup 6 0x506468794c3196149e60bc878b24f21632a1dcc77283231fca618c5aa79344c499e88bb118e21a41a993799b66320299ec33f06623202898c7532262504499e833f0662130c645513181a25a643a988bb117a231c894890322ea2014196817926fa259419881a1182a327c09487490622157c17382eb03de2f248989471193144c6898941b18cd4d860ae91292ce944c62938643225b0a843be4cfb8abe162a67cc0d122520574481832d0f861a649bc475382f202ec3a9847119f11d4e0bc80bb0ea633e663e8d0b0662233e2af93608ea758bc67c96990176160c2b883311936157c3a99411119e33ea3a9c3310676304491785510a9a4b0c5e28751027e2844509832d01a215fc45d88c722520574402912d09b6112434c87c30fae506c63185250ea6125ca1d91ca99f333e4238961299f302ecb4c95f502f231f4686878b234244c42ad88bb19f247949e45613817657d4b099614ac7711c4b17c9032c2b22ec99e55f5867e57d2b09d12912ca240cafac331193944b60bc81a122ca44b2af5cd590efd56b628595aca9c3140ca7055158a4a54529afc56126bd4a3617d928c877b14441de55a388e61b4a9b4c56f26d1197e32d865ea7df144c9f753978a1e4e5a97ec50325f936d62af8db4a94311b4a50540b8a0a502a356c7c70d594ed628793b4a5af140c96b515d88c24572aa1d543085d530e2af88cea95f1c34995536da6da1f0a6d2c33f02f203442388da5298652baaa3c70308421bf2a81c4d90f5553d686f855b2c915296985858c9b6705e48c891290f1636ca9e4d41919594cf6068847127921634298852d0996069499e95ce99f7321ca0c8c62995f32bca0c8cfaa84f533c01f838b0bd21df2898c339226150862388902995f479465753c988e2162c48188baa7171df49b2c6f30dce10c299cc3531206217a98ac6b51abd36be322877e8f5344a48c887a70f5214ec6d747c18c361f02987c36506c210d2965c7850f354a8603b8bd0a4e71c34480526b8f5213649c5521ba376454a906d0ff04d24ef28eac3f32b4546ce2af855b1a39249603a8924a143121c9f3508f89de0ba283bd1950a464a826a7c5192391335634c93bc80e701cc4e3c10102ad249617b815a915f1c4c38d88ae9207057489480d111c7069c0d284db2595237609681a68f2b14348a9457d8afa0fcc246933925a518e624386388d5303f489a4639a3321632316c3132d1513d631c862c89234df460a440386d249ca05dc0bb0b06067ca7a43b58d6e343a186c2ef05cd02ee0cf8583038202ec1868403076a12442ae817906624d821dad365066205e4285835d09ea1aa42ae858927fa23a445e88bf1a66189c942847b29860d5417f890318060eac1da96791a411aa62858cf50d5233b227ac92509ea315a201c30d26ca0cc40bc850b0eae160c20186b5092215742c488bb225221549be91650252136c26e91d50a1615742c488bb2252069406388bf250a222c45e862711d211f4b298c3724a2307c3ca8c41076a0d523cad56d241a59ea248d365066205e41ae8c2b2586271c5ef8cdf05fe486a201c30d26ca0cc40bc850b0eae160c3e884030aba16249fe88bb117a22fc8948627250a11f4b29937d22ca0694a618d0f18ae04a406386b7061249449e4967b1a42238c1b483b51806428414395ea880705e42858cf5124a1cd4aba93fd11c249ac09f8309125a156c0638cd52376337c35b858d2cf6117c6a7430d82f2142c3ab8583061a22ec45e88c122524644478937d09221f5cb0a88dd20ee100c60996530ea20d14a814403a2ea05e4285855f0f12100c33d87950e1a55b46058751068a594cb1787c2a0ef301c24392c30ea20d145dd87c30c3246ca46ed57522ea327c63a855f0f1219ec20187952ade423a248c50b061a22ec894937d117e4a1445e817909224c3c6398c132ca64b0c83b89c718fe2f1c2a88c8911ba238c632530fa6fa45d42af94a5261d18b631685c2a61f1e2460389c72c9e31aa248c50b061a22ec8c8957522524df445e8179262a327c50f8c75182a594c201813f02860c24640908f0d6e59ec1be84910ffd271e184813f114a59ea492cc2b284e33d2435c88722ea271a186d1530b12157463941758956508205dc925061a21ac05d850b0eae160cb4c817502f20cc49b2930f117621548ea537f865a0d4a492c30d10d602ec3ab8583033e070449290df117621540bc833123a935163599422924b05d4285833102f24d949358cfb07e61acc46e94231972031c6a2968482eb04fc3a883092a52045c0a1857f0ae212a4ab6851b1b465064b098e7902da0e044928091221a00841fb8557054205d48e551bfac76231a354d575090e5a0c496430d861a21ac354850b26fe4a6c8df541585fe598a9bfc3390a161cd490083a7261f437c2c684871a311aa6186886b0d52142c8df88bb22524d940bc8331034a49ac06393991a1d46fe8a990df1a41240e9e4966f26ca300a354c50b0d520e9cb4246a98a161cd419c9201074e162486f858d0a6214bc65c84710f4a33ec49683f32a8e4c3a186d69910d60c34a0c850b0d52240c8df91532bea34ca8dfd4192ada1c346d183670d5222fc8df8481298146fe9b28d32920750649e486a98a161cd419c9201074e16342418487198d0e9eb4f88ba861b5a6443580bb0a16240c18691532829) (q (ReplayFast.packedGroup 6 0x35ec6bc87750616019a034c5d90ee23eea033c06903f6019c27e45d99e7e3dac0198f830c0235ec6bc85fd0b3e17640fd831b00ce0534a8a81d70ca2194c2e285dd0bb61d5414d8fa88eab3cfc7d78fb909663ed407b8fbb2d1a1bcc2038fb08bb318046bd8d79056e0b6416881d71f523ebc2ec82ab1f7117662ec80f7006612cc38296a9108e21248b48781229e0dcc39083ab0d0a19442ed8fb48bfb17f4b58859f05b61dac27384fb02d20c6a334c82f0966582a2fec59f1f0616e614486f51f25076637581d8805f0994133802e8b3f08c41108f82879b0f44b4f4163a9fa0e32017c2d72d621dac11a831b02c6167c01787d5079a09647dd43cd851209fa017c2350ed65ac416b831b02c2058c15382ab053600bc1eb83d10b7209fc8b096b31d2a08d413f91610bfa3dfc01a835b079a17643348fff1f8a3e847c78ffd1df61c1407b80550bee197404e92c68cd309347d345fd8bfa3ce22dcc2590cd216e438045fd84fe3cf48b08ec2805f0b5c3b5823505360aac153831b02c605840a685fd2a621944b4f92150b5617142ed87550f6a00bc01c81c3018a0ffc74a96b91e7a3d2c1268f38ad7300d4a598fff1f8a12cc07b968ca9673e9c1268f7e9d2b3dcc32acfe7049a3e6a017c02f1d123dcc1288fe6805f3a440178fbb04b21bdc74a865501ee52cc259968d08123fd2a59cfff04a23df232acf3d049e3d2a2cfc59f29660f5c32a8fbaad6f39cc3f38e848b3f13dc27396b329aa167c2a0856907ae1bdc22e849ead6717f43da86f52d6552ce27d84e70b3e16643da8545035e0d2a2dcc4fb0f6a52cc1a585b9016606ba90ac01100160242334c1cf09f6176c3348249016600740d7921506955ad6008800b01195acea5985ab0c995ac616d8d52ad5f573402d922d01c15ab60b283d901295aae07b8108ad531c1414756a78bae00cc1c656758b9a0e3285dc2bb2ce942ce0ff838c9fbf42cc7ef859521755a960a393292d4715540db56a185e61ab2a31c2f328c55a7e2ef8650a40f1444903440f910e189c207569d828e037cb4cc17f036d4f0e0b593c302cd5a46155956cabbb55b46d185e9023215bc28d81bf02ce5774468568f868648b2804cfe120123f223f3c0f709661c1408487e70e415a36084969506e95a2e07b8102ad13006c00680c4ad0b0fe422e56838d3a50eab3dcb3f167619ec59a567988fa02fc47a9059a0b203ba723ce472c6d59d641b881b03d6168c14754e19f963e6418e8fbc881f0da4a7092b3081d59be0bc8137067606a2b31c5c70bea0ecc3658622acaf172c0e2837110de20d267dc47119f5585626784db077508ee153823a82a3144426d81510775584e3388248abeb117c6b255c78b0205fc0ba43a7874e561a186c8bb118e2154434832706a20a2c18655878a161632a1dc15d2322111a0b8c3390f0a1e9c0b892909ea7144c18087609d37147c2b585969ceb149c3bd402f805e3d4c73a80351d353d4e01680311ea54f7e0bf81b2a24b3df479c84b31ee510a621493de859f1cfc1674105a55e0412244c489224923d62ae847d0b15132e47588f502ba46ec2c5858d0a5a132c22153b18aea15749d853cfab8e2c0a9dcc4832cad4ca63a887c4888f112422384d926511eae0dd93528897069c0d284db09ba14e429d844b24121eaa9bcc1bb21b944c601285c708161d4e1d883708d670cdc914943c8d5b0cbc1a844918d3a3ff2246c51f0f92166a18cc7450f8e0c62152d2572891037606e969923ca437c24693fd0abe437cb4e82a4891b319ca0c8c8a81bb064445d91290d5a12343a2969926fa1244359813f06221d4c2938da7062204fc3a283f30ae21b04961834528aa0374175878f0f22045c0fb816d0b86024401c803f086a1ca42ed877c8d67064445d91290d5a05e424686b326fa22f48ba8c0f2d26304a657c12909f2561a06ec0dd23a91ace3a286b31a8a1f1c3e180c7065a0692248c9c1034704fc3a481a2891b22ec89481792d321ab44638805117a45d40c88db3092204fc3a483110ea6319c241848d19325a4c64f448d8ea6319c1f9848d0d6e1164063941b034a4f3c5e44753a1fe4ef413b827905d51ab6b4c88c7100a22ec89481910176160c9be8c110d5a1d4436092c3068a4ef43e18bc518c6120c3eb9423018e506a356c0bb1b6632720c8c7532d3206442388483090e1ab489890df195e4a6e198918d82f2233a898c1910ea65a642388483090e4a6c356cc5b18f6506432193b9231a149c894937d18120c449ca93788323064435683310b1a133c412c82522c91ab694d819083470c44a944191832244c4b4c87530d5a068c45d94112875068e0bc8745225221549be81a3181204a4188834505ce31fc1458789064d1ab6196833b181231fc18884c30abe31dca0888bd22ea31fc4fc89fd0d5a51c463d41918322530e198962e832358bcb4c8191054b50442c591e50abe5a3464441918ea644c4196833b02f203443a296990a4e15c445d88bd225205749b08cf90c4e45d40d086990f8e04a426784db0f8a464c222854d0aa21554296889d0986530c0c883a12d1e0c44a9482e72792472c3be8379054a178c0b683c508590646196833b0b06128c0c8968f0e8a15fc293831105d605b402f84290751530e644947119094f2631e8631239544c6b4c9131267a4f24a08927919fa) (ReplayFast.packedGroup 6 0x55b45f590231a8236640e681fb044216d43028281014a4adc07080c3091e35b488c8451203f318c30d8c949b33475c0df8d510152045c0b382ab2ada2fac2bf905522b645843e58427054e408c6a0818f0ad6367c6cc865297d702a40df81170afe41548ad818f0a4205a409e919f0ad635443e591d722c22fac329950f1b33498c1fe827c97d702a40df81170afe41548ad91610a4235440c78169027604f42b58beb0916030420d80e12d8a155a5f5c0a9037e045c0b382ab2ada0a9c2bf905522b645842908d510f96109c0c78169027604f42b591d707fa0a0405280e1091e2fac6b69119066238ac107901a9adb407c828908c97d7408c5f5896906622f2e88c967b21190ff62bf87af014e0ff42ab4969a0f641fc363907c923316b40f0474f8afe35b2195c17f12ea25cc88640a9837e45846cc80fd0656021cac892631aa21f2c34980a88c0f04f448c4451812e2f2a195cd9901fa06fcb5c856b033a05fc0b9952b22c2475c6a887cb065601ac22f8e831f6644643038eef00b602b4048845128aa00f47b589690f8a1d3c0fd827d28da580a4b4c32d12d20692303c1bf1b3203f42b596b9033a06040c18d510f9614848eb80c70c0e467cb5d91fd2a19181e6cc80fd037e5ae4a958d5123ae1f2c30387c50ad606742a785210afe5aecb5f866f2a01181e0638606ad7306fc6a885210072549c048813d00c2017c2bf8d792d7213f2303c7b50ea21ecc30356c186924372ac8c05b0ad60244931848f2b2202b6056817f01c136660df81171e7d02a60df916123ae35443e585210ad65aec08b857f2d8606740548d99078a498c06295a701565b04a9692112d8f1ec4b62c7af0501366690a93c3012203140af82a700c2106c6cc56c182be0a9c6cccd9911394146126905081535b0c2b581bf022e06746bc8fb501525b02b61c521037e35448eb856b0f965aec2bf8555031e5afc8fe9500ad8309347ca5501aa023daaa86c7b704fe54340fc51fd8aaa153c08b919f0ad615fc33780b323fa16ec8fb56bf822e06fc29081cb054e07840b585ad0bad5aee08b90ef010e00fc01e80390ca654ac0ce8fb32d763daab5ec24f20195aee2a9854f0afe5aec21a8fb504a2093475b8ea50cde02cc75e95c30d8e41d468c868519b55aeea369500a8e7169ca3955019f2a092c74152f7ab864bda8fec5211aa206fc8b0857f0c0e1ed427e83c523f9181e3e282830c0e5402b5cc7b50f660a0a8fbcd510afe47dc2eb87b72afd47de09c813d037e175caa281cd04f50ea61e280610751175e2b581bf027a47dc91341e58bae0792abfc1cd039e09fa213c4270d2547de09c91f6889b15fc3d7957e87fb19b422683fc889f06fc77741ad835a113a87ac0750a0e43d433a475d8e6a1d74aba52d788f20da496b46418c82077411e5429872211b406894289abf1b7c6af42218442543a428c30510a25aa2b3ec0270b920ec425983732cfa1892b59c15d2322474426c87a2ad6304fc17352458ad24912b4fd21b123d5136a26947088eb142423a959529573954a55569d8f1605e419f8858a60f142c983560babde0d4a9e3c4cd278d54c645d912902f20cc48b2812906191a46a658690aa2b1c3415a54fd85fa4922a59c48b2c4d501628f93f38ad606ec2cd53b1825a20926afc62b0f1e357a967c55f0a1a57bcb505279868a1e7a42dc78910b61e628ebc7c91aa145de1a4922ca2c31484967514b82763f2608b8f93862e46926c7d43b11752f3605d8056956b0ccc099c13306a523ee1a1969c82b304c417d815890930bcc8e747d58e6a0c048c347a9a4f236cc45d4775828e3f6a3b5d4050f891d56180922a8e470ce43d492868d1745d496546018d16170a2fec5090722475a2ecd0ef098116e62b390ef2bbd167e39485db0ef112b623194ab276222ea1e4c35b27e50f0e3a287c2875f17541e142d9979a2ad457541d98bbe0e2a0ebc407075e0dc2034c59f0bfa01a415381d703b20f2416c84ad2a1e095c2dc9515063516e632986f51efe0934278c29b1f2d12b61688f6d04ae12b216cc2d90c021dc43ba82571b2e019c1688f6d095b09347cb43c985363e12156c3c90709076615681d8878712cc88888fb0e450b4e259911111f61c7a156c2d305b20ab414d8d7e85b312bc2568d7d05a20a62156c7750ee21804156806685a7098430091771f8a36346c78efb05a20b646a983c31c22039c7f741d780d20a9c0eb8f391e760b4c7a584f122ed0b4e12b824d1e79075e2cf85fd00d20a9c2dc82d303ae1dac30085dd0c9a1bd43aa41d785a6075c12b85d887871bdc1e1865283af0b4c2e787050ed6180407b825f04ae1f541268d771aea0b640eb8f9b09663e4c15b96a9108e21248b487810e43453c34287209f2735d46bb860100ce3e9c37a87d70a420c6a7a7c70501ee452a16cc4e905b2019a3eacf71063a3da23b5c7710eab095ca5945d99efa09347d242d385a6176c12f85d885a718048b082d30c9a1bd480042d39b1e3634300877500ce0b4c2eccfdd04ae0c747d041d99f1e17642ed86eb28e607622dcc59f0b7201a22ecc7711f2513c63b88f4e855b0b447e440698bfa167c79f8f8300d213c416882ad1f5113c630081fb001213c2156c5e10c02176432883ab1af635e415b82d903ae3ebc01a80f7055a3ee4b5485d50966582c42345d98c02))) (q (ReplayFast.packedGroup 6 0x31142b5848d18a2147c2cc845f098630f408a873b1599276e970939f200d1cee28383330ac61e244ef89db06a6217c43088632322221c8ba928523b24b743d38cff0f321e6c26e84d90e761cf432c8c270e36169493188d3183601dc1dd920705fa18824eec041189a130c61e8563181e1e244ee89e10a02162445d88bd118e44a48ba8869100a1e643cd870d20a22b348db8b4d215a0cb49ef8141018e037c9cf8c330d0a42a407893b9184e0bbc17e806b18360dec8e68bb0a15b0d4c6075051981e3f24094813b22ca2d32020c7890eae01045669099188a395c386871720a101066078301008230f438b8bdd124221a4854c357181d0106607830100ae2d343ab82dd13ba27840929493065a0104622919b288d01060bf856f024a0674a4984a9296a14548d188d10f9e010421187b1242142666a880a90f9d1dbeab6876f2bb904560dd856b02fe303c4ee89e10276407c91691610a42031c196845f01a6036408a9109033a05a417780b700d60d4407690919006219a846d3bd04f243fa83fc5df0eed41ee05f8e8ca0a355b461e50498a460f8a821c4fd078e05ba820c7452b12123281ec1d1039a0b8a3a9c5cb0ea5402e81e900b0412410a81ec1d3041e410a80fc1b9200d3e4e0f494d90c4137c66f883b11e493d8605d80969ebb0d2406f87c50aa2155422e84f9036d3c862b18717244504e63c292292621044609c81111f2536f69cf826f028136668c98a1e9adb07bc97186b52cb1246618a93e28c0b0bd48e740a98c0a35443e580a90a4206fc48c4605a3ae35443e580a901aa035c0df916122ee35b422f8d99174a2e7c5be94690c0a19ec48f952516e222445c88369017e10426ccc129130603526b6c117037e148414494ff02364eec09481391306265c4cd8bce93070cc441247b78f62155a329cfdd0d8e3f7a1b5c1bf00ae035206bc0d701aa02a46a887cb037e475c8bb8057233e06fc3db865316fe54941b5871716ed194e08b81bf22c21484245828929fe046c0fc93bb027201ac3298d6d130626744cf8bce9adb08844c88bce9307143c30b8d6d179e2f2c4c14d6d930a2f2e33e887e8ca725ec4bc8bce86d72dec5a38b67065e0bd430b8ca281af02a46a887cb037e0ffc06b87b72a490c4ea95932881af2f2c0df91610ca6123c6a88583012e0ffc06a80a908be1f2c290856b23ae467c08b844f22ee0dac17a8d6d03fa53fc08d81f9043a089c18984f909f61a4c34286c1205241047b090a9215a035c2e6803302c625c479085552b2d35b60548d510f960a225e5c1bf22c2194c2478d510b06025c3e5917716e62e4c9b78ba0923353fc14448a982fe4daa329c1bf1aa21f2c05483ff0ca51ede0df86048ca74584302849e86d72d245a28b51169a1c5c1b545d7a48651c206ac0d5022e467c0548d510f9606fc8eb8289062654140fc821d089e175c0e885af0b7a27bc5068a1713821a3c30b867d213242a415d90488baf06fc0548d510f960a240fc806b0a4253fc09c84f9022e4eec08d950522ee03548eb91610b06175c24f86c101ae00844ba809713e9175e2b581bf22c2122c5e78e791436283c4f889fd1baa19f46e840d5822e467c0df856b015235443e5852123ae45842bf8a111426035414494ff0236244409c85d70f1e0a6206aca110c0a304464d8c710aca549424f8c8701aa129c5b082892b2a1b04a7f891509f25612302d5050511113e32982310466059a0d6c739026e0cec28780d102f2036ea5081a881ab15fc0bf922d027606bc06a87b50f6206b406d953b095e0454010819d007205a2110c99300ae2a220bac097192902a66a887cb0a4206fc2b591d722c202a4110811706265414a7f811b277654b427c813902ea122c90e83fd12e2029471b4175862657dc2bf849f089e030429f8021031e5b1c0ba444f814a45dc0704221815235443e591d70442113c045808500fe07f42b581bf029a467c08b8313033a57dc2a99521244e16b42df85bb06c257e4397868f056a10d410b90d1207a42447ae908d20d641cc07b875b08a30aec428444f8116021403f81bf0a42486408c9227062657da110c0a9037e07e608b93c4815314840df856b22c202a408b8169027a04ec110819d030607e4245844e83f302a411081bf0a42045c0b4813b0ad606740c1813d22c215fc2c191d71aa21f2c8cf962b275e4154094816705de0a9c155956d03f2123c227c0e1089e09fe74180e31c0507e6349865303f201341c285a700ce367c5e5901e83f3194c29f8d6d223211446cc81f91b3d088605481bf022e14840b48d510afe08843d8827f0396010c48c85d684ff15fc0df80a9022e41548ad857f037e02a408b90550ad6354411087b1014e467c290816902761edc09e962b0f96475c8b088a90c0a194ca87848f04fd22a6061848b03f209fe070827e8c0b06fc8b080a90a42045c0b4813d1aa208843db856b027615fc82a87b1014e059c177812911521f2c8eb8605093e0384a068dbd008a47da302c45f0b06123c34986051ada114488c4bcb979611447d946058c0a407e6cc8b3c8c0b18146b64d99aaba2f12302c32d1b3e09cc22e83e7203e0d3c430888722ea18146758d2f17d7159486946058c363294a348cca844306fc0548521022e05a409d813d20aa059c8cf8d510f96475c8b085830afe109c8ad82a70556) (q (ReplayFast.packedGroup 6 0x12cc38280f711fa1c7a2f1c03d1b9d10260168f69049e178a012c02d004a1024127824b0bc73de494f8f7e881300940168f69073709447d0929f1f4d026e1d98f9c804b102404d839b005a0abc01282a705624a7c3348778804b0ac41278f4b2bda3f9c0128ffe88130abc1538f99073657b47cd806b1e7a059c0a982b10c223e9204dc39b005a178c04d95ed1f361bac7cf806b055e0a9c1588f3d02ce3e647d284b302a61d6c58a409b805a178c375839b2bda01ac158809b1fd23f9415782a71e8a059c7e681530eb6199204dc02d0bc60e6c15786eb2bda01ac04d8f4d054e3d0c34a8f4907621a4c37883df1e8e102465246eb8dd608a4a8e46958eb63d24334c6eb0d25199605f8afe8137009404d4657906e071204dc0e91fe61bc4349402586b6026c0e3802500d612cc05f914f10ee0a9c0b38af900da054c00380f7053a3ef22f1c39b2bda01ac15882af054e059c2f1824f1ffe57147f38f4b0c2312cc05f8af88bc701ac0b38fa11e7a3e947cc8f9b02a6102c2598af887370ac409295a483cb0abcab840999ffe4e747fb406fa00a3fec3ad8fd6805b01bc3418f951d06092c7b585e70d261a5436286631f6e0ac47dc802d228619cc02593850756191c0fe84b11f660a7415385c90be23ea47d586230e0a1d6c46a88b90e3d00b61258f6b055e3cfc01682b11f720a741538faf1f523eac25985d50fb602fc8a7406f8d0601bc6bd8d790336063c8aa81991e7e17947d785e30bb6171401a8fb91ed63ecc04c8e03041e07941d88668813312cc01a8039018a004404c96a703fa4854b5a83ab029a4444190d695021902662598035105a20bc4059169021a44440a683ab011d01be7ca819905621a0c2f38043018a1a5433286572b4a4e140378d871b1245aa037c67700de066c14e8d7f1afa029a037c099064201bc6c98d9122d50c8605581831ace35a40cd855680df1c142ea835b038e00d407b8bdf0966042c403880f0fb2169443b87810736453c888871f06421594287806f08f218441dd91d310f91a0e3af8e831f2a3ed46bd8d79049a3dac021819903363cfc9089321108e1a0c14e82b11f523ee4ad2931917bf12cc01a8f4e908f0664021829d054e211c6398fa91f560aec17982f11f062c045ef821702cd4c860cc8f3f00861a14340829d05620a9c4238fa91f7256947d582bb057203dc7c18fad1f761ec4af181e12292085c7d78e03096600d40a9968c908f3cfc14e82b11f523ee4ad280f72d52211c8b4914f26334e147d7475f9f6a093c7ca43e5ac2a481a08cc11919e90dbe9cf83e4823304641b78ce082334c6408c8ce90eae06fc84c8057299a2e040bf951082332f345c0875f1606146c08c969122114c663af8b0286df1c5c1b78ce921be335e45e8c2da2ea2f721b7c75f160606fc02b8b810a42045c1b791088ebf1d5c1808513185a338438b85632c022e045ee9321123e246c674825d112a222c98884b51b6e1d7c65483b10c1130b666b8c2d037658045c04c2d8eae015c5c08cd7262232a403b94f126364d4461652a3a59e30b266bcce919ae511a7a9c6730989335e66b81251ea6338266bc8bf23b24a144458c7506023d4c6708cd70ade32a403b8483240e4c646db4f538eae4c8266bc125117e222c63a8583029a44d438690e31ea630b439884d919ae2e040e0805699af145c25488bd22ea22ec0ae817f028e0d0c95181b719ae031c23884450a5a469c67a5321a1be22f48ba8cf3103a33d21b7ccf505de4c84674836f170249249098b03061230b2990c2ef0ac61e2486f919d117a0cbc8ba8c2d0f320c2c38b8cf286df0bbc1b791f518590dbe3c485630d5a21848ba87990f361c5c2b581bb19e644541b753118a3a1eac3e793f2a51b04c494652b7aa6a0e1a913c1bf22c143b626a84d321d9111e413892f1046226c068869d088d488e493881f0f16135c8b248e3912e207c471521d8ade06728fec07509ba47de266815aa3af01c4a1751cda642023c01c819ca2334dac2aa93448e770ce439d4341817e1a1420840db826e1cfc1a080daa21b0e442368448a1a70fa48694d8f9b1e5042885c80510d20d5407882ef00d6442a87fd527033942b617a86aca15316049a895faa0b34a5c3cd505186ce0eda824d47f26d9353e3958d4e98a3023c0004c4f8c924122626c74522dd3116236930482a34c6407e815502ae1d6c0a84c3d8a4e0c5c0b64c33a0b2162a613c0c726fe06da60dc6c12965303e0908113273d2ec60dc914a969b01046274acd825a0c04a3349e1824a44ca435c30106ad1a2e43588bc886f1a2c43041158e1a1e5a020cc0f00820454199833118a22d348bb81bb159a31142af850d0b12231c43484371762277e17e8356886f0104607811506622d340dd8c450abe0ccc6289177159a14342c488c710d210dc1778356886f0104607811506622d340dd8c450abe1e241998c5122ee2b342868589117a45d43cc88c7100a21a445f91d9250a0d5c386817f065a303c1808c4d09861d1461e916f183601dc24193b9077a031c3068437036d04560208c0f022a06ec0dc8c45159a27762af850d2c15045608a8b4c919f0bf487a411582f201046078115159a06fc4678c44822b05e4607812d107d01066078041189a2774622856b091a31441998115169a1cee6d99286822b303c0208c4d13ba) (ReplayFast.packedGroup 6 0x1d6cb3e81991e7d0f661b9800503fa1744018824f0bba084c2788e7f1dd6189402180a511aa031443783d88bbb00cc1b980051dd2174e1308f6686e707f422785d106b600c412781c70066027489785d311a6235446d886f0fee0dcc1b883ff005a1144028807d0fb203fc2ee82130c2339f42f5c1991e71177673f81991e75174e0fe85d10c4a188c36385d31ed63e0c10a82b11f561d6c7dc45d389e2151e7b382631ef513c611282131f0e1d6c1588f9088a311446ff82131bf9114610e82271ecd113e2e888350d2a20ea002c1fd05a61744018824f00660ebc1158227045e102473e86eb07fe0dc40cc886d10e645a479c88371016236c0f4880d0c4a001417d810284573dac741822b05623eac0cc8fb9064a3cfa204c2271cfa4d5477443af9bfa380c6ec82251c0e0ac40cc8e151bf20c963ad82a285a717d41d8802b0ba2595c0e2867f29b50a8e01a85d104060ebc16991690cfa168c46d861e82d7081c5f6409b8eb61744015821101360dc4342867f0e3a45642d0409b90e645a43f188db0e3a19f42d0403181363e6c2e88031075600cc0b58f68840700d4888416b84060abc01a8f3c813700cc7b485ed013638042f18f94813705ac04d8f9882d700cc1538f68813700cc7b4867301363e041098f94813700cc7b4867303fa00c41d5805302d63cf4013815300fa1fc404d820d81ee42ea0b5c033055e3da2018c0331ed200c47008f9502d607f41148213044a3e7c7c08f99041a3e6c15782a31f4a1d6c79e8153053a3e5c07b84508547012c2f6838b09620c941518f3d1f2e009c0a980f72d5642ec403420d9f2a00cc7b4816b04523e7c01885c71c020ec40158203855e0ac41018f3c82d700c470080331ed219cc7cd85d1005608347cf85e10a96078474080470562102c79e8fa502d6453a106c0331ed20abc0188e0100663da43398f9b076200ac2e88f3d041a3a0489886731f3605ae1588fa5096605aa106c6731f36174427982039f4a12cc888816b853a0a9c7cb87db1f31026e14e8f96806300c47ca40998fb6453c1ff8682806300cc7b48d551f3e171c01e85e3044e17ac2f68fa51f360264740829d055e0a9c0184099a42a0254062814d022e0ffc79e914f006a12cc19040338cee19942e9824d04a235dc7ca8e810136380401c8099045e0a241e3816b01220254a93804f00c2017c0b0816509fa3e043088033005e102410185f50a8e07a2017c6e1005d05ae01c8f95045e0f1c14486c51aee19941d5816b018a063c0cc920d041a0b447c08eed02c63e7cb568068878f01740af808c85a30994b57420d845e00e40e6805f254e057c0b295ff05a20b6ca97953b004105ae1d58f95045e0a243628d770cca004405296b51dda057c0b0816500d210240b18f81061257fa034c6e1078e01a427e81e3005f00bc1424163840617d402a94dc813309341288e8102c600cc04c4163849a0944740809903a61bac126809b1c0209447408f950ba619dc07e816b105220b44178831106e202c8b488b302c61024106844f075613c41d5824d013638042e986770cfe1b2c1b88f9d07961952227c039089e08747c085f50bba023c02781e88bbb08747c085f50072053403f85dd014a53a477645ddad16040c7cb80f5000a074401092bd0b7e0adc14c444f80720244027805f29c63e020b1c5d3049a3e541288e81013638040e986eb02d620bc8b480390cee08cc2ee86690122549c9e1805f1dda149c7c0844f03fe058c3708fa28cd3093404d8e010ba6074c33b83ab07a20f5c74a8f9d080e0dc22eec039012a5ad41d583d1018a3a541ecc3ff06e105ae01c838d216607f41068f811f3e354c02f92a7027e02441ec816a843f533c11983d12ada0252105c0551f25026e0e986690dd6082c33b809b1d2a00a412682511d023e542e9960d105220b4417880b22d21fdc0eb8f9d0e3e0dc43a983ab1f3e1bdc04c914f1f4a17741508f9701ee42ec7c0821f23f51c7e1058029033218440a98103021a00141b4807c8cd319dc0e9809b1d2a09342e982ab05520a6c33486110e3e3e5cb5384b30e0a20b441787e322d21c82278c6230bea17c47c082631f45026e12682511d0219dc3af809b033218440a98f9909e20aac7d244f1849a19dc1288e810ebe026c0cc861102a63e642788677049a0944740875f03321844b538831116620b43f1880b1052206c04d81531f3200a47ca80f72d52042c15b84b10f0253ec33e8fa7101e3e7c11886f50ee22fe2407c0450b420eac1d9838708463e723c0c677049a0944740875f03321844b538829106e3e5404d81531f3205343ab831b0462086c20481c51f011d7e0cc871e813709341288e81013209341288e810ba619dc022802901360e3238fc20f041608047cf80691f31026e416882f10161fdc38f83ab021a12c40ec83870812108c04d471f80fa001408146eb9ede09347cc469590de22cc1b8867f0c4519a67d2824d1ffd19966ba824d1b1918467618f3c8b8b0da470544099f3e09347fb439b8bbe0e260228389226a452204cc1991e79009601680250812092c1cd4025804a00b433286691aaa089c2f182b10ce60abc14e82a70b8a02641278fa51f3600c679e8f971f3212cc01887db119502667f38fff1e963f1404c80310c2119a6708824f1c011996012802d0bce178c94f8e168c23)))) (q (q (ReplayFast.packedGroup 6 0x1140278f75084603140cd818f033202ac052806906e207f410d8f670bea071441d88b3020a0eac31186250d8a1b1c3ab8f7f1ef60ff43e74105870e4b54b1b84c1094a127427286e508b901a67ba8dfd07960852027c0451ae235bc0348dfd045e0f1c0278f6700be4a9c0488165078213f416d95fe809f08bc1688ee9051201141e386cb08be35c46b785c70c1a196c33b8105100e234c11283ab012a48540488165018a0184303819b031e458420e804f0df622743b487d0844b01542fa822503da20ec45a8661009e3dea112c5f50c3e1d5c11781c7056e0c6c0a6816105560a6c79c8f7d1eda1c147bf86e31ef610f487588e5119a000cb4541059dd201542fa8837116207b408286611ef5041635a82671ee206d419e833b065e2d92034c6cb0b8e0ecc0738ee900d209847b3810504d23dea082c5f10c46026632b88d280d308242e9404f8dc63dfa015c04522c64842002c033000a00ac017c2a71ed63ddc118804f051100ae017806b000a00c401980690dd63ddc04c81671e72054c7b5802b06b604141508f6d01ee39340b5c09d1dd209847b38205217504161b391251e72054c1278e7d020a3dac58b867d009e2c4a04cc03300d200c41278098813b071c04e80510fb101a601780050062093c0348e8b03320ac47fc8fd100563d240a9809b053a3f0a04dc4b30ba2026a034c02f00561744018824f055e05ac7438e7302a60ac414e8e8f1d0a12ccb5b80f700d105ae157802b0ba2152c1588229053a3eac79f8fb91f52054c259809b81ee1f9c034c6852d1900be0028031049e00cc01780690136380c6ec8d9b1c1d026e6aa8fd105623fe4157829d1e92026c7e14069806637f401980051eee3dac1198289000a00cc7bb8f6b009f1bd47bf402f854e35bc6b88f6b1cfa37f47bb822f00720f1cb56828905a2013c04a809100be00bc303404f855201a2002c031049e00cc00283ab07620eb40b5804f042b0a9c6b78d711ed639f46fe8f75045e00e41448095242a0244a9383c70dca0594062805f00c2407c1428607083610940c782d682d70abc04cc1991cf9013e00283b1075600c41278033009e3ce46fc8f431ce63cfc113803d2be6025404893c3053a3d349d5805f027a149c7a0875b1e760ba410382bb1765013e00283b107560d9c1ad8031049e00cc01a80991ed639f46fe86eb0072013c7b682a11efa4494082875b042a025404893c300be149c0b58f66842b093c73e8dfd00723dac01a81fd08a20854774840900b60ffc047914f029a0c8210ac5f50ba201548978f93106a19fc437914e809f37f401c81c701ee0854b45814d012a023c0fe8451009e016c2fa8ee9225e0274b07421581ee37f401c81c7100e202c10180912a4e013c774809d0fc1080e41b81fd08a217d415d880c820b066c2634099806a00141d883ab06b600c412781c705620a7404c8fb91c2a3f1c7478227007a0244a9380f7012a013c77f814d013a4abcb454099853a00d400283b107560d6c018824f038e12cc04c8e071f563a1c7de8227007a0244a9380f7012a013c778814d013a041204cc4b3053a00d400283b107561744018824f0132080c6ec8e85044e1f6c04a8375029a1a14b5b42038eb612cc021809b1c0a089c04880952786017c09e91a50a3605ac7c2409b896600d42e887db06ea1a145ef4099896600d42e8867701323ea2002c033000a3dac15882af054e3ee479f83251f55001600280310cb6071c10a8373008613cc0f082af053a0a9c2d3809b05a2089404e826305a617d402a82031e9a3f1c7ea80350576081c22781ec840717441ad822b006a080c151886d0eb61f6407b8fbc84573d047a187050eb608aa131c05f254e07ec048813f244108ae2fa82072859026e10a800506e60a9c14e82af09e608ac703809b1c2908ae10a800506e60a9c15784f304c608ac1694263800a08541b984f3055e0a7415382631e9a026c7a14263800a08541b984f3055e0a9c130822500a200c404e826304be00ac14e85d106b6071c1d78fc71faa400c07b82110d8e17c4a0e43af842a0a9c14e82af013653821b9c031042a093c15782b1054e39cc74783251d0d026e3ad82a31bf23d04382809a85a73e1c79d83251f21089677f8ee5064a3bc210ac0050062093c0198e7d044a3d9c10a82611dd2098c7bd82d3080e3dd41b8c2890df23dfa169c5d106e217c4363865b10da45a445888db0d4643ac30f8f7f0f4210f43ab87cf0df23dd2112c033044a37f4115c20905a5089611285f5006600c41278e7d000a18341158f6f05a23ba41448039078e078c6b88d6f0ba2066c0c78199200e3ce41b983ff080e03147ba80ab242a1b941ea83c5050a13f416bc2d70f720d2a1b9c055013a078c1ad81c706e221b441b87d9225e03dc14d94ba85a300e4052952704d20b449de80c48457093c73e80390bea18341b382ef040e113c8978ee9014a549c02d95cd018a14940cc910909120382112c0330062093c73e8215806a17aa002c031049e00cc002802b006a184410a824f044e0eba10ac24f0456380a002c033000a168c2fa82251ed63e0c10a821705623eac701809b1f71089600285f50b4600cc2288373044a084c7c382b101363e421b9c033000a17d42f88546800b07f4018824f00660dcc00283d91ed63a0c1158f83075e08541588fab1f72) (q (ReplayFast.packedGroup 6 0x12ec2278a51037a148409d857b056e452cafd44c5949e13066fd8717185a241225dc44f01522942227ca57089e29541b08da3149e27f438b8bcd130a06e4916832d09764c1c52c44bb93fa2f344c288a9139e1e2439c82f5120d113e1b08da3149e27f425583630a4e113c52c91930e9e04ec4e78985094b0cd4244c1792575113e52b89fd089e273c228c2dd1ae5113e1b08da3149e14044fe83372909112e3958304888f157ca2643058a360c12214c57b0a3e54ea212c749083b16040a3953a883715342a484fc88133ad4125904c880f07bc14443fd9d2e3aa41268eca821304b408443f18cce47021ecc51f0f921dda1eac423256d0f466a690d687270e441c983f080934eb4024819c879f0e441b483e92ace49bc22243c7823e48c21e1d153099a4b721e0c46f0d3a363a1d7c61724f90eb606f849e873704c40554389866e0ae48c0437587c60f7c1bd913686e70e44235869d29364c921b8c0df27310d6e03b8617090a47fc485890d223a09741f242d38e920c3c16943258e921914187877e86431f2c3de4305823e1312028d4ff00a10b6e08f8d4e85af1f1c4fd42d38a3e1f346d7426388e6098a168c72b2c6d0ae68c8815d0d3a11cc93542a389f2313a131c339043d08b6232867b0f0a4b2c34e96b3122908aea3a9468845304ec80f4225a99a426210fc69d088e034422542198f0a0ccc10942178a0a1c5cb39421584d2099c9ef4213a4521e9a106d1670389082e38c87112601081e0a387492659036e06880da8407528426f853527d107ee28891e283370d1cadb416b818e4f6a086c0d108da0e440969357240d04262888077269d041e146960e8037005400d80e12afd041689c84288207140c1b484610722228a07cc4831ac903d600b801f029654ea055c2f3014f4a049034099864e0a2c69e407d8e8a0f0ca0387be80d3114c0db405f86d24572024c049070d014609d81b9200e05fc87f8168809f1434025c1311249010e2b092d6806703449b09592806301d4017c179273500b61a69199282100662ed86d70d1d004eae887930e120ad2002c6630d2d000e0198031049e00b473e80051ee600bc3758f6b00061d5c0218d711ade066c0c781990056004c7bb85df00321c1c39788d127123dfa00cc757008a0e6c7bf938924c658dc0ec40138eae1d6c7be8f7f054217a4383872f1eda23443e887b1063a3dc2001c02d006600c47b5824f1cfa00bc37580051ee6010c7ba80451ae235bc0018f6d00263ddc2e386cb0336063c0cc802b1e720ad4383804b1ef617c400c83b302a6009c101861e809735c46b7866d0f261ebc7bf40199bfa17c400c8ee905a207f403440198be237f400c84511ece198402f88e50122235c1d5861e803317d4103820a802700cc018802f005a1bac0028f731ed6093c73e80031eda01140cc82b5002637f41e88233299e025425d93c280273ce407b824f1cfa01147b5806b02a6009c0b3968b100e05ac4b0895b0cfa1cac3b6876712aa46540ec400380863dd402283611ae235bc0e8829f05423ce40018f770bbe066c0c7821f005637f40b3870902a617ec7bd86c91efe1bd41448b230c92130c0ec400380863dd436582a11efa173c14f8f3903a201141b08d711ade196c0e3819b031e00ac2a887090026012c00188d3029a054c41b8dfd254e3d9c2fa912f1dd2029402d95cd018a008404780f924c60f3c1e08f7f113a0a1c3e940139ae235bc0fe8211040e37f47b3805f04c64a9c04881f70a4a0a6407c95fe80071b2c2e78f390096235446c88b71012214c18282b70532004c00c80f5018a040c08383ff0006009c3438713115a17bc2fa845103f63d9a025c5a10c420ecc2f785f51bfa11441318f66808701146b88d6f08464b140628f770336066400c80ab014a029c79c81051dd20eac1e58dfd02a6009c108805100fa1fcc3fa880910a60434b4584b11eda56f43848f7d22e60a62016c02f000a00c4127802d1f5e3a247e682b11fd2366c7f2875b00863f8c0cc8f45053a3efc07b804b1fd61be414481fd044e21440a98e0a80970ae415d8fd904be3e22021c24f1d1206647d7824f1d12366c7f286cb00860ac47f48fcd0eb6173c7a2804b03c20a742d38fbf0e0a03dc0278e0b04c63e242fa82070449013e10882148097093c7448faf1b363f940fe82270426382c0278f88805b00bc018824f0066012c33982af056207f414e80991d063eac7dc8f3f1f5203dc0168fb1042e3ecc11682191c063e0c0a98027041a014c3f8880700fa04241d584b123b5085e07b87050b9e07f4365875b042a380c10b8f830bea089615d8621051e44ec46a42158eb60852016c423005902662f6829d0ce607f415882af049e178c114821301320a8c1128dd91d0e3a2c7478e731d0a08ac73f42a39fda3f3c7e08ff31c363d1c7c5822b85761d6c0a980f710a108962118388813319cc10982290bda178c14e81fd05620abc32d80991e923fe47e18e0f1fa23e340a9802701ee173c10680530576237c3f8880710a201f4084848508f21c5c34340998ce6084c2f685e3053a07f415882af0d96026422884f11e763e147c38215876616840a98027040703dc46a88090205026636585c703fa17d40278e071c2a38143ad806984064e42027c0992cc500be0028031049e00cc153802f0b8e35bc7b58e7d1ee6) (ReplayFast.packedGroup 6 0x864186816b133d10a6199848882d7113c0b88219061a05ac54991930252459489488bb21be0d846d18a6882d70cc4227817104320c343d4846f02d62a2a186c7890abe0c34214833102f246844c1813708a227b2214c30d001e007c00e801719f6269445d919124f611444b7430da32604a41b184ab0a4e1d3c007801f003a005c4c1896f065e46fc67d421982e2024c227893502f208643c4855f1b6a25ac3a2830d117610a489490e112710c36a64830d0b1510a61a295308433024c4b141718126113c10c817112c6157c0b887450986252421488bd22ea5a4c2a4895688535324a08830d927e117c2378d9d12ad0866049844f0b7616fc10c87890abe1e4c5d8896b066605fcae3856f0ae225244a1850108c60fa4ad59465288622ec49c84d9068605742d342198b02024c2dd85bf1526258c3c98d7313d649ec49691bb04321564ae34219889e11c42c541718276464a0b5c44f08d2117c6ce8a3481eb15d444284d12b9d024e049844f01ea05ac18683330f1221242148749043213c417782fd0a6a05e442c8db302e2477414589150d3a26cc0f782e914de130c274864514c2151c3be4535866627744c644f186661e249248351230e263443384cd2435086625580f5012615ec227856b1c3205cc0b5830d0f1215d410c83e90aca08b4278899303164452278c333244643b4442421981ea024c227816b04320c32214c00f003e007400b842912de1cc4ab542198a6a04a410c873b1301086610c84c58a3e1f348c44219898a264c34e8218898b0ccc412430d820626920b5c5bf012616ec07a8793089e571c2ac856b0ade15c48ab816b150a29ac52692cf22a6118c4f688c7084a201429184c5146e35848ce92e502a617f20b5c44f012616fc2dd80f50f26571c2b5878902d621244ec819726a105ae19985bf0b761e4cae3856f0ad6455c2b8878922a64b3c90088bd0e6213648ba816b2b2a27320b5c8c710d20d4417e8147118e21a41a882ef117605740bf8343040e0c340db89ab0a7205aa07ac44f012616ec2df80f509e21e2c199899f0f2605fcae385590ad615bc2b8915714fe29a452590df08c60fa445d9465288605744f584d90686169e22281472685146609893d324f513c60498a92898b05fc196832f13da051c21281b70a46031c51b941b137a12ee187820689131e2c34e87a681eb46dc89488bb098603d453f90df14d103d622780931526147c2bd84c3236e209c4978331033e05343c592cd0f4e122434e80f514d20cc40968a8b05a6233c4dd44898e621d244f683330f49024e0498103825a260a049c74509761224214844f012626343e48e9b08be147c3a284c30616261c9e6877f0ac61c343068bdd123a23c42628993232a46244bd81031301131636983450d3256da049c745085214342af9153117a45d48d3870d0616024c92987c728e2264a049c74508520d842af850d22a622f48ba91a70e1a43944c3830b117e47642bf800f002e54ec291897b28fa25b404982fd00f638ec259815488530534007801f003a005c0a58429098a25bc967898c898b0cc40bc924923ba0bcc4ec448989761d142bf814d003e005c262814b01ea10a428c89eb065e267c53f848914d1131625d844f003a005c4cf812d0662459489488bb098629a486f8a7f0f92038406883451e4512ee3a2814d089e003c00b84c509e212ec53f89eb083a148c047854b146a11c403b84a3000112ee2dd85ad0a961a3c27884c5089e12ec3a283490a96169c48f91bb0b8e437c4ec45c78a0e1d142278147083a5a6429180c70946454c2d08a2b2882290403b83ce8b4f158c3c4879b28e243445a685a1083a168e29184a28b430d841b285710859152e3a2854889e3113c25d82f3098a13c496785630e8a1ab4430917528e229bc2a4c7c7236913c619782f3098a113c25d919d14fd131628f87c927e512ee2629405098a12ec5348a6122ae1d14967915313a222ec0a3841d077e0d1c0ae85230aaa56dc51281b70d3211a496844c589761d143e48a6914c2455c967915313a2231c20e88690ee6081c4ef89ae8977146490c444f889e13c452c84bb098a29543e4857b0a3e1d14214812913fa0d849f9898501ea459440f8a5722ea468c1858a4f246a151e3868bdc898b13c452c84bb089e251c4fe83610602151c4c281bb14ae22a44e78739234613122a3c44f128e58044fe44f189e2295a29ac749085113c625d844f128e27f429a8547149e152448a891b124246444458869287a13c44e78a550e92147c20e898506720d422a4c547149e158c48092cb0e2e295425d851f089e251c1b0800f002e15ac33e8a530f9a482c8c48a23011e28e403b83691c9d151e1b091a3097514d6227894713fa12ec1808a550a3e0bcc4e78749083a1cec4c244bb889e251c4fe8a510a1a12ec52c8a5722a6231c43484f386660d4a278c3010e6a37ea25dc44f128e27f425d8a5506022944286836114ae157c8a988bd118e45d443486ad234e273c3868717245e293c2a19666897729443a2844f128e27f428684bb130a295c8a992cf118e273c4028147083a0d1c2918a2306165a6406384832836081c4d644bb889e251c4fe81790662477452b444f889e273c278898509764b3452c444f889e467c52844f18976113c52885210af606f409d953b09e2273c3a490a889e3))) (q (ReplayFast.packedGroup 6 0xa1c1a480011aa60a0a0fcc06b00ee254404b898d037207e21b5c361217a0da4530836b00ee368c4a8436b86c242f41b48a61001e005c7288da3011d086653b800f0b6a16b400b86511366024430e80791ca1079e25583630a361d3a0d4d21914c103d604683dc81af0dac07a80931426113c06b8a0908e2079c50f81a90432132c45d919126260cb491642198e6a1e2c2858471135224c41b08359001e0d8c00b893d011a0c0c03a9587117622fc8c8888b250a47643d187610ec6496492e81550d421a7c306861513e21354097812b00020f8424b851713ea28042568711020205f496341e78126284c06b8a090a16113c238836b0b0203d44d4836303ce161c45f888b250a49644f88219127a0c0c9fa93e7025213744e2875111fe286c6fd8a00843345dc1b540d78126284c10c80d7043203d44d4893d00ea024c5098303002e003c046836b0b6a16b421281bb1152283c326831b0c3238fa10cc21906d703d44d480931426113c4ba80d1006224f42a48a0906d658f450f436b86d6284a2a4c0d1006224f4255836308e258bc265833f067622fc50f89c5250a1d3c92c852513e100c62898303006108662dd85bf043113c628b921889970d84a088da314010c361a396a481eb024c22780f5141e06a42bf84cb09e224f42c18a1306c2003c1b1801d002e286c3c4856b0a6a28042b185490c1a185c4f8851d07b612544fa80970cf60c344ba8d5b037603f44b845499426286c29a8a010e2e158c3c4851308e61e642a4891f12361474441888b25f627c22a4c5130f32136c48a873109b21ce4894815d2a7624244e2814712e914d628a921889e3035c50944db8f3245d494944cb81ea283c0498a090352113c1b084cb0d32136c5008da3127a435c45d912908c625d41a487d72432139c3e144db941e284c5048473282222ec45f91291116136c49e846312ea0d2450d87d7255a56dc4e244dba58645dc4e2897501a259ba265c44f141e11cc50484cb1402504446088f11aae286a265ca13141211cc265832b2432145c4f841a9889e283c23980931426287c3c5869d264a24b48dd81a92b0e28220d4ca0f089e024c5098a1f0d3a1e2c992892b113623c419589f1125a38b423984f109b614d40bc833f01a206a229ac44f0126284c50f869d0f164c9449588f1065627c4988897489e3474422489f501a2498c0dd89748657185cad140f58126284c22780f5143e13c405e856b0af6003c255801706563862278ca13143e1cd4504850b08e2287c3c585bb003a13c44fa855d2b56510c45d832d067a5acc14389c50d3207bc124827c89e3287c2dd85bf0ae213c46d4893d0f2655acae3897489e316ec00e824908e227c40f3878b28865324196833d117627148c8828703de49fc3d144c986c20d8c26440f581ea109450444c98a3a126cb4044258f96113c00780171aa215ac49e920b13e2023c2368077084a27d424c8e58884b113c3e5856b241627c423683911aa224f41038975081352b49f9420782f2081a186c17308a20caa103c12d2ab503d6049844f08e2079c07a8da913e2286c50983610f12528c45e91751b46586450040f583ce113c238809314260d841b1893d257203d445e806b00ee27c432383e107be145c24b8a0113ea55cc50d41e78abe286a07ac93d089e11c40498a13003a005c95c88bf23b20e744e2830728fa051c14380e125c503561a383bf028e5a8a049c09301aa03d40f384c91436157c186893d089e11c495c88bb2252081c4e2937d12ea152c2278093099203d449e8a1b0abe11c495c88bd22ea5a4c5074207861e51f4103812912ea05e49f4430d927a113c23892b9118e20140078017011a26a403a9101138a000416b84a30a4603c421280d112e9079e0f3844f0992024c06a80f5081216ec2df89f514361e4c2af93fd061a25d20f3c4c9089e11c42ae80f5012624f495c88bb23220354204850d1b4a25d41ff800f002e49ec4e28749061610940a3834305ce081c291828b011a26a424e807503cd13464b180771469132606a8093141105ae068878b08e605aa204c96b150a11c42dd85bf098629aca0888bb22521e4c5498409149a15c4ae389a508c705e4add440988e2504445e88870ab6434a186c5712b8d05c6204901a81eb03d406a8093089e0d84504847102e225d409d8d990f161cfc19e8da3140214046df4171941211c419d962e81eb149c06a8093089e12ac1b1801d002e28244e2813f0e9e35cc2128d992a1625d4070878b2a0e03d406e89f481eb15741f484710aea05e406888e32ca6132444240d58126113c0b8830d143615ec6b989c501a259bc411889b103e05e43c480d513ea0fa4233856501e903563c4857b1ae62714068966f098a283c239816b01aa287a0b8c09302e20c36186897482e3024c2278171143605e449e87890aca114609690f882e305e40cf8093089e003c00e801701a203844fa84c5127a283c50d812d08e61e249f4816b143e1f2487b808f13e201dc6fb416b904e24bc411889b0d3a0cfca8184488127024c0b8817906624a2c227409382d6024c5d88951061b147c2c084ab0ad605fc9f987c91c3108663c9856b2b8d05c6227816b131a024c49a81711326005c00e800f003e15ec6b9896f065e16ec2da92270152117c4d286c306961a747ef41718f9a35420b5c44f02e2) (q (ReplayFast.packedGroup 6 0x11244ae94cd01522a24548832b04c6266a224c0d7012600d422784f114ca2a3c2b18449122a24848948869236e266c0dd93512d42279a224c56b151e1e241b083650f3619dc22484ad092a10b2224c1bb0f56498c5449469148d0c163c5833302ab1a74109403582aa024c01a80d7089e1f5c182844908d229dc51891b3151e11bcb2494a288d316fc2d681550126035c01a87d7060a1cbcafc84691b8a29fc7538a6088d316fc2d68155089e024c06b80350fae0c14224872f2bf20d842378469146a29a430b94112182433c45f84b31eca045c4b1830128b111a6227809301ae00d40aa87d7060a112423795ad294911265178a8914de2a2c531846928220d6638b8cd6860b024c227836106b228bc5448a6f151611a42af94a3117622f48c89175274e469c546870d060a255cb0092cf102a264c5a6877513690d66049844f06b229dc5188a8f08de4c2ca5143598ade0d6404995f9089e39e44a8893f1b9211a425190c686b3024cafc8361060215bc1ac8789024a131c3868449055642aa224ce571b890d661808a7f1c3a28d2115d0cf218a16547fc42078f1215d41f4822a82ab15ec255856b02aa081c0bf8e18865706ec2908358840f055401a80d70126113c103899315122a349d3892d1c5a2592103c15501ae024c227820714622a444cd839108d610a434e892b11360344224420782aa035c227820712f626949d3869d125623c4195420781ae16ec01a85b502aa1b0c04995f9089e11d41038617089e007400b80e1093a372c4b5449d8c2e06fc0688ef888eb28dc9d3892b125a226c7169363127e489c22f91e082ab035c0498155015224fc51885130a6a28d451296010e2e2f744bd891b037622a444596291391055601a815501ad102681b8ee3049641a20aac0a9012657e40078017011e05540dd93510a6a0d24204896312ba255c4a489391b921c5c17a832f1945102603b8e0f1c120cbc5a6861713cd0556054800f002e023c04995f9089e16fc00e85ad01c214d43978155040e266c4cf8993130e01dc30b87171cb9081e8db81899046200423680771c9505562df85ad0e5e57e44b1895d126a255c4a480d11b921c5c79a403581ae024c227801d002e00d40aa81890812038405487cb0b7e16b429a872f040e258c4ae8949126a1c5c0688f36840f16fc2d685350e5e375400780170152023c1b084751336081c2368077025a034424c8df1269d11d600780170152023c3e5830108ea58044c380770e2e3982204c7cb081111d600780170152023c1b08a6909a204344cf81bb1eae382c1b48a4a831315ac22780930b7616fc29a87932b8e06242568475093912b65238a8f2ca2266a24ec56b0b7e16ec3c995c70b06003c00f801d002e127452580972a2d12762b585bf0b761e4cae3849d13022694a7c8986893b160c04b8057037e250a0c4c56b0b7e16ec3c995c7095615ec70c853506c20d9424c842f244e062424e895d00ae24d224ec47515221cec4cd4475ac02267c4d2836b130d10960639006840f0e44523899b08c2081a1b5c3331e410d6609d90a882ab00d40aa80d685070cc40d2c17901a202fc3094155812628c42c1815512f6025c5108499244e580449f4155812628c40dd935113920cbc0aa87cb06923f820aac56b2b8e1e0c3028a36806b00d45158093146228d43c483611cae1c3438b812f144900d601a8155089e0ffc06b8093093a1424ad588bb02ba46441f48469072211d40d241f986c204bc4e841a5801e005c54795cf274e267c5499177011e13440004155806a024c0d291e5117a45d452587890abe05520d2c09301ae00d40d281f884330d143a882871ad906962dd801d0492113c23485090126163445f88c7250a21a49bf81a5050e08641a989fb065e279c92c89a6834b069422784690a1216344638805117a45d445d815d0d6a15c400e80170502031c07094d122ee14dc29682830f3619dc0ca930e84331be437785a0834b113c23485090b1a231c40288bd22ea22ec0ae801d002e000c0d28219018e0384a6891770a6e14b43cd8283a772258a10cc6b50afe15c41b284ab0506168498786f904310a0e35a857f0ae20d841b284ab0dda1bbc21782198502063c3db41a580063fd40d2900083f315c41b0836509561f4416e8e19031e062c21a842f034b1bc47dd41558f321c341b08a470e2e28ec097c1252b1500d60fc8a41012629dc22780d7006a04bc42f88632322222c94293a724b22a144d992c313b21ce417a8a7f043237ec530412f889e024c53b812f02aa26341988179034a0d3c22b882705ea26cc49789d9274e4b0c542415594ee0dac199968f2c422762097c0c701a208a44c6412b865e591201aca7712660d644a880770256217c431803523224a148ec80c7274e49641ce8a85136656e44ec412b94ee21ac4a8403580ee0c04236850f0722217c431815d11164a148ec8445076e481c0aa83ef025e04ac6db914f006a50ca10cc56d1cf107e60498a77089e035c1b083ff08c2127410c81f905060ec4143908286d745dc5424283889e024c53b83ff093a1184007801718a211841f4839106d6573c141898c86d7143c1b08899250a0edc1b48da314c10a0e09d846107d20e4422280c7203d07e623083e90a1e0e441b581f9077621ec0ae9191274a1114ae793a70d32031c4c68a85061a) (ReplayFast.packedGroup 6 0xab60de914a841b1e2c1998351230e4f1c43341ff870e115c1c241ed862a52fa0f0c5df0559075e1e592fe83ab2d3456f82fb1929059601f962282c3176c374864e82bf20d4415967481ef0834b3a409b89c256ca02ac201051d008e37986e70dba1bd407b80231d76421c0728f1a80471bd436e86e70de603dc0118f191d72094480e8d5501c61f72011c6f50dba1b9c37980f7004639a41288f051aaa03a46f740238dea1b74362802301ca3af2011c02301ca3a841358ea5049a3a4c6aa80e71bbd008e21e865900aa17dc14786a511ca1f7c43881ed056e03940fe809b0bc2355433981e11bbe3adc01181d68137351c6a481fd1d2607fc10081d51d66377c3b8831b029a05940b0815f05360aac2ff8e771d623afc1e6809b1d6d0a3e2fb94e72be21a92102ce6701ce3ab207bc26f04e603dc75d908709a240846aa81eb81d238c207bc0f709a2093c806904f1aaa03a471040f79d7a3a94750824d0bee3a4c6aa82af1bbe39dc14e82b1054e3ac475f8651057603dc382820503d644f41474651a74641ca326c61318e918e686f8b928c4312a4ad046158a06487a202c5710809184e08c8cf286ab0d5469f87a68c233d64713815320bd17ee83a8eb68beb3acc80c824b209517be2b5944e8bdb0e149e8907e8bd71c5c06645e386d23b5a2eac31723d9100e23b84028b4f158c2d341598a260562227c565089d17462ea8bde8b7314542dc41d78ba2075a1ecc74507b1006633180188bbb1f2482045d39b42007a2e3c3071a9516fe28792fa8b771474b1944038a0a100a2dac47323c116b600495e08b4f141491f40738a0e01ca2d0c47f2a71162e23f95e48ab314348dc45499eaa3d4229ec5672af114de3d19209221913c641f8353099e18e226ad1bb28911346128824b20a512b61588f52895715b457b449da7ca425223ac1cf028211d429f801701b2061a23ac1cf00160074057818688af16a40058248889f119c86944499f6e3ed43638fb287bb3b84864825120690e9e5b1838996b61c5c5b043618d823d72195c3490d82037c8248f5d0f5a1daa115c7170c2e08aa16ac4ab1c3108d644c892906e508ce39c81311155087eacf88bc83f32f8496541a988e6087a07ac0031f6903b605f8edc81af231c40280ec812723ac6ab40418c3649a201ac12d21e9007e06b844f2cd2007c07a832b006a024c02081a926a2498c4c089930b7616fc2d68535133e1cbc34689870e2e57220d4c0350082147407a832b01ae024c227836106c606ec0df8993126a11cc18081a90b2a0f6c1ee95fd046a08ccab141a9a1ee26044c985bb0b7e16b429a899f0e5e1a3481389868083007c02080f5065600d406b80930b7e16b44c6814726a206e44a882d50602145c9158a61150a0d1c53f87d70e5e5a64adb871704d2425200fc0d7089e59a402080f5065600d406b8093001e007c00e801703522d344b789d90a3a06ec29b926312722734180956113d506a602080f5065600d406b83610e720bd40d4899314de06ec9318a451516468c2b2847514c506a604980d7006a0cac07a8041065e0bd439c844f07120d3c2398863111647640fc83a714fe13446fd84ff03510e9e17a851d03764fcc29b9263262215acae381bb0b7616b43d787b10d1a3f2c7d6865310860c6a0fcc36106c626344d2851d015224d493a849d0739010607a832b006a035c049844f001e007c00e80170a1607e423880410a4a14dc2c688bb118e21a422483a72c4225ba224c33128410106238850b0b1a231c43484490602010427889ea8083157c96782a5008111268568938874f003c00f801d002e0cb4197922d12dd07e6195803501ae113c0fc85251b4e142c238858d074e231c22494c3134907e60fc853d12c507e619580f5006a1e241b094471cae22f4386871722ea1354b498a6281eb0cac01a80d7089e12ac1b181f901ea12b4292874f1b52142c238858d074e231c4de886908ae112419889a4895b113c06b8035065607e407a850b0a9211c42c683a7117622f48949175095a145c4a4855b06da258a2a4c0f50a7b035c1958301089e142c23892570b1903d601a853d01ea07e416a851714c2035c4a8832b060229fc20ec5632abe0db216ac0d712a20cac180844f003a005c9158a850afe1d4420e953b131a0704070833101a23bc416a8ef28a7b07e4195803501ae12ac1b18525299a36a43a789b3150a13ce17f922a83f30cac01a80d7012607e42798525299a36a44ec889f0a6e484c4c645378b0204ec91683492bf513ce07a89d912a25814279447588ea0db2279c51314fe134639c8361215a218c44596291bf61c3426a8a6083f30cac06b844f0a161344238858d117a45d44f587890abe0db43cc870d03f113c619782f50a16466c2c644d58a2e514a268d0ad10ce46ec238958689971c5c26d44c98ace58c2256c96b0afe1d44a9d841d0252459449a40f586c2003c1b180170a3a132424d80f4893b01ac999447585ca37ea234c5250e9d0cae04980d7065629dc01a84f114ca437c463886908d213cc54844698126035c1958a77089e00d4234895d09e2299486f88bb225246dc4cd88c710d22a3c96789e7028e0d5c17782fd28fa26da234c4f114ca29dc2ad850108e2161c4638471089214f44cd444982fe04ec91681b9035e0cb4063910a8657024c22780d7006a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243ca0a497b8e720bd43b049718c8e300a1c2c569059a1f3c1c24761921e1d821b9c69d0da623ac0ae919106e525be03b8079157d0f5602283d4845b159411641ed8e5207b23d4c7490f511a1e17f8686895b0abc256427184de09c208ec51b023905462878150881f1584207439386be0e4a4b6c525208516fe24285be842f158c10b47ff86c61ffa119c5130465058e2e6816292cb01ac8054961839e36f2084c46d0211257613f8eee878f483c15583c692b70bd41808a9692ab031c06894231a1d252641982b32389251e2368000927f183433b86fc92730cc4555428f887a0a3a49ac3490ca124ce14f82a12c6d1cb63969224926301dc23680f2924b0aa449244ab824e12aa492c2ab2c6d195632a85c282df0d44177816e88c30fa4230490d96520bcc629490b970e0e445b846bbab362e1a328c6510d751cae03a8e0688c3118498242db862e1cac16d411d823a12aa484c34528aa40f435f42dba4a60b6a482c07517f5112e24291f885b71cac08f844b062e0b6c61e94bd0ef123fe3a4830b0ef923de25491bd11ed23f617982fd175d2396333868e879f140c23083ce91c70a1c5ff48df970e0b7c5be48db8d6e22c246ccde324c12356a6788d491af1c3496c48d58e92149c9c58310919f12cc2fe48cda27e10c2465cdb310bd22e63a496b0916f21548ef429186860b9c175829103ea0dba3d1c2f30f4522d624283bc916710c42198379265d1b46239869d05721b42458c48b25a522b619792608973517c25c48a395520bf459f489d84be08f2414c9f710c9027604e88292ce922661b48b7090fb1404b05487789164aaa439c2f3294e518a438c32f2c150bb614d82ec90df1d441a38d62836b0d240da8141003e061a0dac34906c2037c27d81b490db1f5c3e14859abea174a429d17922a5214600a800d011e440a35fc6c1003e1afa423d1cb271d210e19a8137107d20ee1cb84de877f0efc2aa936a906f5594a38483583e2472a020c46b008120c6179928128c520b648a879a90570c2c93c482580ee11b407840eb85fa01d41ab909101d51bf637f85950df9206e2368c76902b0c1c04a480f8f16084a405c7d70335202679f88079ebe16547ad46bd8b4255244094591a77a0e7c9f886bc883724549654235890a08d4942841a88a7186492e84dd2aa5106e2898077247901a61a381470ea215fc24a806926d644640da854f0aaa114c1df858f09f901a61a381470ea212542ca8591077e066c2aa806908351fdeb008d1e8feb13649a647f38e8a532c6ae47f1890a03c23f3c16b12c91f8e068839108da4f823f0d37d171914de34e85368fbf56a449344cf9b6622ecb4d84cf099a4902188c3110e9239d23eec00323a51f6e3608caf1fb51a2603b85fc8c031a2430047bd892e58b23dcc4fb09d20c54322877c8f470cdc2868351109214bcaf742a5854a31aa3c0c0e91c911dde2b581bb0b39024e9bb869d012517760d881af089b09947dd42a599be113466c877719c21e8c5bb917715f2157c2ee8cdd0a96336c15282f305fa1e0461145dd8f462ddc0bf877719c20cac668844d19b233ec463886922ee21ac57c444d8f462ddc3bb8ce1069205fc2b581bb23ea4de42ee93df184613a427784fb19ba031c06993f30b3242b4226845f10ca1f1440096130f6f009407747778eee308c3db878519bd1ede3d18b770c0a212466e8bb115f11ea609f83112a651e8e66f87a3253633623d1c7b719c21ea4611833127621e8a3dbc77718460ce486d92868eef1ddc66f47a98f522be43d6c2f324251ea619a80a919b2463466f47a3a33e2be23bbc3330eed1e0625d8bd88eef1cec5bb86c723ea33623b9d18f0ed70bcc8c2476785fa01d43afc353230e218c26e84cd251d0b868dd879485bf113c94b9460820b0b7c17081048ea74d64299935c8e9f1a743c285650cf60fa4b598889122a531a3a6c33f09110106288807b00811c2e29081bd027605a234bc5bd0b5e457a1fec24f1c810d9634b905d07fa092c814436386c60d9422a801e8c2b158430a46ab8d6e007c35545c18aea587214bc5c10e9a008414b870a8e5f000c7e94187a73e061a23bc47706d21042390d5d323911c7e7b596031d051c4638890248d931b2438ec71d04a25af238ece93049a3a92384c70920351c663c58179067e4b249b14711a0ae092c7604709a0fa0934826470582f24a249be46eb80ee2cca374c4872826435a372c4870da91b4647586d08dc315ac2ce46dd8b32167428f87ce8daf11fc33d865681af035ca0846cba1aa04b497646c9a042414c1258eba8d8f0d4c42f8867078746448dd83c28d870cc41978b4e8d5b0bd448787628d4b1a943569013049e3a62356c251049a3aaa352ced1205e092c830469f8cd22ab4343469787fa093c12890108d2b064c86e468785fa0bc456746838a461d143e392a88cdb051c1a193a08cd319a45578aad157519a63348bab05f62f12334c2f3155a2eca332d1950a460aac3bb46618f8a1b8c3df465b80063a347d0824b1ef1195e29c853b20b2104a32ac72d238d194e984946b0a02141c58e46518f1e1e4435f94948bff07340e7827c8347068c4ea447b88f652aca3445e182f251da268c471186d115e0d189e8879b2e842428b72870f121c5a64385837a535218dc13b037a06c215dd5430d250ade33d95d928d1) (ReplayFast.packedGroup 6 0x3946fa82511bd90ece16c846715ae2d5cace8c7485b32b645ac83eb18d10846631847918e10826a1182cd0a42058c631820588da31f20b1c61d0bf20c0c56a415f9bb6379c1268ddc81cf000c708405388b213942a0859880531be437a86ef0dc61f2c3e6805300520ac433983df01ce058c10292270411039e33983df055e489c1d980e705fe0a9c0af40e7a44e0ecc2c1861d01ce06540dd843100ea293c37540e7a44e0eccb1b82d90ad6166427284e908b6401c07382111e5a3b9c2598f24876701d403c8af08423187403a86eb01a22ba2073c0e71dea3b942598efe82bf428c0738f1e8053014c37c86f50dde1b8c3e587cd0052057c102819516ed08169a9820501ce3be20f4c32d1e4100a602986f90dde1b8c3e587cd03d2058c0149353032a2bda0b1c163244e0814104c1bb0dd6082410792a11575083e1e98acd157908264b78bd4840b15ac913859909ca13a422d90070dd63bdc0688be317ca0f4c5f3416387662f545e98bd1244e1acc1e98bad23ea1baa014c5f10d8a0eac0b19353032a081401485cd291908165ef8f0882c717c436280e726a606540748e631cde1734126816304ae08120f4c1e9041e1be437a87cb12ca2ecc12f902d041208441078f7484131be43779353032a2be20f4c20f04121be437787cb03d2039c780825f1e0e3ba4108d2270376287a0f4c0e71e1a3c0412b8f0326a606541278e6280a71be437a87cb0f9a014c15882af0ce658dc1ef821103d22f1c5e28bc9177e2ee42878563099507a6547807918ba319c0f48c62842308446a08bb907660ec485f421180f208442fccc5d18ce318c63282018ac61c5c282891683d3158c02ac5050995014e37c86f50dde1b8c3e587cd00a6057c5e380551e4e430c2fc8685177501563e687cb0dde1bd437c8b3300a61b1402a80e7032a3be20afc15f01ce430c8188965049a095c832415f9e163cc4100824d1e22095c78a40538d8a1f343e586e30dde1bd437c8b3300aa17c45f68bd900522fe45fd8f29049a3c4c12b8f0f00a6057c0f44bfb87662ee487e8bbd08ce2eec0ca926297f32f1c07385f9177606543428fee8bf3508c5de80d1166206f43d585f897b31f343e586ef0dea1be459986c500aa2fe43e687cb0dde1bd437c8b330d8a2f6402a4bed841e2fb45fcc1951dd12fb61078bd981ce06547ba405580aa2dde5bb8bd901ce39b41288f3097b3430c1288eda96ef3c2c073903080ab17c45ec8b77040a095c5f685cd00aa058c79482511cd5058e1d980e90c46399446980532c1101565e380e701c63b7475186590d0a01540b18bbb01a20eac59881bd0bf12fb65f68f0901d2398a5f6c0e717bf038c74e4b7796ee092c1268e6f01ce3b725ecc20f04122ddc5d980e71e06095c7804bb3a02a095c4b24b7795f2039c731824f1e192be674e824f20652bde57b8af896671be43718b3315f2065477e4b338dc61be457b80e7032a3fc257ccf2b01d239c257bc0e701c63b7a102c20501c603a47894aad95ba0bec6064a91802250da22ec06108b92a3e03c8c64951b150c8a648478a864d222a2c5452751099e319863f00fa099c42342c185822702545c0392b050a16114834b05092a26a06849e94d74cf45ac4a65a5c2401a531c36915dd038689f8434815f22c4032c4e5201d018e05780e100c60192530c4e509ce182ca0143cf81a20f3a303c091012a149c303406380c603820d5c1ab038117e63a98aae83eb07d40a1802080b317e402c81e894b31a145114a5782a236da52ac0bf01d511ae3c5846a94a70cbc1cd4a5186660cbc6254613825a025c18094670c25293ead78af0949b01e455746eb8dd62a6c03c8a94948f0ccc9144a4596ea1d545b84a41953a11e454d46eb80ea1baa51dca051412220244ccb7d11322e420bac17518dd28e60bc8842946f2b5c04b8ae094632e045ca836916e928be54e8aa106d22a6a515cb7306d22e4a512c82b1699288e2b292ca94431a145bd4a1f943e28841998b4100ea24e2510c7531531287e1988753067e2b92509c333170127de4fb833f066232624fecb6700ee2a724fbcb5f06662e8a4eec64d067e0ccc5ab442d93ba349433f8ce6871719f43428cee83cb0ac40f241c3816a10b42198045071616a40e147938f263cca4f8c4bd0f27108446845ab8b564502338c6710f25132e39a878509951d365e1916d169917063c585c1124e1d324f6cdb3122927ae9da891a93cf2b6c38b8ae093bb19f43428ce293a346f447249cf818e31124e6c9cd164a1a1457e49cd8cfa19fc58049c9a3ce17aa4dec9bd0cfa19fc63949bd992e1a14637446595ae119456c49bb8d0a3b8a4dbc7852c6e391c38693fb123516d6894963e82d705ac34e93e90b6a137444d892b26751d4e03b807517711d3e03a8bc888d711ac288873f0ea51196232874e8ea71a741c88752936b12141b949af97c21e6a4d6cc950cf631c24d5c67b15ad26a6306955285db051c1a3875105d90b961728db68ec71ce417a87628d470d2c84f465d892e3d6a2fbc65d00a617dc0f495f10d4519562b6920e83cf1e442a181e70a36047c32a4765890a1d924d3cac306d22b121b9c61706e50e1692c8b74837b06f42908384934b141438b84b8930f11ac88f486f85ea4484b1442ed85da21ba4c2c7170c2e121494a8367085a19dcb23490f85fe)) (q (ReplayFast.packedGroup 6 0x103c493427f82c60cb409a423b847608fa075c0b126a600a43e580eb244e148408b91eb2c56126424986ed02d2059c82a834b2912549400f813d054e1c240ffc57b22b607fc026954481d702c43e5802900ae4d4c0758aab23e62dd2075c0b10f9a1f2c01480eb00ae4d4c2b5843d11a2145409289e10932124c37995df0a7a0ac41558009033a090405686eb04fe37ba21ec78506663c843ea8aa081d70ed4596830101d50ed639d8755155103ae9a98583165a2ea46678613093204341da80ea87fb159415240b18b2a489c05843c98a0a1c5c2b184b8816306ec058429786020d5c43191d9111621848ba86270a261c5c2b191451bf603ec6db87972b0212d408087370e661e1c9038681079102c605880c70326164c3e587cd052e0c040af875507fa0d5c4309175103a2e546c1963706ef1c341bb43fd818e580414bc29706c6553c5554297965a2aa419c8297250d0dde180851306ae1d84430886309ba45d48ec9581240e2e041bb8a44816302c42ca81930b2600a43e587cd07fa0c043aa960106ae21848ba881d2b2a2e545c08d832c6e0ddc155920516e90ff60ca858306c62aac04b864d27322c3c06884591bdd02c60ca859500521f2c3e6858307fa02c436c843d0eaa2ea4879861312aa116678c80e91cd110f65968aa9012e0ce458083532846217c58680d1052d0ff630683fd06020d5c431888b23b2554c26e8735240e49744b88cce87fb2cb414ac73b155102c637e86990162057e3aa80e7ac022ea2058cb2d0e462aa2014c7cd0dde1be401480b102be0a549138ae126a6318c12d807701cd0a563e680b10f96057c01486f90dde489c64e81bb15c22d840638c9b0f0a4bcc608819504ca096c19f87190d4a0a2c13082a705c5057e01486f9052a057a1fccae515c63c8456d43f7a5be451c07d43b396ca025c63a4385946e2a621bac56b2562065443b415f816200a406386ef0f96096c143838506ea057c5e4803116c90dd69a9875301cd057e39a838501620a1c014825b04ca1be437787cb0f9a164c0ca83a506ea0c0c03a815e86eb239c598415f8e6a0dd415582a713c21a940af80bf13ba10c41b385a711ce2d6a1bac3751bc10e96ab58b62870b00a437c922701621f2c572838515310e8e2b184da870b1cd406388e0834f148438582a9270102c601486f90f961f3405881a7052b09940b1428f85d20a7411e41a7a44e031c14381a718022caca7e8ba6834f0a3c3c281a7052a0bf4aa78b3c852b069c1ab885f10c644a48ec833305290dd61fe8e22852b23748c391fd1679069e553833906a6217c894919109ae069a147cbff174a2ca403a8294841f207458c40eb999e2cb403b8e0d08da11e468792b10c9902c63e586f50df200a4143826502c61bbc0639227041e0d8c2b5838516822aac4d182ff00ea03ac2898357000202dc05f88631702476443b843300960a3c0588b530a3a050c1ba43858f9a1f2c37c8029050e09940b186ef04b6489c10783630b06015c04b81950c9a10c4339960112721a921b1c3330271083e1078c0317522cb403a90f2852f0ce4aaa420f89e6083a0b1c56b03764de4274859880530a1c01440fb8ac65862029c56b03764b6c2cc40298df21bd437786e30f961f340148163244e014c2c981bb01f6083c600873b1679083e1078b410eaa2a52107c20f2c022afa07dd22700a600040dd858301f60a5c1b194b307460e145b8847916f90e161c2829585fa0a521d1cccd08f233ca14ac12d06720d4c43191d905290e16527847915fd0d8e00083630e762e1c2368b7086c733342368d0c852f014c0dd92270b060bfc1ab800110be2184431919122ea222c8ec828f29660a5c520926d16ea2dcc52c8b66852f025c309864d2caa2c02147c2ff06ae218c9429227051e13cc1c28b8a851f0bfc1ab886323b24a141d2828f161e496457a40fb80a606ec0ca856b244e0d8c87e83df07c60e841d180fb000219cc1d98b87154e265c5d28ba708ce0bf43598b7d06ae2d3c1bd8377151a10cc459886117220fdc14b91750ac649ca1d9c73b08b2343214ad1f7124503ee1f183a107be43f40298193031606ec0ca856b244e0d8c2c182ff06ae218c44591d9000203ec2798b8b1556268c2338609073a2e046db8b53151a52bc45940fb85fe0d5c43191d9012e0e94326837b051e10cc1fb83a109f2259c4599137052a03ea1d2c2ff06ae217c8c891832caa0ce43918b0d087a5552147c12d0c11014e2b592270d8a4d4c029859909d2401c1d983a50002384c7088deb0cb2000c14782571bfd0ece0008e131c2237ac21e8d0d170e000c19c82591c110e960008e131c1e37ac21e861d19622ba48c18b6880a7014c22d42099c2237f41288dd882c71f343e586e30dde1be4014858302c62f145e48209032a06ec59880971776508c21880010ce60eca104d227155e15ac2cc84e9200e567459841638df21f343e586e30dde1bd401485410412164c000816318c60844236942318f9058e0008209032606ec0ca922706c612b4978845b07f20e940b18df301ca37920b1c1630c3a44cc6c189ef0bd24932256d227076619cc256843102c60b6472d843d1be5082691388d10002383c0b182090421150687e83df26a61eac0ca80010ce60ecc63e8b6108b303446fa8ded04a2375a1d9c56b244e0ecc21980b502be) (q (ReplayFast.packedGroup 6 0x26744cf8b9308a6129c59f840f17124aac2d58590881f267c4ce857504662d447ed8307068a07bc27784f922da19041f1829311ca18d445943b9871e13644d483e2840b2c9455496772c4a260c55e8ad1037b04a47ed41a7acda2aa2066c0290eae1f3a029c4ad18cd00a602987cd019a00a45b081bb037a069c57041bd80a603343e687cb00522d840de87ab18c605fc0dd856b00ee116c6388c63190e01242e241bd8f56318c24c81bd15c201dc4a3837118f900a63e68053019a326c0148ae1244e089422f84990926318c6388c7d07d24afc44b888717d500a63e680530f96033464e8c9b0052081463882e593da5652102cc9b142212641028c8711a2064cb1b84bd10661c342f4836718c6144403b87272ad636cc26c887b122a0ee43cb86ab127d081624c856b094e158c0ff935318c60b34272849900ee383446d820483ff05e419f85770f0a06549488db3103e245444291b1259503362b5805300521f2c3e68583019a07fc5729227044a06fc22f84990926319c1d98c75190205fc11483e92a22031c2078c8a83ff327c2c181ff076631d40dd87ab02fe319c256845b191507fe64f849903fe2d940dd88d119161c5c2b191a71236222c8719351182907fe24c8c9f0ad605a4645851511a2064cb1b88330e1a319c03b84bf26362f2460a82b1082905a625387170ac6469c48a912927ae0f9c0bc812d0342031c23192f11901033602980290f9a033491381bf0932124c37681a7037e0894a92858301d6007c0df8521044a045cb1585c702d2059c82a8717027a0aac15381ff204503aeac68b62819b014c07587cb05ca0fe4289817f0f5606ec27a854108be124c22d87850aee15f42e393510199171e1528c770b4f565494b844e819b1c5c07d891f1236225444580cd21c6301a2becc5918ba316c2b28685017e565425383e90cae51d22a0c7850376058c468832d25be249c8ba80fb2b2a0a9227ac05318ca31cc03b8479017e00042498c7f00be116c644405f8ac2017a1fccae315ae1a145118915123e464444892df089e0cb456c849302c50b960dd849902c6234419683f90932058c19681bb059a139446887ab05ca1e1496f892722ea03ec62e80770932236c40d800085cb319403b849911b600042368c7e84834d9c56c40eb80a61f342c18241070a0b945b18b570d0a288c48a891f12364644448889511164b7c227832d16b2124c19e8b4301d64d4c4688b550bd62d6a075c05316c61cd42b2851300521f342c9819301d627844db85c706062cc2075cb630a261cd45ad83a7079217ac6fd8b55029e03aa172c5832b3a0e12120c49900a6090454c82e526a60b345aa84e500ee236c000846d16b10b96029897512e612642b580290f9a164c0ca818b03260b945aa8077000211b45ac83f30d6e493c357857d0c021c1cb1b83a71c650b962898b630f0a20cc5ad83a7079203ac07d814f05c9090624c80530f96090446884f481632b8c6328c7f00ee02c2120c73500a600a43e585930326150427a89e10e1a0ac4155956b15aa143c3ae860d0c3a090455744f58e6a13d22a0c735106613d6ab584cb867e0fe2075c7350aee158c991860d099502c62368e0c80a702c43e587cd0ad603ac02984f5244e08940df845f0932124c6668cf31a1a0fa42a08ba702fe08a4a8880c7081e347a2a0d2bf112e14f6443844e89eb1f2c3e680b100a600a459584f526a633348f98b2a89eb1f2c3e681bb06d7040c5d3405381d602c43e6836b00a6489c24c8493034e10da279cb71194a594465644378f0a1cec46f405389e60dac07580b10f9a014c1b5935301d61e1405880290f9a21248f991f51839014e3c280530932124c27a405391a2058c0298b150ac60cb41378353000610da279c36b016200a43e684f289eb2bfc16f8b0a89e74d4c20e873b23e62dc225cd15b00050dae07580b100521f2c3e6859503760dac233c73b16fa0ccc230d5652b290dae0c9818b037606540df856b0af61184254963710660dac39d8b7100ee00042368b87247621dc33395d086d758dc38688330f0a15ac5538af106720dac72387970a6214b433b924f161603449ea8c4488c306ec0ca81bf0f0a15ac20e88490e76266c4cb8b91169e158c199835325b2084c430870d0d3245d49658677086610c454686fd016a0fd499586c909ea44fa22cd0791d6a03a4715441d8e762a9a1b5c3392ac903ae2b580b10f961f3469a836b244e089429081bf08be12642498ccb19e2342c1f4839101d62e940bf82292a22031c68e840f88c2103c44b436b81621f343e58d3500522ca413f935323e6332a13fc1bb02df1cec5d240eb8672240c8f4885f025205ba058c0b101d6069c075817f01624d4c01487cb0f9a09fc1b584590c9a116c25c8301083a119a26bd1f3184112e657a8b19095b2724aca4459a6a6126416688d100a6058c27f826f065a1164180835110c245d4233871700061e5a233d1f3197511664688b19103a1c5c48d888b2c5247d4569436b84fe03ac0bf80b126a6116424c849308b61d541b5445b8ad6116a1b5c78506d653e4233436b86d60a92233c2df160911660b1832d25be24bc434937f02c509fe058935300521f2c13f8b2d23e6333a13fc0eb02fe02c49a9856b04fe117c24c849308b2116e092853d033911663aa8af3162e2c0458693a707d2) (ReplayFast.packedGroup 6 0x8b41038b0e845b08b43598ac691372bd43598ac2876319ec1d580491fce0ec415b471996061acc8fa8ac48c6b22441a041e188ea147c0f094f70c6a2c3cb288aaa8c6b1cec38c41e188ea19ec22f86351fce226c0f093d110c223fca4483528c6b4f3c39d8a2e88eb2c0c39d8a9c822715ac36e845f12ca044c33d86930c6a3ed4ae0819902420abc32d825908e9044e2b5857b12ca05fc16a86dd08be1a4c33e8e111f6a0a248fa83152aae571417981990242044c4e58e8d273e25be0718efa92cb259433d856b0dba117c34986352b82066483d49658d26251c4aa867d1f6a0a2418a86492b8a0664157823d04ae196a4aacb670e7632a24a3c0770cfa384249bc0771c06187470345c58f9200ac01485c50376248a2e2c789098615ac9b986dd08be17145898afd28c20b7c48f8b09112253dc53183408b8b248c49b82f30b8924de3c48937127f557ca30493799de473c2e2492393ee245e1a9878910be21848ba946119de36cc5bd48dd926e06d244dc88722ea32ca44bc58b15a521ee0bc833126ea4a2c0638c1b161520f602b947915fd03360668b2290372c9c6648131294e481a3d7d2630f0e381c03b8b6f00ae33123c3caa500ae2c8a3b5c3f30916491495886dd0f5e026a3b0ccef16f61f2402b8cea866f50f419b876a8e6f1a742398d568e6719ec5114723837e43c238cca9f045a2a720aac155153d1c1e92194688dfb52244378b52805700ac0df802926e64262371c8cb06a117ae8c883430f4a1cc499a45d188e65a0a1bac33305720c3e39d8b8680570dd40dd830f005617442f587c91152314c19786af837622a4486835110ca2004629856b0736332c28e859908be19660dd834926f24f7c7e58fad09f6031c13480ef0f8a0aa405b952a8bd700a42b581bb0dba117c3e7851f0bd6109468794f7248a333c67a80771c064a7c33f8e10884b10941798658884b06ec1ab886310ca476440086af24c6333c4128425240d1abe2b581bb0dba117c31a8cf48cb347d462b46358cfe1a4caab90930c3b0c5414445eb82fe06ec2b583050bd253dc2f582f305fa0ccc3c5835310be218c432919123b220043d284dd0c3a01dc0fd92b301e518765e984bb183d17ae0dd856b060a17a4a7b85ea884b04a421245eb86ae218c8ec885f23220ccc3c5927b230e1374266815b23ea55f22f4c78b109247d461b45d186ea0c3c01580291a5e1f2469985cd8f1621242e2d1f516990dd6187802b06ea1f242c8c1031749162e03b8e108a6713ac9694375861e0dd4214c10317510dd601487cf00560dd42b584290dba15ac199878b0e760d4c10988610d3a130c4438b891726122ca7b8b7f16e619fc05f8476885300a43e7802b061e0dd41aac595032a062c1aa873b16fe03b623f869301d90d562b5857b0a3e0d5417983330f161cec10988a316a21a6434e8749171207b495592d309d623921aac35710be464492483330f1610a48c383551712137434c93bd014e2dca1bac029174234bc3e4873b1a650c3e015802916521f2422141d38a3e0dd45808693139a2aa419c8b2508fe02fc1a9909310be2184432828921b620f44788ad104aa162c18781d30c1a4efa1bacaa9164a15ac2bd82630e462c3434c848b07e649144588375032a13ac33382ba88872cb42b5829503761b745928295037614cc493888708be110c58083330ad6130c58b89cd017e1b4423b8b0d29ee2bca299d27b26a22b42221c51f052a06ec3c583330aee498c9228af3161a1a7415c84890722217c493892912560d3c42b889b088647d429c853315a20c9c39f82bd09be130c2818b168a834d445a640cd954a025c57e402b8052033434984ad0eae1f3c2bd840f097e0c04924841102fe00ac29a8515024a4da490e84f58f625a24a49402b915205fc18085130ad600ac1ab886110c64a148ec83cd194e307c65c847f0cfe25ec43984b326bd00ae454817f0602144c2b5857b0a3a53dc2cc845f06ae218443288871002104c39c86ad10e6183407e819d016e03bc06381af27be13bca0687b10055104e6158c37188219fc05f83e90ac2104a208c30116fe11fc33f80bf06ae555c430829b05560aa44438fc51ffe3d2c2e88410897f103c2c18b0107ca273423f80bf11522b4417a8739065e0d3c430886310ca221c44588f1082247fc2c5836715e61834a06834926f1103e2b58583164a33b42078513060202fc4548b4d097e0d5c39c813112f621cc197851d29ee217c43088631a0e212c443928d059634642e885612cb512b62c18595032a06ec1f2840f060249245bf842388fe03b633f80ec881f2e8404b8cec87cb2c0404b8aa8826b0ccc09a43cd86020f92066c029019a103c09291a329d625241b3870d079a06ec0bf88d1084648721e6c20506020d5cb00886317422dcc1e694c0881f03342b48029081e06ec9319409115212b418084bf06ae218c94291d909ea0f9630b8077090a0f9227ac8a902fe28cc60f887301fa067406181b4897f331c5298b4c895b2c945798ad10c2e0bd43b1832f2241103e0668029081e498c20ac20506020d5cb00886317422e4c1e68b7311164a148ec8414881f03342b480290af616542c9819503160814180835710c6222c94291d9081e58045d08b93079a2dcc20ac61700ee0ef42df440f86020d5c43191d91116217c1dc92491742)))) (q (q (ReplayFast.packedGroup 6 0x65484c856b0cfa111425084d70a522a7c239852b1542158c2828717103a20dc4bd890f123a0cb454b883d152914ae8d194eb12920d9c386911b153627ac3cb452982f259dc4c183312c4a04a49458ac71fb62aca250c69308462a74b3b89832c4a2ac40948fdb15891116553833110f620dc2b28afe8773112c0c9818b037606542b5867d09420c041ab885f10c2218c0ae9175111647643cb84530e1a1c5cb1b810328d251c45b58b37054a14a4295852d0772135c1198b83169211cc2228001060e038c76444a18cfa112c2b5810316e2128426b8833170e2e442398563000251c441b8075123a0cb43618b3d107b23c40f7830712e250c2250c69308462df2012c0f7005600a40768025056f1f3c15b817f26d642642b5867d107a1e2444d92630ed6116ca048f5509421c5c40e8d5b123603f4445819d2c52030c46e44a1a8122b2457582f50941226e3c4817f26d615ac27a889b0ac6141438b881d123e246c44a888b096a58a456289a705be53dc563489b95920a9417a832f2cba565227ac17f0ad615ec29a8515024a4da427a819c907b05fc3e790990ad6256441e8aff036a030c090819c907b1e2416f832b16150ade84c856b0cfa1e2441e8057056e2a74931911b15361214b3888ed22ea03ec3cb94f115410ade3c4847f05be0adc54f94f7223520f6553887b10791966179834e804b03dc44d817f005600a407687cf26d615ac2bd867d004a498c46f876b12ee1e244cd830106ae21844329175100203ec6558c1708e60cbc32c499b996e30744cbc563131f0cbc41b497782fe01dc2258d371c22109c472819d0b5e04840da40258d263ed41a4816327be117c063825b004a3a340778199100257044328356913703dc015802901da226c46f92630cfa040c49b807723e6384414494730c96383c30b8b910ac620dc19686c3080e0c1c9df8971853a0b8a4b2c2a9053e45b249bcb7116d625dc14b48df824a27c433e8896913715ac349867d1c2201dc44b87890206226c180835710c245d4a3480fb0549226e5b894f711bd225e09294eb0556571207bc02b005203b484c856b0b0603dc3d78595032a06ec0c580cd154a135c40dcdd32a9d1ebe84c8b2312a6255c3e7857b0f0e05fc9b58b4d05ea1ce42608b130a2a04949b487b1292503de015802901da1f3c07b85950b2606540dd818b0c621c643b0c103131e2e7c14b8b8e8e3315ac26b801f0af612a4a75961b11ca0aac39382b108662a3405a836506020bcc54386eba90e2d32318c103173e2dec11bc3012abe565207bc02b005203b43e780f702fe4dac5a6813105e608dc931845b06ae218c8ec9207198a32d4516829688b715ac09291a3286a234211bc17f26d62d341798693046e0b1c22f834902c50b1e1ab8861110e45d467f8ceb054a290c14b42378ad60494a75845b06fa067415595a70006571207bc02b005203b484c80f70206263c5cf8301052e1ebc4928b8e81ef00ac01480ed0f9e1e8434987610d0a02fc7088fb51d1a01c403a828903325714153823104363de47fb80f71f1d03b62b5802b00521f2426180ed046e0b1c2ca81bf032a06ec0c584d702aa0fd4225853302062e545c5856308e620dc000832d291201d41858749168245bc2efc2a122d914ce0818b7489af15ec1f988770576198c2998666858f147c93192450bbe135c0bf856b0dba117c9b984c30a3e15ec3188b1915ea2c3c33e84a70ac6140c1c8857528e2245448e892111e221a4b38860d0c362afc8fa831515a60cbc1a78657025213bc27d88ab0efa07b416382bf0542239481f909704be41aa32bc17f035e4de41398265047d18c619987850cfa1b44582856328e224548c8918f23ea2b1a15ec67d0579135e26191f50c6205fc9b984c30a3e15ac2bd867d0cae0cb419793791842135c27784fb112e0a240f688e48caf0d4c430917528e2158c65d839b188518c63c2884906660d4c10988610d3a45d41628c2e8bbf4dcc2ef815582aa546c555415586661e1439d81548bbf130c1fa810316ea2e2c49b82f316a624dc17780770a2219f48f9887f0512183447f82b1277d0fd63c283330e760d4c10988610d3a45d45c182c58ac651c215ec563135e1cda11bc0ed0f9200ac01482370b2a06fc0dd82bd10362c9a15ec56b0af608dc0c582d5037627dc3c48657037606540df84c30ad60af20ffc56303fd0af64248b4d0616147c1a9886122ea1cec4c88b8f0ac62f743cd870d0cee23fc2198a8d0862177c1fa932b0b8635643188b3b0dd60a2417e8e28846f130c28f937324c6491438c8b2716262bbc5848577094e0ccc2818391103605fc8fa8b4d271a1cfc494892f09be21a4094834f035e4de417782f1058a0af41398265157240e414e823690371cec55247198ad61b7422f87890b8a47d45a682f31092206a2e2c9f70b8a195e9d88ba28b8b0d4c42f886110c646448ba928523b24b7426e84cd09b21cec5b78b8f00ee07ec5ee811389660eda076c4c30f9200ac01485c5022616540df81950376064c32b80ed08e9195e349822d0cf611fc7298f632126054c14483152aad08b61528563045a0ec60818b80845b1e140f0835310c245d4a1241e18672284a089c693098615ac9b986dd0226078434987190cf6384434987190cf6362c2b2817f0ad61b7422f91f5076202fc32b889b29ee) (q (ReplayFast.packedGroup 6 0xaacb1b82a70cfa08240fc92630d263ed41448231043607f422c41f98cfa0a9c0fc8289060e03d4151856304e651c2151cc8705923172139c12d122a247c894825d26fa481c60241f983f23ed2104c58315c20e144f392630f2e2b5448e84850c2e1d2a023c0a90b063eac0718269008e326c5b18ae301d6498c0a492b10161011e0548fab01c6096c144856b0cfa011c1048693143e0634ae242099f56038c130826504b615ac9318067033a54ac39781812b7e16ac14c94e081eb2d844b88b5a80cf06341578a1f2a9a08f2023c67d1f56038c134858315c20e143c4926325622b5456c8549130e555c476879322ea03ec56d4021804a00a4010804700ce06643858adf037632642b587cf0dba109c07a861d0ee20c5418582a717862d346cf833d026249ec0f182ce81eb1c2c56f81bb141a283cae280f5137a030c060818704ca299207ac1bb137a498c9028c6080cf011c0bf81bb0ad60674012802100520aa40bf81bb0ad606745068a0f181e038a023c02900420094023856b032a1b7421381990f9e15ec033828926e60c5456f95c51b0212e2033c025004200a40238199032a1f3c03389f704123eb2033c9f71f96059c1a58adf1c0e01d403b8bc325823182023c029008e1f3c30e8025004200a45af87cf1932019c2ca81bf259a36ccb4e8adf169a2044145812d2ad61d2490384cd18c2056c03a8bc30546350a033c029004227dc20d8fca808f008401280290f9e2d7c64c8047259a0c2c5a6404793e23eaa010c02900ce19bc0238771004a1d3c30e81bb0ad61b74213819902fe15ec18a829b054e0b540c28021200e13bc8ad80f4804306ec2b586dd01be008419682731b3e2f1c5e48bbd008b19f4368402181be0364052937929720084061804515111d3e03381bb0ad6011c0bf82a9033919be01487ce87670ecc64e45b196ae5674638431b93360c6a2c7cdb11a7603a46a3454f80061162167c84f059d14de7ee80db9c223a34132896e816705e406d4067808e00a43e7802500ce06542b586dd084e02ca22ccf791c223fdc5eb8f8e816715ac36e9373062a02cc1448fb480cf009402380290f9e1dc43b480670b2a08241858315051228b422c41eba10e07ac75d406780ce0826185834a80cf15ac0338315054e0aa4144819d03f351b4a8040678ad615ec28f8066820b08244b78e8c816726f433e8b6302922b8a033c30b062a0a9c15482890d920674a95854f016619bc2d8896900ce226c6cf8bc8808f00a402381050f9e15ac0dd81f90db910864d58ae288373eac13280e39c0e3a1c0718ef083f306ec28f817f0ad615ec4c2825904ca401c27784fb13a21cba082c04706960cb401280290f9e1c8c0828c9f16ca2b940fc8595032619d440f883f22ea319ca348c7510660b1464541f9804a00a43e7872315ca011c2b5874f1c0e099403b8ef118ce0344a7b8c80820b011c1a580290f9e0094082859503f10c6e54c81a915b107e60c581950ad6130c0fc428f9b66158c20d41f98e920cb44f88259051207e433b89bd06ca2334158910483f3147c2bd8a110da21a4c2f389d109ae12142758c4f18b50416023834b00521f3c2b580250dba04140fc41db95322b5456c81db01a2137429b41db953205e40ed41f98e4615ac0fc8b6315c6052434989bd051e0664ae241f98cfa07e2147ca1f04b241ca0fcc45f0e92147c4c2825f051207b40fc84271fa507e62b5857b033a555c14f908f11c90416014856b0dba011c1a587cf004a04120edca9915aa2b6434e9428820b06343a487230a3e130c0828b6315c6052434989bd2b890526931848b18ca043463f41058a9e117c196857b0cfa575c349842124c6122c082898503b61b44144814918ee0a3c30681f883b7122c00f8181031e06344c286d1051227e40ed8bce808f15ac01280290af6268c0dd817f0636058c9bc93df0b1e13bc27d87cf13a2011c0dd8199014a237c50d8a1715c64b84ae280c31379237e0dd953c808f058c22f81bb27be4de446f8a1b037615ac069804704b62612023c17f033a0d940e5804725c128de19e8ac0943f067415783648bcf370c71e8ec907e2239407185e71e3a098411e49a380521f3c4d1818b032a164c2ca856b004a287c84d8e3901d23b1a50fc57b13e20a244d4867d1422287c516c89b2a12305250fc749266a07b4509c4ef11c926a64d48c9e9423429472080e91d9527c6714907101d23aca4eec25b06c927461f892f911c9268e01487cf098600944e88b650052268c3e789c9182a0cec7e549c9993e322c2b1856b0dba117c28f867d139251c24e8c0290f9e130c01487cf134600947e589cb8ad61b7422f851f1136269c4d4867d0ac64b2c4e4c91d11e21b5430688ff0542101c17141f98cfa158c0fc9670936f12a44e8474f9c0e01dc3a792c118cd26a619f8b62934f0cfc5ad489b867e226a4d1c56b0052261436e499b867e2a624c2c45f2ac52336466836490f315d443c4977a2da0a749df4971842e2d0a4accad712922b5246fc67d2aad1e4e34989f105661e4a0c3c141030d237603b8b7091370cf45a1416b80ee319c0b58c5a907f121403b8e3c907b4a3443190ac8e57158c4c2452d8e724a921dcc67d06a620fc298961681ef0bf439540ed8e1a23fa015c34b1fb90096015802901da1f3c07b80250b2a164c1dc818b0376) (ReplayFast.packedGroup 6 0xbbc0b595c51f6a066414f828901b645b20b5cad515ae2b6c05f8733252e11da015ca2d0055038e34989bd05de127c07182b31f6a0a2417795c502d63f744b28a2c81c71a4c4de816727063ed4144916f0c921fac6dc406381c61f2401080250052018a159c31b15c9018e28f924524c6130c9b9806305662b7c64c8c8518c231ec25385070722150415fc5770a310ace9a884c326e6076c1598c9f18ca31fc2358c128567130c9b981db02fe15ac28f82ef0af619f415e832d057e319c60a8c8100ee144417b887f1792183432b84ef09f627443be82b32b890afe33e86d118ee30242b187df24f50af60bf801f0a3e15ac177857b26f24f7c27784fb13a257147da8c0f042a287424889f883b72b945718ad915b606263c582bc80cf158c4d74063a6e6130c2b586dd08be147c92292630af6019c64b8b5f15be27dc64c8c8518c231ec2b1807701a2240cab58d371bd62454398806302bb000c9654067a6e6147c922926303b605742618067065a06a43c4867d0462319c5b28c81031219d2118c6d116b231dc6d98563105905ae19682ef2b8a3ed40cc853680cf1d242b586dd08be0bbc0b589a90cfa08c47da80670a3e15ac2bd8d79101206344e842318986272c4e4415d95ca266c0ae41db945a0d2c0ae816b835219f40b58b650da22d620b5ce0902f205aa0d4cc9f16c606a463f415d95ca1e2c0ed40e380420bbc01487cf01c60574396845b29d61554393890882bb00a40719099004a0574931802105de08c464b8adf190a3184181871700ee2f0c70a82b10b664efa118c0292132057493187cf01c622a4012802105de082411894730c964bdc15f83a3868a0e864bb8288857f3ee43ad8fb284630094014926302ba1f3c07188a9057e19f4010834504610afe6328b630c2e112c084848b18fd08c617795c5053e0b8c2038fb481c700a484c802502ba498c01082ef119219a415f821b04621e4c22d94eb031e0ac407190e685932b8c56a9671298223ba15fc029004a00840ae909903f21f3c931856b02fe026c3b5940904e60bec6098c05181219f430b807710fd09cea048ae315aa279c5608adb0f12185c39c83a2846342640fc926304361e4c11882fb005e19f4609423195c62b0454c867d06763f7210dd09903f2082410d82fb25ee304c6058c050e2e515a0fcc1f915bd086e10482fb1826251c602420995c619f4104415d804a00a464a926318c6008484c87cf19362b8433e87890a22112c017848b190e31f420d84a70ac615d41c88b610f3622a448a891b182221540ae813109be0b0c15f8327069214e44e793de83f30bec5a64163aaf60b8a0a4d27b158103d609f947c81c7096432d40b18a424e02033c1531c0500be3c98896804300843e48025005200bc0dd88a900ce325c64a8b4d0e721304642809b82fe06ec0584067805e05fc0dd80210162009401080a900ce2b8c01781bb1152304c09887c919361ce40bf856b005215ec64480e30d2626f404d40e3a4c61dac632887918fd019e017817f0376008403380b188b613d2033c0250cfa00bc01081bb115205fc05487c90ad600a42bd80b100ce1a4c04dc0f5033a3ed415482af13ba038a033c02500421f24054802f037622a433e80b102fe15ac014857b24c61dac00f806701ea05fc0dd856b084e107c0b185990f62026a058cae115b6085c560406782fe067415481211f56038c144826112c2019a017c025005200bc5af8029004a160c01087c9192a025c63780a915be325c2b58789016216540ca818b0326135c63d8463021a207c6309175106603ec64240b1a4c63184086952318f500be014802500421f24054802f032a063c0fc856b0b06326c5b18ae301d6498c0a4876b016107e6012802f031e065401080a90f9200a42c1867d03f2116c3c98897070907e6012867d005e063c0ca802101521f242b580290af6082407a8693084e498c3b5844b03d70b3c5aa40f583320654ae282a71b1a3ed4708915b0512086c11880750a9d011e5b0841b29ee1dac0fc402f80421f240128029008e16542c9802e81d331647b08b54805f064c0c580a90ad615ec2c180e9142a286464d8b6315c603ac2898579025a112c26b8c6518fe20cc23980d108c63224018802f1042208c2538bc700da01c48ec880124be03bc07f80b90fca20bc07a81eb04620c1c1f18c13071e1ce426f41eb8bce3c74508825b049e416a07ac9f105560a9c84496a7203903a60c9818b015219f4139844b01d21a4c50881eb08460aac1448c7118b258dc118830722f6171c10b8c0681d302a40c58273089619f40c9856b0af6135c164828907422d845aa883301ea0c1c07443a18ad6135c00f867d0af60b3c419841b01d20aac14d8231060e465c1ef83e306f213ac1d088e5116627fc10b89c081d319f450892f70bce11cc63b87171d9a03a4721441b990e31f42b18463287251c2167cc6318b61e24231881f22ea03ec3cb94f118b90b2633e857b0b1e27c40f582ab136e23941f885e507be318c62d8c5d08e61c5c84442738cfa15ac2c18ae1070a2a6404b817909ae2b64068827312b2279c56d87970ac6141448a85b5290509ce23986170a1e261c93288eb09ba4baa023c0210f920094014804683f326b42c58c62808f02a42c1804703f2326c5b18ae301d6498c0a4844b18c907e62b582a9033a))) (q (ReplayFast.packedGroup 6 0x1f3c261810305ca15ac2ca819503160ccc28f87a1061e135c48b835306ab1c1c116430f80d61e14199875f05de21241fa8b85171e2d3416f85630e920d4c5bd92d910c21c348ba877d0f36533c94e421382261e843e784430a3e0b942b5802100d605bc187859908be1e2c199873b06a6084c432869d10022e24079848b017e2dfa187c2e502261e843e7844306aa05be0818ba082270b940b787cd00a2107402887cd0ad6008418781130926166427288db08cd044e9a98112873f03442368ef6861f01443e6856b004216540ca830f073e119c030c3f3074210bc0309346873f0c3c0ca80510f9a15ac1cf8467074321dc36c88b0861f1654010806b00a21f3419987850ebe0bf41d081138f0a0ccc3d0806b06a60c3c42f886110c644a48c89175250a47643d2873109ba133426c81570226468c15e9346822746dc5c88a4517ba11b408943a1886e25243c2833306a6084c42f88610d3244a48ba91b717222cf42b18647050e4bd4965416f8f9a01440b742e585ca00842b581bb00124d4c93183a30f421f3c1d089cd287a130c493917501610e8e1728785004215ac0dd800926a6498c42483a18f421f3c2619351169a19f405883332ac90b960dd856b004200243d093530f9e53dc22185cd060a17a20fad2270a4215ac010956d1b4643bc1e593c125a901460fa81bf244e148402887570f420084035919f0f9e0894a4482cd09265494172805725be3c844938b830a7a0a92172c7a12912160c17180970dc60bd461542e397262dcc5bf8b8900bf141405f805e83eb07d43d087570f9e014410d83b500ae10f20fac7a10ad615ec0c582d50b26014401083b5059243bc02882c9126624943d0802102720cb4a4482e322da40f4b5a81f4859304e419c843c857b01740309116853f0ce479040518eae1e8400a401783761d5c2b5802100124d4c3e7400982fe002400b91cc802b05fc0dd856b004215ec3e782d526a60024290813b022e0142004c17f239a2a44004801500b62992147c51306022074260891f09ba4fb210dc51511a20b3410d42078602081c1ab421b8ace079428a802121de126c37c86f3043509ce56f87cd15c108c68c8938c843716e404a82a926e1081e92d839c83f311fc05f8353212203ca0ccc4731c95063633f8ed682d71e5c30b848513d502c63c2946102d500ae1588708805305e42e04025925623c439b4021804a00a401580b103762d7c64b802118de3d8464a87c9020b0b9464c4021816200940148c97005606fc56f81bb16be062c0ca85950ad6008417784d718f61e24231881f22ea04143e48c9506060bec0fc80fb068a3214499874c820b00a401280b1005606ec5af8195031615ac2ca84d718f6034464b81bf15be064c3e78c9905a2238464284d303fd02c60158193037606540df85950042009401480b10f9206642c183850d2626f4211810518e211cc0c682fb05b20e7c60386c12c6a11520ccc0b10f9200ac2ca8021004a00a40cc41eb8f12129c2b180fb03aa19dc94c891483ab1e2425385630e2e03ec9ee93b3123d06660ca818b0ad6135c0c981bb037e066422582070cfa07544a481ea840f112c00f82ef1936285c5b18c7f18ca0c0c17d847301a2118c5e38c13104620040788153068a201c773916d074256fc149879127ed07560df81950376062c2b584d70332064c33e81d50f12081c5ac8b5b16c211cc6ad81530001081e0c9867d0896062c2b5841b059e0bec181867d05de15ec3c4820708e62ef460481ef28fa1904509420785f60bbc2bd800102a6356c6b5880718160fc41d141d5886604141f3847316b231f463b84a70ac61c5c9ee419987fe15ac5708ae315322b6433e847303322524a7591a312b21c341b381a98c2e0b220cccae113ce2b6c3cb84a70a0a158c9db418d88fe121462c41059ca6054c7b140b1816200a43e7802b032606ec0ca8595004a1a4c4de82d10846036e63a8b5718e60a3c15240b180521f3c0158193031606ec0ca81bf0b2616542b58021004a135c2b5857b05a202c43a481db05de018c4d4867d14d611cc00081531ad627447b140b1945a018e0d4867d0f1208c45b28c81191611cc4818563122a51c2015c02105de00940148063005602c406d87c9115213d40ea82ef016222a44de86930ad6063408295c5024202fc4f981b4831b2b845718ad715b609cc05f8565094e53dc36b820715b105ae96585630549036e012802105de00ac05880630052036c6378adf017e041617789bd0d2657140cc8e8c81b7009401082ef005602c4031856b005226f434987cf0986011cae28199055e036c06f810481b726f43498fb505120bbcae282af0ad61b7424f82bd0c922272023cae515c6076ca7b816a805f05e4228402b804a018c2b580290b0626f4349802b192e31bc5af8097192a1f2464c87851446245448f91911122462c2278b4d18f61c8ca7b8adf0b163182015c02900c61a4c01289bd0ad60084177858300561f2405483852b8a3ed40c6828901c600bc06d804729ee0a7c10d40db8b0600943e480e3005226f401082ef01520e14ae2818d0ad600bc06d429f868a2592071c0eb1935036e4de82ef2b8a03f42e380470f12356a015c0630ad6008401280290dba1f3c07194f726e6130c34989bd00560a7c06d8c650b162b8a14fcc670b162b9206dc693137a) (q (ReplayFast.packedGroup 6 0xd5c430886322ea222c8ec860909ba36dc6fd870d29d651a415241bd8366004c3e48591002e004c05b8693019a06cc054802100d643cc2568410816f02dc06681b3002602a43e48017037a111400b80cd00261f2405481b3037a0adc0ca856b0b2a062c26b8529002e033400987c9015206cc0de82b7032a15ac2ca818b09ae00840358a9f0cfa15d4239852b1542129c2828717103a243c4bd891f123a24848ba8a95152e200c478886901e259c46ab83571fb611043ac81290ff106f61028b28816f03340d9801301521f2400b856b004201ac0de9263012a0a14172867d0626040c5b88485016d0c4e0d9801301521f2400b856b00421454092879304421ed43a886c31fb902de5c882bd0ac6247c48e8837100623c419686c301e6355c4b280b70d320c4a172c05706020d5c431888b250a47641e686091b6e53c449b42858b220c04879841506ae2dcc28a876510c506f606681b3002602a43e480170ad6008403585950b2606540c5819309ae06f414282c706a61b0c3a8822102060d5c17982ef06a61b0c19689df17222e1c4ca8999057a2cf42838473123e24747ed81ef22da097440188f102520a840ab80f301e2355cb38810101fe02e406785f10d361f9441c88af101a4112163c67d10c245d43cb870d29d6040c15ec2c517210a1618090f306ae218c44591d9073a114c304812909ba36dc6fd870d29d62d247ed8b36837b164418090f306ae218c44591d9073a114c3048b51037a2cfa110d0ef10660af404740cd802e06cc00980a90f92160c11080cd0c6205ba110c285002e004c3e480a903661e1c0d980130f92005c110856b02de040c3b08991173e1454a75961b08b620f439385550dd50a160c581950b2a005c0d98013015215ac26b8285161259a45524285831606542c98595002e06cc00987c90e32089e3b0816e83fb02240da41b383fa06ec010856b002602a400483ab002e498c349809b0a3a16641eb83cb08be53dc3e481b30cfa0adc849803705120c041179556836706ec454817f01521f240d9822716522c5c5868ad1160215841f482f52cd6204a113c0a9037605fc45481b30f92008403583530d5e2184431888723b20e7420941b3865a06cc063832f185630dc62083e90ac256620fec0170376004c4548b4d0ad6008405480090a3a166422f92630f92026c0fe87af05e60b1a0fec0a9081e34ba02fc3ad045101465938d312c022e8a009c01700421f3c0289227037e2ec48cf811700263f24a44834b003e017402f849f0116021c1eb802a80bf005c3e780511762004c05640518042014400b87cf00be0ddc0fe856b0dba130c28f83a10ac60a14245848f0d264bfc17286851fce4f3c5188369025a0cc41dc8cc883fb15ac36e845f0eae00241d5926307960f5c349838b006f3f9c7fb90930b960a24113821503fa3de47fe80370be20e34a45862486ef017c00b87cf098601440dd8377079f158c1d0cb1902062e521bbc18b037606542ca805f002e1f3c261851f00a215ac14284d70d260b941bb86850f120cc4b20437788462e8a172cb03045a33ba142c28102f20cc494588371a110a065d18aab171619f441b947108e60cb4a44891d12421d2418588f110d21b544ef860d1682177c3be405f802e1f3c028805f1762467c5d48a3918ad017e02880171a661f3c2b580210886040c5d481bb00121094a7b8d0e802f1f2c3e68051002e06fc29082cd0c9a00840fa922703ae1bb4249822500d600548cf805f06960a0468f805717290a06a44828121623332140c5050e2e015c37e405f9a6a333c690805f1a1d07362b581bb0f56002200bc0170f961f34028802100d6005408981cd04362c6413dc7f717290736010806b00a21f343e58017002a044c2ca81950326060c0e687cb0ad601ac2c18097023243cc58c883300c2546a0c1cba715562e54a7583772345044e0898183039b040c59541838ac61c5c147893925b1044e5d3828f1555005e3e587cd00a234d45969601002e2ea2088c67d144102963c58328810b1a9405a8dad0aad01463d0811305ca01440e680138af600842b58521037e1f3ca7b91eb069652249228fc9022e044418b869309de13e427d805d002606740c180c50d4a14fc042828901490316158827a814b024401e8eb520fa094480d40138072031490880a51c6e19acae8801304f735543be41cd8226045c0899227004201440e6849f07ae0204043808b003e1e843e782e5037e45c4a44834b005706fc2908fc902220c5c349828909f65514015877c839b1e8402882e5022602b60df9263003e1f3c290856b004215ec7e4919f022e130c088831709de13ec02e834b284e02b401c818f0182456c5e794d70b6e07348748284815b1f3c7e4805d0222045c00f819d0aa6060c0568435082e16ac14c827b051208744888697050909ee00f94b9050209ec488951280a3014417287cd02265334913849909261e840fa802100d610dc187cba5199633c468583cf1a39043e09d84af021e13f43b4910885cb044c3d082e50f421f3400a42e597621f3a109c82906a5044e18782130f42044c3e782e509861cec1d043a3832a062c26b43a1954a2a8419983558ac620da187c7a102261f3c26182130a3e0b942b58333061e16641d083f506a6122c1aa43a188be245c24a85c4861f008408982130f42) (ReplayFast.packedGroup 6 0x42c46348b570166301a01bc05d0066004c2b5802115ae2b9404487570f9a147c1398ae30e66247c48e889111e2011c232856521de0174019801315ae15ac0108061102600dc2d0404780ba00cc00980890eae09cc21087cd15ae15ac03080468113017401980130b0600541c2405d87fe00cc0098089015a1f240548ae115be026c28a94eb234625244ac805d0e1a0d9c2a481a88137004c01980ad01522b8c0448adf0cfa1f24570809b033e15ac56d82090a0a16540ca81d4815b026c0cf8089002600cc3e787570a3e130c02e80ad03b609ca04dc0890066004c01080b70152045c84c82d1013502de0668a9881370224009803300421f3c28f805d0136020c5d880cc81372b8c1568b628113004c019856b00421f343e58499002a489c5708a9915ca24ec39a84cb0a2a53ac8d1961b21de252439393470d564d048ea824080c31a4c1bb4037a9ee0f9c34c808f26821172019c03300c202dc009856b004201ac2c18693137a00dc254851509860494a7591a321de48643e785b90e1a0f2c04d879711a2247c48d8803011205d41bb819918e227cc634928d0b76301a044c01316be0ddc5ab4037816e01840098033004201ac04487c9006e067c3c489bd02961e6c48f880301b602fc082847f01e500de05b801301121f243c48061006626f40a5879b0eae053401b80208297158c1fe4037923e2244401814b137a01ac01b8b5708fe100201bc6930ad606ec00486dd0756117c0eb83d7006d052e2b58b5f18de06ec004844f29ee31ea044c0b700c2004c01989bd004201ac2c187cf011205d40b5809702960a920b5c583002601840198021016e1f3c0448175137a1a4c0a6856b18e2106c1bb80bf29ee4c5c746414b8ac6129c09680970e2e502c3cb93ef180e05e49ee81b3122a2eec1f38c6922521f6a044c14d00d602240a58c84811326f4349806b01122d5c1d3847f017e52443fe80f2811315ac0dd88a900123ed4144822f043a02241a48fd31f1e06d41608fdc829732545af940b037622a45a64033804205340668061016e004c03580330f92147c261805d010603a62bc878900c632644fb8c8518f64d8c0bc8db3094e158c40f88270ff6245442b8885125e1e6c05287a7049e10ec079406380c606cc535408396be2d945ad818916b101760de92448067004c030814d0ad6008403587cf010600cc28a812529d6468cb0d90ef124a2524110870d268e52dc9a0809509f613dc3d987512d0a017464a81b318f9017698d8c09036607f2019c083016e01843e780130066325420d81bd2a4500ce074848b0b2a117c010814d010605ac04a80b700c21f3c00980cd0ad601ac10d805d239a4d1c2a98555031e060421a814b0cee51cc97b864b059e515434c803318f608ac63b40e980420534041816b012a02dc03087cf002615ac03580e90b3213a410dc21b190a3f6c151421b8a2604b42b187172816469c48f891b04ba220c445815b05de07f42df947d180907f6a3e8b4c81d3004c03080b70ad6008403580e882d7004c03080b70ad600840359263092a03a60ca81bd0a2607ac64281b318ed020e0098021029a033403080b716be2d8433e808329d6468c4a4870d06ce05ac5aa408396c2144c4ba8973074e2d6c3cb8563123e246c4418895111612d42df90e327d60d9c5aa8b43166212540a18083011250fa030c021029a07343e587cd016e004c2b5858300c20ecc2d886851446245448f9191112222542278db312e62d845ac9313264e124c5168699028603a428a812521de1ffc2ec40e98b061f343e583b30f1203a49a983a716b618545aa40e98b2a164c6d98b61074e2d6c0fe861501d101860098021029a07343e587cd0ad601ac0308515024a53ac8d190ef04362494499894904421c3415893472682065404a84f70e62444c15b8c9d18ce2d94640851308c604b4a5042b7aad61f340a68b6126362d0c143916d004616b2030c4990f9602dc0098789004205340e687cd02d201849a982cd1522139446d814f29ae239c631839f18f9018600980b70f9a1f2c010814d039a12640b487890ad6164c0ca831300c20adc0a7c57716c22d545ad8b590a261cd41e4820101f6129c1c8814f27b105a664e8c8b02d22d92189c78903fa0ade0ff88e7190d07fe25381fe847345b414381ef053a08e20fec57716c20e9c5ad85130e6a129c1e482010ac603ec0a784db122a247c455860d112a4c7a05bc2b7016e053418981fc87172d8c64f8c7f0d3a00ca189c0130f92327c6398c970ad600842618693191226f405f8561062631fc1bb86dd29ee075c63293170bc50dde2ca819508450c4e1f4869d0d7907f600982b7016e05342b580210b06326c3e780e30a2606ec454800918260bec39c8c9718e611fc50b89bd24ca18640fe8bc685cb3254b088b5e856f00840a680cd00262d8c00980b7192e15ac010806b036631fc24583f3037a1dac958818f0a8a0aec35c86dc837b122c2b583a28367118c8958198819b15ac0dd9263001102de00987cb193e1f3464d8735029a00840e683a4802f040c5cf40138366004c05487c9002e160c05b81bd05ca111406640178b06004c3e480a9036602dc0de82e5019a005c15b8595032a1282172c3e5165106f60de80b7019a06cc00987c9004201ac172810316fa11fca3480bf123e200c07942e58602))))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc03c908b04c2096c1328269208e419c85b90cb066617da031c01300c22a9c5548aab154a1264489843c80c31ddc9f981bb02fe126427485150a3e06c45928b27162607a4591405f802643dc57a8aef098a126457889130eee2bac54d83391e422bca028c3450ca100fe9be881f104245d494291d9116a1e72015c013007e3a6c245805f0056014487b806100c61d1403b85110a3e004c26180ad0c1a019c0578c7718fe158c0328be128e1019e5ac8bcb16c5018e00990f700a200ac02f803f1d36122c030807708be018c1c5406180263a6c22f8b5518ca316c0308c670e8a33e4475806580263a6c22f80ad0c1a59c2030c0d1012500fe028802b00be018403b8485007e019404585110d8a15a400990f70af619f4033809b095252d428a872d09560494043818b11ca1e4472f8221296e023a04dc48500ee106c01b861718ee59c497e88ee80cf2d846e88b58807f15a400990f709160fcc2ce89131cb20654217803f08090196028802b00be0184032807700c71b1433e806700c6020a033c569002615ec25494b50e5a53ac04381950316239439382b10ce21022032cc9b193e1cd41d24061802643dc5aa8c6318ca239c63380330cfa0b3a02fc01327e613a40bf81bb036206bc066805f00ee099471a405f80264fcc274817f037606bc06381b10eee122c015805121ee316c02f834918cd017e2e888eb0e6e3192015c02b00be014403080650206004c74d848b00263a6c22f84c3013602b430680b3170619f4b38878900cd02ce03b8511179502b63a2851f00260f64155877e8137007c4ce8a5310562d42032c1030026147c74d848b0d8a130c03283f5079e0a02032cba9060a2e22030c02b00a2017c030810300263a6c245801f21ee2dcc4bc84c316d6158c41b832d065e1e7c1858b4480c3004c74d848b21ee130c29983f50e762dca015c06100be0144015848500ee1b142b4801321ee01941b58033050a007c163835306ae277c19686c305de40f4adb86990206355c59e88ed28fa19448ba84e92c360af2032c33306a6084c42f80c706ea0194889402b80ee1444180802a80c3017c0308050810f004c2bd8913296a14540c581930c4210646c1406182061b142b4801321ee15ec5b88b7300c20c0425494b50e5a249433e818b11ca42ba02fc01327e613a40bf81bb0bb9014600990f700be0144043809b18c22d7c0198c7b021a00dc08482ef192a183428f93928067004c019409b810e014402f809b00263a6c24590f7015902be08691ad021102b60568103003e26445298a24815b040c5b740ab825a0cd4055409b810e017c2b480130af6089c25494b50e5a2494a75819503162394158801706023b3c8578251205502268798d0a810f004c02f8051098a1264a28819521ee004c4898321010e022404d8077011602a463e8c772816599460440a981a211b472c8f2f1522535a04dcc6518c6316c62e878908c650e407d408996b20e9c5aa846d219a01dc7708e592b860ac45488249206a092c83340878642040c489806100ee0204043846d1cb20254143908a810f2e1c1478b828103244c0308077174a2e24180846d14a6429c72c881516a1018649b8b7280a3004c0288e9b0916117c262805f21ee130c0308c61192e2d7c03b80e880c317140b7405180be018404080511931020602f806113ee0b940b7813906a6232c5cf4061802643dca289189010e139446d80610696062c2b4857b05aa1264489809b00ee0204044409b802651440ca849921ee026c1328287012a37dc72c80e51bd1026e009918909d2139c27094510932244c87b857b1c6a02540f7830705d254a4149829d27f218bc31d94cf0856170a040c785015a053c0ff8c5c80c301840458081013502265ba8ccd2c02319a043c087002651440ca8499122615a487b80b7011202a406a80af016601dc0b48e59022611b467e40d5a16e1e0476940b7810e004ca288499122615a487b8039210202bc03b80b302d2044c13d40b38f0a0ccc4d381ff029d02be05980af18cd02ce1988a44815f2d540ff89a6815b1cec52240a98ad202bc36d887681372ea469a80371a1d022e64d8c7f006e2d8a043c01328a243dc0308077010e022472489a90102039c1b54089850e0252043c013231213a427390f71c6a025484089a9266a5222040c3b504fd01866328ccf076a332a02fc01321ee06ec066877709324fcc28a851f09d205fc0d781b1002609bc70b8fa700ee071c6308cc5198e0a5c65a405d80262494422403b8666203a01cc013201e139446d4037872211b42ba8513025a03440868109263a1d6410140338d8202ba015c48506ae0d6c30b87f510c500a60cd80d504ee0bb2010cae31936325c63f823518c9005664f802918e5004e02e8033002615ac0108583002a1f240548385127606ec0bf81b5007200ea00ac05d006e00543b781f4802b00dc91381bf0a42017400980150f9a00ac02f91eb145a0d2c34989bd1fb900a664b8c8918fe00a45b1402b8af60084009805d006e148491381bf002a1f3404580870ad653dc1eb83c500c2007c040919f022e0d2c516802a80c3007c114922d021e09e4132939f0b5e16f4506868d0891011e96f938d1821005601b922721321bb42498225004201740eb845f0026160c00a919f01c60ecc1a58a2d0f12171c2bb857d0a06) (q (ReplayFast.packedGroup 6 0x19434980a9016726f4aa840a980561a4c00980938106022e05f89ba810702fc771867f02dd019600980150a3e482c03280bf01060c9444d834b1da5020e0a687532889019600a802b00260186030834b291202fc76940618a3e1d2418585ed0efe183437b95371d82102c842405f8056017c15284c30029017e2588065002a147c015801300be01849f980830115018600a851f0056004c6a88e9b27e6124c0308093076231d2030cad700c22a72049c09316ae31a462c956b0e6202ba049c1e112aa052c3c2807706a61d7c42f886105de46448ba87a512021cc499f4065802a147c015801300ca022e6a893f308ea2b5a032c01300be019401580150a3e004c9f98083810619f411680da8107248c63740658ad6482a02fc0150a3e00ac0098c7319ea4fcc39d8b7e802b004c6a8802b0026019400a8ae1193a1e2c02f821118c601dc0418511296a06ec0c98b61097a4d8c19f83671042209c942892f29be0eda041c065002a004c02f8c9d193600ac6388c8718c60da45708077042201245b09363103e221c1a0405f8ad61474905948127e6325402f8c7c802b019401580130b060054572808315aa022c56d94b503760e12045c02b15ae160c5718a27070a0fe456f40838ad61474905948127e60c6c56f40498ad606ec0bf80090092382a00ac065011600ac0098583002a244ca5a845f0376064c0759637097a014e3c485650e1a0d9c3cc8635123d0056032808b07d600ac0098583010600541d98c9f27e6147402940838ad62d6c9f981bb0a3a0024af48c5c802b019404583eb0056004c2b08015013631945aa80930d0a06ecada40158ad61474905948127e6020c00a409b86d201dc05f8087262e4eb472740938ad6482c63285f916aa26940a981bb039a385a045c02b002619342d8878b27e606ec0bf84e90a2a06c4152832d2626249c8ba80fb18e5021e03b83691bd24bfc76c40658056004c03280871656107457f856b27e606ec0bf84e90a2a147486e8049035e2c54578836904ca4212043c0650056004c043864d1a6a1e242b582df06d63434a40808a810f01940158013010e022c2338590811715ac9f981bb09d24374004832d1c2e01dc66584611949021e2b5802b002614742f7948127e610dc13f406580ca15ac01580130b0604d408c809715564fcc0dd817f0a2a147402493cf1fd501e69f9807909d220049bc886507f501e63bb93f30376117c2749379200e031c13787b680cb004c03284b1296a06ec01585830c26057c3aa818280cb0c0401580130b06184c032875500f2021c4d082971729021e2b58013037600247eb8e17055601dc8028717197501e62b58ba9199e06ec00495e880cb160c0158613002614749f9815f0592060c4d0829680bf32743f38b608057004c6a8802a80730cc41aa403380a22d32015c05f0056004c0198e9b09162b6422f90f715aa131428f93f300722a643a28cf90ff6034456f817900ca1f8a034c079076d01963c8878f127624f40568d59149a1fc201cc2b315bd00ce015805f007201940348a9900662b6400990f715aa0e445708617090a2b8c06896710fda23ac34c912903e659bc560406980d2019601c805f00562b84572801321ee2b5436289b501262b6201cc01321ee00ac02f8ad50ad22b7c24c94512312244c3bb819509ce2a6401c8ad900ca2b8c2368cf9122a228456d8ae10a1e279c2b184b506ce10bc21885510cee1f8c29d879c80cb017c0158ae500262b7c24c87771532244c2658ae080bf0194015805f010e004c28f8e9b0916007c9f981a7011605e4198884325162b1c4a2882a81171e24009851f27e63a6c22f84c3015a2a84306867d0ac626bcb3840878026147c9f98e9b09161b140aa844280cb00ac0328069010e21ec5534087802643dc015805f00ca01a401980871eaa185c0d3852900d21b140458aa10cfa14aa045c81d123a23c4b384087953614a4578406980264fcc0dd806782fe13a4938406580be1b14015801321ee01940338069010e024c0458b0a812715a4009848b037a1672045cb0d07a62c3a043c569154e2aa454f848b07e6244c3958aa080d32bd45798a9b07a62bc2033c01321ee10e4239806700d2098c0aa8b2c80d32aac1b98aa680cf2bd41318a9a80cb017c01580130eee4fcc0dd817f091613a428a81b1065a01945858b0d161e3c845824065865a0d4c196885f10c20ae48ba8b2d041e2caa031c83514c1017e02f802b002643dc0318e9b0a3e13143a2845f09164fcc4ab895315de2c2455280d119f2217c3fd941b157205e419887e306a21e3c3c882ef2bd5018e02f802b0026018c01980671036004c031803321ee019c034849900ca2c2c0bc83312c3e5994563406995de2bc40bc83312c3e59945614067802643dc5548aa715362a9454f849928a246242368913032a3b845508717219a0aac15082b1214e40d44ad824b2116574c12c906680c71ddc9f98069093214545a68b25164628a458940618e76546a02fc02b0026018402f8e9b098a117c2458b27154a2c2419c933880bf004c015806300be122c4898039164a2c9c591829f1625017e01580630026017c4898499164e2c8c05e8b0880bf00ac031805f16162c34587829f1609017e01580630026018402f806509322c945938b2313ee3c84589406588da034400990f70152) (ReplayFast.packedGroup 6 0x2403c84be805f00ac0098195012600bc0ca818b037600ac349856b0026354400a80bf006e014c28f8745015a017474d85ed00be01840328b17139a178a032c0bf00ee026caed867f2a32379a030cba11456063202fca33146a331caed82670511014e5d28b29014e332a01bc0bf002a00ac009857b0a3a52042cb845f006e1d1405683d70c920a240308ddf120a2c9201bcba50506342a017c195037600ac34980131aa2160c04183e48037004c2b5803f0036166c27f8015091a52d490583211aa200ac029856500be00bc6438c7d18c62b841b48077017e4572017c6850026006c370845f0ad6005424694b524160c846a88583017e00dc017809707124b9c5ad405f8ad6123490583211aa2017c0cf8057010d017e2b2856b24160c8402f856b0b3613fc24694b51aa202fc033889916e22a9c5c388dd22b9017e370845f0ad61234a5a920b1aa2019498b806700be57a45178aa10e2e022202fc9371535014e009803f003615ac00a848d296a482c1908d51005600dc04095590142332a01bc01300fa006e00a8321003e004c0dd80370a3e02b474d801b011500de01b801300a6017a043c0a90139017e02f8037032a06ec009856b241600541908d5100563d8404e80bf0152321c0438ae0815302fc05396511615029e8f787fb225246da04ec4f318c500be2b28ad50f1200ba029c91329d6468c22f805281131a141a0888f123a1e5a02fc013006e065403280131aa215ac90581bb006e017c0ca80bf08f23b8202fcb55153608dc5b84037832a064c0dd80150642007c009856b24163544015803712261454492961b0bb2577c22f800d0d4e0cb402f809d034a022202fcaa916c62dcc5d28301017e480a01bc1bb002615ac905801506423544015803708be020404e805f0111028618780771651017e95f80d124ce017a040caa916e62e9403b82e2806f0654009856b241600541908d510056165c2738081014202240538b17006e3472053c3e908f215841b480a7081a33e4444408998fe2c3403b8088814f19dc35a87010f861bec8938ed5049e096483140a1810215ac009920b013b3d8466540818ad6004c0dd920b002a0c846a88aa901022d8a03ec067002901ce2b084a70cfe11fc09880bf05f6144c2ba83e92b32204c444888d1126221c11991d9108223b4220839d293e012c12982550d9e01c407f809c807f00540158013007e01cc2b5848d0bde354403e80b118b101f602b810315fd019e2b580670b3501ce009856b0b3613a400a85ef1aa200ac039807d2d822d5a03ec56b0b3613a42468d51296a0a94b60897d16fa0a5c54e4079860201e2039cc7316fe2c0465383bf14a630aa01fc07d002a00ac00980a91aa202c474d845f0056005402e82a5015a183428f80a7029601cc4fa89f315ae022c03b878918de26f4415803f180d01ce00a805d0056029c0a580ad0a3e01cc4a1894101160cc441b8afc80e7005402e802b02960a9428184a7015a18343a2851f0af2004c0968077015e05e43c48331236e207c4108857110a4a148ec832903920d7c1dd83bd03f601cc32f80a1072a03fc3f440a7802a00ac6398a4b14922c04198812d014e02ac1779279185502c66a880b115ae31c401b8c6906421b0463781f3293a301a058cd5102062bfc1989625158a59941a28693139a42e2054c07d0756005401580131aa206ec0c98a9d16fe2d5c4bf898113fa294c5a380a910562df2054c02b00260c0414782a5124a16e4722408b903218ac155829b232d01f60158015011602b403e80131aa23a6c28f80a913ea27cc62c8ad71abe19241eb87f3137a2eec14480751c6102a622f851f02062b9c3218649139a1fcc1449092811701f400a802b0026022c15285151aa214d4a75961b0e1a159c0548aff15ae2b9c26494810a522bf2054c10318e227cc9e58051180d022e258807d0056004c6a8808b029602a457f953f15ad02a66a8856b011602a4a40812d0962052c0cf8789130631c416c96192872118a054c10318b1022e6788c732c022c0203ec0150056004c04580ad00ba06ec5ab8b6712fe2604321863d16fe2dec03e814b065a20da045c0150056004c2bd808b054a14542b3892503762df45ab8b671aa2062c2648a9d16fe23dc1808111215d022e015801303762df45ab897d1aa22a7414b8b7e80c31b1405f95db1a8e199c348401b8dee1b7c00d405f817e03ba00ac06100be02c400980150a3e15ac2cd81951aa200ac0548b2d0d26022a054c0b1016e02a405940b78026005428f856b0b36065401580928153004c00a851f1d36117c9f98d51005602dc19c84c3015102de55287330cf61acc48e8921152e23c443487490daa46b41ab40b38026005428f856b0b36062c9f98d51164a2aa4571833903a601ac0fc40b18026005474d851f0ad6166c0ca8d510162019459640b180263a6c249856b2416147c22f93f31aa202c40098e9b0ad6147c2cd819500c902c65548ae315e62c3419c80d112060e443fd91e92836229c1698abc81531a14ab280b08137331c68c80770156010c5a6402f98b600bc5aa40438e920c2c3bf877b0c1a1c34021406180c2017a049c6930165019605f808b0de23b02030c013002a147c2b5859b032a4fcc74d802b0986019403086930126022c64f4061829a482c0308c670136322a032c0130056))) (q (ReplayFast.packedGroup 6 0x2d3422f867d223d02260028013245e0d14961924b0f060a2c150956d0026022417f835710be218442a9175103a2e341988179064d022659c954117d101f6002801316ba01e404b878918da00ac606937d103e45d407d8797190619dc33e9419191a317c92781ad18f100ae009809718da1e2403c8117245e1d4409f8309068a4b0c92582eb0a9a2f0415081f72ada320c282856303d6586422f891f1236220c445939718be11a4b3083a9221d0016015807d00260d2400290dd27be13ec13892370f06157c0018036800b00aca2388c710d222f48ba819500fa157c00287892d26565440e91a7215a00dc3868087169a0224041886b158902264358ac8810f05fc195801f0692004c91787510286051c17695cb036e09b40fb8261273e472c0ef871c805701f41a4802b21ba13ec9ef827109d2001400988a90282020435a87c50f1e0a64009960506ae538443082ab22ea278440e8089162102061a490dd09f64f7c138814111521f5c43687bf042a1e3c14c905721020c74836402b8056064c03e817f0656007c1a48005002602044a68b070b4e2bec00d960506ae2b2c431832f0e72222c2608b1112925264576850f129611b44bd8ab70e1a0a1c041907d0dda41e2040c78900561ad40cb807d000a0c04043893f0101021e00283010a2600ac0cb807d02fe0cac009801b06ae217c4308863109645d4445928523b22074044894901160cbc39c813110621d8c043839c81170c046188c19240e01dc2368a568113004c180835710c245d440e88631116217c425851318760cbc39c8131040e20c43b18087859614b4038828d038a47c408540818602004c51e829706ae0a944318081184a0cbc1cd928d0a2e3282040c17f0656334c51f801f02861dd4186866d17b6031c1be88f9194100ae03e800500261f5c009817f065600a4b028197032a064c00f834906ae21848ba9595103a0204043867d0f2e1c340158089162100ae2bf84a90056525c4f088e5151a51ea044c51300260d5c43091750cfa1e5c38a870f28e214c440e885f10aa212c3c48a5b1876297c19787390262081c35682cb1da60ca4307828d0172091c8eb408794da3444015893481033094349842d065e42e203ec0050026070402b807d288e231c434808112b60d5a040c0050026070402b807d288e231c4348447010222f48ba855f0afe48bc3a885430a9a1e0c2aa80fb006e000c8ad82712c260674adc812505525ad459b80f715410206435878680fb004c4c48aa3052e1e241808357171a24fc4318b79111647644a48b6d240e294c936812916963f6c59c406f8abe5a4c237915080bb17f460240338abe511c01b8e57117e1a143868717250a476456b82a50ade049489a805d18b10016037803300fa006c35a8789000a157ca2380371cae22fc33b870d0e2e4764041808113cd020e33b86b502fe0cac00f83490ae204944f0812f0056139c27491b50f8a06c40db8551032a09c421986f90bfe1c7413e91cb03e219ca040cc0b2952013c62e8d41050e1ef200dc17f0656007c1a48751028e572c00d407d8f1200cc037800500261f5c0bf832b003e157c01b8e570cfa1c5c5068c85126a04940154033800a004ca2388bd22ea22ec42a81c100de15c42af878928e2469c01b80fb0e1a19dc00181cf00661ad4040800b00fa279a040c2430afe12a409289e122b654ac0ce84e702e61f14196832880fb0e9c2f08c0a8023000c05a86770ae236548ad8e91086a09447dd8f7f050e19ca005c0b50ae215fc009922f0ea227ec2a6961304e2456c008800b2b7210cc04686f912b900ce3eb8b5f141e2b7c64285e1024a00ac019406f800a01bc03e817f0656142c2af87890102565448f91bb08fa161a040c55f15ae31a472b870d0e2e0a94092812f226a0d9c3448c5880fb004c0e09447117a45d445d91290abe15fc3c49595234e00dc07d8ad716ae1c3433b8003054a19d4254856f024a27840f2832d22b654ac27386610e3d01be4de855f0f1200da00cc2ab025d0016002801315ba2824502801902fe0cac63c85a718da006c6068aad0e721304641894918be0e4423680770262144c903931b102e1c3488e9051025d006e0bf8013245e050c45482ed0cda1e3c0ca81f70c02472c1c1884680331ad4009878915ba2d740bc812d012e31b400c881f104245d48ec80fb24ba320c5e08949050e006c62f8aad240d006e1a2965e80334fa40d0967f18f1001600987d70026323433e8a09140a00141a4801b126a31e40148473181a2ab410b8c830ade0494015812303ca525cad8819507b900160098c8d15ba2d740e08fbb012e40041448c6d000a3034556949d042e317c4a48c82800b07cc1838019000a01ba03cc70d0e2e55b464140678e1a19541d34065823e00aa030ce252d25017e48f848328b9017603b848302a1014eb49855f00933954a47403f8cfa00deb4b9446805f0ac4157829d0e4100ae2b6837e80370d2436080df2091005636081f2802700fc00d80150d0a00ac3498013200202fc00a868500561a4c009954a802b15ac0098d51002a00ac01794b50bde123401b8c97137a2b8c6448c65193602fc03b84771186100a01bc56b002a00bc24680130bde52d46a8802b017e00dc68e8b29199601dc1b4804900a500de009802f0bde52d40158d51002a10542b585ef1aa2) (q (ReplayFast.packedGroup 6 0x2e408340158016001400a850b00562aa410283312a9e58ecb0580c7161a15746a28b008057142c180835710be219c89491bb21be1624ac390d523ca14c4015812d02ee43ca015cb9316fe25245b9401580262c7cb008b9a8017002c002801522ee2b8a00ac00500263244005817f0ae6286450a832b18fe11c4ac388bb117e222c8ec8015182652a4871927502b2013c1ce8c650e1a172407e807100da44d464484a70ab603fc119839700561b14311820b11a61e341f687d902fa2172015c00500263244005817f065631fc23895871176005460985732952319445f91d902b203f444590e30e1a44d464484a704660e3c259839d00d649d430683491436286450b87d7192e24d40398c7306f24214a0683e12d32139c134886c802b0d2400280131922051c00d969918e6031cb3c400b800a004c6488b630176142c0058ae3002a02246094015802632440bc833b26fa4ffcb1d92bb2252325c63f8c89117601f447a84f9281e31ca005c013192200540058c12802b05e419d82fb29524f2c95d855918ca1c343548c88801705e4648800b0d6a0054639802b006208645e3402b818e0344a118c7e802b04b42ae847d0d964fd406395b9178d002e1a2875119221f5c64b886d002a435c243869918fe4d8445d4005801645dc002401780065902002c00b00d2005c002817f0f12004c1a4832b21ba4f7c27d82710056157c001879b123e46ec053402b8692050445490dd09f648dc3c7829927be09c46238081065e000c8048fad0dde3f7200bc00b22ee00143c4800b00d222a46088013191e157c570850d02621624b4388bd117e32548ba91d92b2a469c3cd804f18e22f140bf832b012631f2005c00b022e00ac0418069000a004c044855f0d864a6c04d960b25b22df427f85010e1a15c48e38b90801700ac041855f00d200143c4929b154e022c04d850d16fa1624b4388bd002e45d43cd86770016000a041c00516c200ac2af80690026021c608808301122b82043c78926fa0cec382881f04861f72041c1790abe1434096948f2d0e22ec45e8c95225245d423181a12b2a31f40638d4518e100ae0098005191e02640154069810e02740508069031606e4002801b0f12157c2b9832b014e22f445f88c722ea4a1443488052d26469c3cd835306ae1c3433b86810cf20cbc343869f13c627945678c35169a0a1c28684710d6a020c3de8c3f183a129c3898077072220949348c27260617cc09484de814f454c67d850d1615021e04e80a10136157c0ca80690372001457f87890a1a4b3c2c48c29117a45d4043879a814302740348197032a062c0dc800500262c745388a750f120284672801b188e0cbc179813107360d4c65f885f10c2218c4a4917523b2194c689946302b6129c2b18bdd0e261c6c07f88370f36348c33b8679092e590c21990d91a020f9c42e817d23ae1d0441d401b868e051cb4c82ed0026006c13b880a8143004c2d3832b1a0102760348197032a06e40028013191e2b842af87890a1a1624b4388bd117e32548ba91d92b2a469c3cd8c710cee493c63e8087182204c40278bc5012719dc3868013191e1ad414380830f7a321c631809180ee233c0fd4069800a06540cb809100d2024a04dc68b11e901a604c855f000a01a4361929b2c164b64280870d2ada2e42034c099000a1d4409f929b00d2247c8dd90df23ca33ec5c886bb16e101a694d80050f12026c5be813f0ea2157c0099693234e1e6c5cf870d0cee55b49278b91170e140486f84712c1622fc1969285246e4cd45468847167a125c1b38b71121601a204dc21f11e90266002801317321e24198817913060d4c09b885f188e215418483450131024e0cb81950026323c5b0855f0126321cab6870d234e245448f912923764df48f28c11114a318a049c7890abe140486f9687117a32548ba95950f3631c433b924f0321024600981c081172a9c9678b4e802f005c591405796fa46dc57f402b80262c740818b98800b00148bb808b0126015c01580050136157c04894468127026c002802b0abe511c45d88bd225245d4033809d26fa024c605409da88e22f48ba855f06d9017e2af806700be2d5204dc0050116004c044408b800a06e40159447117a45d42af80050176019c0458091918e21a445e917506b20244049d64b2ad902468568b4881170014015855f288e22f48ba8067118e21a4009922f06120d1496187831a7a5864150956d129e2cda033d595234e019c5ab402b800a45dc015407d8ade0f1a015c01300fa001401580571316263408b808916960bd41978739069e13044308b8d22ea15bcab683c72b2a0aac150813d16f2059c4889419023a0242044c117245e47ac3a8813f06120d14961952b0a4a059c54582ea8057045c0098a0514122d7404b817918da00ac606833b0112320c28d956d2832047415582a112224f0a044c739002601e45048a050ac6130442d82f9051624445e0402b8026025c6368571022e47ac3a8813f06120d14961802b0a4a059c17580c32b0501f600281b9032a065c002807d0112004c3c4808b06ae217c4308863225221548ba888b103a0234ab6870d05560ac48d387971b6e14c433b916506ca04ac5a5408d8fc230ea045c1170026227c17a8b4b1306025c198954f025230941a980c701a218b44328c31183223c43608d452c4e) (ReplayFast.packedGroup 6 0x25d4500845f1b090036006800f110100c60048031027e0c242bf8117000a149c6b98fc9187a0654041c0f500c30a2401ac751018a0d1404482eb0efa07dc01a864f242a16a42ed82490d9100c6041800b002602640418005098600c46098c9716c6322409b81790676121c6b24031800a130c0048745062e020c04e8527014219f4030809f21be183445e80310ef9028664294011699027e33e806121be230447886e480c30184605409d96be53d45ad4099991e32446468c0d16ba130c64185631c4a51c2049c527055e03140b34083a2ee0022039c5270efa01063868028804f156c33e969721bd00260058013004e010464782d700260104504800b191e009c0048089012601ca020c027000a0b5c020406d8abe214a014c55f0051010600284c300822b6c280806c808300240138087000a130c0418a1b178e2d8c64481790ab602240208c650127148c01a88fe808304b464b8481257222ec45f88c122524a1447881a1018e0102044c30b068a40f439482a102c600aa01ac30b068a40f401a4041992e143403d84810c3601043e083bb0da631fc9bd89bc8107001404384c30f12157c1858345207a14348a988bb117a22fc8949175250a4764a3891a70f3656545e18a0f190a2d7c386871b0e2619e4253812d02f24f5c0d0809f0106282c2868c6100f60e4c0ab84b32a3e0eda043c00506161d442bf8013068e051c17688a9269605fcb4c8289032e065414e826d04ee1b249a2854d0aa21e444e882bb06c2168a041c52311fe00d631e93c900570c2c01540278012004c0028027181a2b745e082f701062d742618c83067600d2041c0050a960024009802717822b746488c0d000a32342618c830ac6141ca38891f04ba012a040c0c3033901ce1448c8d1782324433e8add18be01ec30d8095089638c4717947302c1009e00287450986009c5608adb0a0201cc54c813702f20cec03687c700d203e456a4073800a130c0138adb0a02152c036cae32d0e2b7a013c0050e8a0024261806d004e1f1c03480130ea60704af3402780e6157c0408027169902062f0805316bd01b600280090a96130c0368073978e304c6448c970ab64282036c06d00e3014c5a6406d8262143403882f70986143403680750fdd01c6b438bc280db5a1c64240698c86199200dc1d103960ad2004c00900360014028c3070ea23f6c1a2916d09d244b2018d1750229006e00483070016004c00d8c8f140a2824319863f239600ae48487252655006e0048307000a18fc32280310056006c0284031868a40f2015c0050eda191431f863300120c1c00d91cb2656242200dc93d1436014c50740098036002c0098c8f19222b7460684c31906141c2b1802b0e1a1c9439491a7122a247c48e9129110623c401887450026282450283490a961afc49a87c500121db402cd1cb009307c4abb402b802632440058c8f0986320c2b18015191a51c448a9129005600c69be8b5c8057004c648800b191e130c6418563002a3234a38891d11e2247c4418745062a45bc56e85070013004c6468c5f15ba0d241b084a318f2121403b85a708960e446ab83b718da1a641b385710f8a00242a88195085d006e00d8c13000a130c644855b15c6143450b8a1b0e8a0c540098589117622fc89491d926fa2d8c1a4817f0a96325c01587250e520ac435f89350f8a1db48e581f1047a182c03584f926861ba2015d12926fa2d8c2a5874522de44a46328c970902156c253850d02624df45b1834906c231fc251946f03f601dc90b85fd058612cc85a401b80360012013c0492d25006e2af84c3003624ec56d85010056247c8dd858708be00c439287290d7e5a1c56f8287004d00c63a2831522de005456a848115bd00ae2af9693234e2b7c38680148037157c286801b0e1a00a6b4f91a6804f19143e387028037130c3a2831522de0054286855f22a622f445f917523b25a4c8d38c8518c22d342f0813116be0d840488c7a802b1f1c48c400b8eae002a002c01522ee00140058c9b174a0cc40098d2902f213c469786b52c760d4caa78d0b10ce031c92891bb23ca332a00ac00b000a0054002800b02fe004c6948b290a1a326c1958d0b08e21634463886906ae243417e877517fd005659485911935002e00a9177000a002c00a801b0a16009c01482f506ba25ec197919d0e1a55b45c940298a162d4405d83311306582c094855b00fa3102013c0130ea2022409f8309258648bc1a282eb0176572c59f878f03ee0bfc0f383572baa2e4a00dc00500160054009917717360cc40bc809726ea587c67380c701a231246818751068a1b046a2886c802b0054005817f000a0cac014801b161a11c4ac388c710d20d4c1ab832f05fe2b443ba8abc803700a4002800b002a0c04285817f06560d5c43391bb21be1624ac385310a5e1574b26801b09a20c041ab886323b2217c42a8739065e21cc356897b073a0c9c01385c91e9d00a6002800b002a004c58f851306020d5c42f88631096476401486b50056312439c832f0d5a012c1ce852d0c1a2fd403581e3050e08ea015c00500261dd400d830d17ea339c0638a5480530014005801502fe004c58f830106ae218c8ec888b10be212c1958d030aea144c53e8a7906921f5c69280810052114c0ca8c490e720cbc4398131073a371c2968ed3004e22ac165806d00b2)))) (q (q (ReplayFast.packedGroup 6 0x36b49891512364644445927b193a00345e4400f800a1e242af800f19322b7c64a833d0e7e06e4a82850b2a3e510a007c55f2d26161448a919124f62b9463381b92a0900362859276801301c4286800122a6001645d88bd232245d493d96931931000600e8013000200340028a7b14fe00544408b1f0012003c015cb9b29fa2fd200ec0050a960056000800d002629fc002801d163e149c08b8015000200340098005003a2c7c5d88b9b189204dc006801300020014004801d163e2ec44c18b9a803b00340098001001200740818b9a803b022400680130002312400482f3026200040068013065e05fc00284c31a2a141c3a2857f0692294c1a68cc110c6148c8ec815b009601ac5fa8315189a19246e0906f1f960ac411e8257032e06544e886a4802b40ec8918195027e0c5c2938082801b00140008009005600c40098015001e1f1c3a2931505ae507c3c7832d006a149c18b8117001a39d4a69919527860ac40ca8049003a22040d180991315007600e89d90ba6584c17886f70be901264d889b30c5500d60098aa3156e02645654015801e1f1c3a2801305ae507c03488fd065a491c5a58a5316d9003e3e38745062a0c6400a8645011e4654158800f050e4dc2018c0050a9600ae0028001001200c4024801300a22e5c01581790f12210c01a8b4c805705e4015884316990146261878900b2014401ac30b0e8a0d1401a833102f2260c1a98129116e217a01ac34506161d14009898d006a2a8a02cc4c300a200ae00992c312a225340154051802601445a5803918750146009832f06a6217c89483550119012601880050002002400984c3009201445cb94fd17e101463c4801302062e3459c867d0ac653b44ef4049802601245378b9714da00ac3d68b4c8093014402480130206262c01540518026040c4c640498026040c5c68997169500c63c4800500020024009803109862ec45888b1b0cfa158c3cd892110d202240248acb115a2ada024c0050026130c018800117622c442b18009163625344a8802b131e2b2a018c031000a130c0008009002601246888bf1010e141c17e8b4d065e0d3c43191d9009501260188009000a130c00083490512021c3c48049065e0bcc1a988371f5a41bc42f8531032a0a9c42a964502e101260098c3b175e158c2eb89de80631dd400284c300020024009803100922d341aa8c3a8093001418a84c30e8a0004004801302620bcc1a8886110c645d48ec80491a22141c5ee815b0e1a45bc03b8cbc80930024179835110be2154002831502fe1e242bf83491f9637040c98197106e19f42989569213a0c9c38688e50516077415a4031862a130c3c48745065a0cbc4ea89d9169a30ec283856306c251c4618891f123a11cc16f8883100623c46ab8c252ce21a642b8860d0f8a15443c88031189a01248d54031969a30c42398c1909460e4403b83b7282e24c2000c009000a0004028803109860184198817900c6016418c807b110226e404e845680f7464c094807a80b3257c4b18059157a027416b8ad0813b0cc404cc8d92385018e0048005000201440188061098646dc894885f1176018a047c7c70e8a0c543228059232a214203dc85914d1018e86f89df14ce29a402c8bee80c30024002800100a200c43e384c30e8a2e4c4ce899f0a02016444082d715522cfc4518b5100d20cbc0988b73069a01ec94140598f8e1d1418a80150c8a0182018c0590abe1f1c261874500620c5c73a870d0c6e4b62018c7c70e8a18dc0184061a3521ca49ca86a70f76018a02cc55f0a1a4b3c2c480291176231c386912910d200548db89df05ae2cba01ac527022e04fc01a91ea80a3014400284c30012018402c833102f20d4c421885f11d22154297855b064e2c5c8d78c4080b301440308001000a130c3a28009172626744cf8aa90a02156c2938317022e582c196832f00b22d4201ac035224501860008005098600240a6850d02062e4c4ce899f0ab6437cb0588c7065e21a45a883570056228a02cc13f23d6448c015803585d60654203803480a3002400080052536014426187450afe01642938317022e023c196832f013204fc45c8d7305d60a848f591230efa0654111806081332d34a7a8b48811f4a6c2af88372c1614045c74059954a53d455040518abe14349678589117622f4463912922ea21a48db835705fa51c44c98991169a2cec015c0510c6618fc8e5802a800300142a580008063157cb0592d90a021424386868315d500060048005176200c40008b25098634643a283610112341c5a68471065e0bcc0164001806200240028bb1098602240008b1715a214042ad887080031434002874506c2007c1a48031001205fc5d884c30afe02642ad90df2c1622f4463832f110e21a440289e9070e104c1ab89df0ae20bbc5da8001183e148c8b7864903da1c9435f80590f8900061ab82ef00260eac9dc80770946309c00084e909de051404789d126610266620832f237e435a018c009000a130c5d8803101131dd4043403180622d342af832f259e582c2808b128063002ca7a80531591002e2af898e8013002400580130062022451d8c8e811300c400480050e8a1f1c8d4854d0e8a0c5c3e39195001a130c5d883190a4e045c2bf941f065a181c0b681290e8a0c5c3e39195011222044b989ff13de05e407c40898ba6) (q (ReplayFast.packedGroup 6 0x34a468a852500d64e9c9158cc112520bfc9428bf50806046c03f925519cd00860068013000a32440008d2d06661e2c58f80210ee63122010c00d002600140008c91163e040c5cd8d2d0eaa34a43e98026801b00040098005001a349c0108c93004a34ac01b8b9d037248b409d807d065a345c38b850510de5a3c62540378cfa004c198883706a6158c4308d1722ea0454ab6402580262ec42618b9d0072345a010c001002600140068d2716421f4c649867d004234ac1808513004a312c528886f042e0d3c3868d1710c6278444585172c72330a012c0132c022e740bf83010cfa1e245418a85028e050c1ab886122ea51a407d879719d2345c386812f06860e049d040218026324c69384c31a2e158ca388915124244a443491b7173a00846258a510cb100860098c9300420d4a006c005002600940068b970e763232006c03f000a009400980010fa600dc006873b0026323c03c95750cfa451c3cb400d807e0014012801300021f4c01b873b007e004c00087d305b60014012803713da003201bc01316ba00dc09a8b98806f0ccc16d8036807f004c0008025000a00fc022960700260124096959d00260ee46474049963a0f4c56e404580262d745cc8755154500fe0028025002600fc2618045124e24b48ba8e2d001a51c48db88f2808b00040028025002600fc26196070f0a1e9426e8db307722454006403f80262d7419984c3006f0d545c64025800a004c012813b006e2ec40dc922d00fa348c1968f211a2100de012813b000a004c5d881b9045248b403e832d26a2037c01b804519ed00de2b180130fbe49ec6239337186100963c280050002004c3e98025191a2c6c19980370faa348a01bc013191a1e144248027169900960098005007e00940098037060a04d447d8d00806f004c01b8b1d066e311a01bd60524550096647803711f631e40129336806f2b742898785006e30345568125067a512c1d7870d226a317a01fc01300021f4c00284c3007e009c1998013106e1acc2b18c3a807f130c0098027006f00346068915067a08c2006c2c5190500160008005001a00dc6998ba9193e0cc40bc84f0806f003400980010fa6001401b803f06661cec1a98ab510ce2e948dd82db0c7100fe64b84cf16c500de0068005003a00d619981350e760d4c5d28867098646ec31c401d95c62d8cace93fd1936156c2618c88801b004c00087d3000a003400e800f801e2cb200ec0050002003464f8d33003a00d469a401d8a1a0014000800d193e004c3e984c31a42156cb05832d065e007462b400d800a003464b878b066600fc592813b176206e4697807d0a1600da01fc50d0faa34bc26180378016346201ac30106ae48e44334021865a0072006c01300021f4c006800f837208a4226922c801b00143c58035001a003c55a833316521dcc629400f95c60f44609400d8002001401a817f0b0200342b782d5028e050c1a188fb007e5a6406c8a1700420df41b7400d801e00340a3834311f65a640638037007f2ad41828d0a806f32241e08c7e806b001400980010fa6130c007800d004f0d0c00e400f867a003a006cc130666003200ec17f028e1d241859351097606dc17582e7032a0a24136829d0e21003e93d892d125e46ec43490df06a63222006cc1315a23104286800b8ab6582a002c0010026157c002800b001a050c3e9801d001e00dc09f8026803b004c00087d3000a050c006800b0abe007401a803793ee4c1c9fe8b9e806b051c013c02700630ccc36340278f0a004c5068a0f192a18a49838e5718de0cb438687170ae21a54b4c8c85098e0e049cf401d8abe00744fb86c727fa2d7a00ec30b09861d240a3801d0d8e0cb417382eb21ba5a6414e826d080e0654388401d8e921e1456f8c850a1a437c03688bf0e1a4a148ec877b0ef2148c3068c612a3e005603b83bc801f0c24188870d054245fc19688b8801b157cb4984d5123d002e0028001002600343e98c99001e130c68d8501002a002c5934015a1be22ec463912910d246dc4ef8ba309762ff2007c001001a32640028d31179a2e8c004968f164d0036002800100261f4c006800f098600545d8929b29ea2e5200ac7892d26009c48f82e11631003e3c4855f001e19f441b803725360cb49168ba6801f1e242af96930cfa247c01b91bb0f2a2caa006c55f2d2619f448f891d237623c42c28c67088e32743a484c30616148c645877f0a02183423d806f0d9a31d466a8c808013142c1808008801701041884009a4ae454a002c001000a00240058b4d148e49ea005c00500020024199855f106d0026004800b169a4b3c2618b271a362ec42528ba28017130c00594f5188500263c48009169a34c4ac792cf05ea130459389072ade346a004c7890abe002c01f8c54800b002400080130fa600141a58a2d001a130c00780a116bd003e2af800f2d2619f418b8915123e42e48c891bb0d26167c347927b091216143318c09277a3012006ca2d182a2d940bc85e115ca0b6c95d8c8a800b000400484c3176200340078b4d190a001486f400fad2624548c880530291003664c805315c900260048001145a0034023892722ea5a4c9838c94801b327464c8c1516ca142c9ff4009800200240068b4d15823054b49922d122a0cb48c88046801b003c0068c9915be3254064873f037204ec260807d1909) (ReplayFast.packedGroup 6 0x6c14382b129c9001e47d801f0041000e3c480010006001c00881b9002e009401380bb1cae55bc0144027a5362e9a012cb650176327200bc55f27fa00c42af8b6100ce3954a5840118002004c00387d10006004401280170696009ca448fe0802f1e242af8229245a04ec137832d00fa037c00b855f19163274640850101f611c48a840258f1248cc8f584ff2d1e009494d8029974e593c5ca40259916327438b80288023000400980070fa20044012834b004e0ccc7f0402780020d2c00987d1145a3f82012c0110002004c00387d100060014114922d02760cb403e826504f200c42af8047124e24b48ba91bb259619dc380845f0b0e50442858c868023001c00191eb09fe149400880310abe4ff402f4011ad1e000a004c571033a0b5498640078006045c00280011762130c0038195002200940138008804b001400181171762130c00381950022149c18b8001224600942618027a536322c86f80dd117a50ac63a40258e922e5404d8501170200a4039870d11a900462af93fd002200f419e927b290a24bc280886906a62d6a008c55f27fa149c18b8749224600c45ad80110a0201043bd40118abe4ff45ad850121be01cc45e94cf26ca45d4aca8b56800f000c29384c3176200048f58007001205e494d8c8b145a4aec60a40098abe2d945ca948910f9001e0018317022e4eac04980011762149c8f5834b0abe001400393fd0079001e08b83172756149c2af833d24f6249c42b917525de4b2c38686770baa1df415a828b06461bd4121870880070004003800300220024012850d22a622ec89491b70bc23052012cb65259e2d4a004c001000e000c008850d0f1200148a9806d117622f4386912922ea56540048179025a46dc0d08c75018e4e644624009800214348a988c710d22d944ef8b41003600245d3401b800a0a1c1838749007d0046001800700022b9494d8aaa8007009428680130002001400387890abe454c03688bd117e231c386917523b221a4aca879b0036009c1b880030fa20044967804f190232745e4847129520a1c845849718cd004660a886b18a9000e0008005000e157c3c480250a1a454c45e91750f3601b438695950036009c2c0817f0ae20b54001819506e219dc45f91d909860044196960b143a30546408c8b0262013c5e48315012200ba008c02500020014003850d0f1201b4386855f22a622f48ba879b003619dc4638805117e47640bf85810ae20b540018193032a0044967804f143a2f2418a87b92d32031c9dc802f98ce45bc24b87430e8e22ca008c3710a1a454c463880510d2305461c89df06ae11c45db82870f725a64063882501e230840a9865c800700440e78002803705fc00280010026051c9a88343028623ecb4c8695032e065400f80210fa2006a013d2a318e900960098001000a001c0bf85810f12157c4b38ae512d6026c581857106e22c3c67d88bd118e45d4434879b234e0d4c1ab870d065a0cbc177801115a606540a380212d322cac3e880d3006e207401c8b19005e00ca003c55f004a001c9fe80270a1a454c45d919124f600f60188b42804f157c9fe803d152e2a649839485011614042618aa0800f00c4002855f0f120094022850d00da1c348a988bb232249ec45e91752b2a4b2c33c85cf117e47642b989c1138a26fc4e18c0706e230240088193032a013460584a701f61c4c6088027018e032c06780492d320cb490087a709ba1cf421f8603110a05ec8eb89c7000d0126238870d0a1a04a427d87b9175601d46d5815705de12cc95a805c804f11c433c85cf0cee14348a988c7100a22ec2af802728761a84024404d825e44d41b38689180901262388571138626fc36287570986302c38985a511a64ee4602861f092e190c83280b5086500460bf80050002004c0018011001a25843e8818714ca401c3dc825901825ad44ae4045804a157c002804d008a4bbcaca870d00620122026c333146d01260a48ad7125a0dc48dd8ad908e25324a0894c515b5011648a83c3123d009600980250382157c022850d002600140129153117a45d496586772b2a231c43488bb10aa44a43c4806d0e1a00040018243016a01242b880110fa2130c3a4830b20ee070c37c86f311fe1384271915b01c21c7a008cd97002101269fe8b570666277c3ea820d00ae0c8c59a82ef0e920a2c3dc8d42808b00942af803d27fa1b1c54c403f83de19149fc87b9053a0ba201ec333133500960a187890abe0014000801302fe051c012850d26a20d0c47d8193032e0654b4c801f22a601b401088bd0e1a1f448ba92cb0037006c12780391da5006e069858100360a9c01980b504b6584c6dd855680673abc12890168037034c1a181470b02006c01b8033273d00e618e824d049e3b1414e8e9e806f02d4136961309da0baa019ceaf0c22094401e9016804f093c6194025828e05fc2c081430f12001400093510686065cb4c82d5004200c449d8ae1273e395c019870d13ce0e040974021828e0d0cb4c9351032a064c2618749061612eca9482eb05ce0a4413681f704c20a8414e8293256a1b2404a860129de0132006c1210ae20202002c013000a00340008d2d0f1632441998021004e00946249229231d009e00981b90e762e6a012c013000a00346488143004204fc18481170002349453f8a7b1a5a3f2403e91eb02ce))) (q (ReplayFast.packedGroup 6 0x31cc8468c64801b000c0048b63098653cc644400980061e2c0038bb1027608a491681b919360cb403e87350a1632242ad944308e2037c63f40078006001c00487a3002a005c5a8800d27fa130c9c34017802a00240018007002e1e2c19987d50b21005e00a80070012000c2618017002300440024017802e156c5c994fd17dd005e9fe88a30419005600380090f46143400180150f160ccc3ea8c530986002c620401582fe001c004800305ba0014000801326a20d0c0cb82d500421f443c583330faa1d9c47190808013000c0038295000e000c3c5800915a2463c49691bb0c0a437c59484c3162d002600380030666258c002802102662ca2003c00315c6001c60981310e7e0cf40048c9b05f61ac4a2593130b9224a449691d9109a46ec165949f1a720e72004c00315c6001c0048c12801b2d44ace8c52801314342618c890ab64ba493d4007800600740018ae30a1a1e2c50b8a1b028615cc0028001002605fc9a88343028e0084b4c86950cda065c0ca8c9b0fa223ec063873518fe11c42c688bb117a46444439313000e31941be8c890ab6002463980bf220e39ec06b84b302a6387a004c49706f6373421783e7016a221418f9066800f1434238858d118e20149dc40038002004c00180070012003408b80151896294400b8d2b0fa2516c17a84c11a2e55b428d82ab22121a8a00bc013000600240038001002a312c0068bb114722e7200ac0090006004c0008007000a0034b478b9d002a34ac04b954f19d2031c06893991a09005600180070002004c004800d2d1e2e74b038309027e001408b82dd0a4e130c8b88749187a345c0cb818b032a01ac062801519d202fc34296511a0a1adc00b87a90036099412f925105d2330c15080190085006e18488b90d4a0a843778310802f351c75d866702ca21d42fd4015801a149c00380010026000c00483090e92045c09f8c3d018a45c40ca80052d1e2e74b038a83150a00543d4801704ca4e64b348d04802f1d24184813f11720bac352829303ee180200ac00d0a4e001c0008013000600241848749022e04fc61e80c522e206540c581972d1e2e74b03800505ba2a0c5428015002e0c4400cc02311fd005e3a4872505420ba40fb826b0c021b2200ac3091b5a22e40b88293016a19c42ab400d800e0004009800300122c840068301002a312ca2d84c11a2e15bc529883d0a2e330a00ac0132c022e740bf83010f122a0c5408a8502860d0c9a8866d032e24fc14b8ce9002a345a006c007002600040018b210012001469584c31a2e141c0068c4b14a20bcc0988a53248e0d346618b9d10c2218c32190fb110e4764682804b02b6113c5fb806b19d20c54143849720de08fc7d581ab04ea3c5a006c007002600040018d2b16420024542800500422e74a7e801117ed002600380030002004c64940078006001c0048019001a00240008013000e1f440018005140a323c5ae8079002e025c0bc9575003e31b44938da32ada01944a4885722ea0ac43938c5f014a1e5c355850f0cee093c126875d1d3e18341ea86fa801b00240038003001a00661b180130e762e62006c013191e2d744738adc8013000400980070f0a000c2c0817f003204ec08b8229245a06e403e832d003e006c79092df14ba249c497917510d25184152800d069e0bbc17a81671876016c0a180088037000c0038001002600640dc813b00fa48b4196801f0452045c0bf85810fa200145398a771a26158cb478c4722fa099413c80df0e1a36ec00d849d001a0094aa393ab12da076200fc7850026323c1fb8c828033000c0038019026a1e140098b1d066621243b38353188e2fcc42f81470bd500660098007000600146478add00323034556944b026249ec100870d1252320c4f091d90a2e481c62f401980262b745048a0502fe050c00f8c830ade0d0c33688fb18f2169c6368015802a0e0400c401f8f0a004c2b180fb0402015448a82ef060618348c88bc126260cb411c401b9a02169c6724015824e12ac1c095d30542131a003c003002a001c009801b181a4b345ae401b8e76004c3598b4a800f1d2400383170a4e045c89180c5207606540c581970986004c0008003002a005c002801b05ba007c39d8b8d004e158c46b8310804f004c5c680230ac603b496c401f8a4e0c5c002800111720a84149831111fe1bd437381710ce2021200dc01316ba320cb4e8db30ac60a2c48a9515120100565d88007800e000c00280010026007c528801b09861d5c3c286c50026212401d876706a6274c4eb8c3b0d322ebc42f886110c6158c3228315050e46448ba928523b24b643d292cb0e1a1c6c38987310e7a19dc33c916f26061bfc60c845f0029007e0038003000a004c56e8c0d0986007c641402582fe00342b882a9053606740c280c113b5007e2838563094e1e14009927b057e249c495838f0c4e45d4aca89010f3631b433c801f26b631e200fc38f0a0e158c5018a0707220e5c1cc8c5f115e190c291849707b60d9c25b810101fe1f94065817d017209141f780a28037004c3598aca800f004c00280030f0a007c00380250666130c3b38353020621845c68b3922ea151c00d402580262544010873b1545007e00184c3000a00040098a0915ba320c01085630382005c5ae817926c6207c42b9175014a090c0ae4017ac0e0ccc5ae40118c8a) (q (ReplayFast.packedGroup 3 0xcc400580bb1a6a130c00a8d20801700040038003001e005c596800917520cc4002801923d648cc27f800b1a4100665d4833118ae0d2c04e8fad050e300a00bc0010006001c0048429001f00040038003193d002600380030002004c00487d1001e00040048007000634d464f830106ae219c8dd90df23ca43546908ccf129233d2004c0030002001c64f8a93000a2ec42618b2d1a42008462b82f3065e294c0168ccf08e243ec6874007800600240038034802b14040054007800e00360008013176208a491681b90fa21132004c0030002004c0048b631352003464d87d1017655d449691bb2c7623d48f28fe118fe) (ReplayFast.packedGroup 2 0x18013000e00145cd8c9100021cec6964005801a000c0098001000e34b464883330f1629fc0028b1f0012002c6248021002200aa005c0130006001c6488b1f000234b43c588488013004c6488d2d0faa34a2003c0030002001c0048ba9001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41860 : (runProg 6 (evenMask 217) (s41860,get4 s41860 0) p41860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h29 h64 h78 h87 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41860 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R (R Z7394 u16 16) u64 64),(R u1 Z5 1)⟩,⟨Z992,(R Z4568 u96 96),Z992,Z992⟩,⟨Z1944,Z5416,Z1944,Z1944⟩,⟨(R u113 Z2605 113),(R Z6766 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z176,Z3656,(R (R Z7666 u24 24) u64 64),Z176⟩,⟨(R u87 Z1198 87),Z4705,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2066,(R Z5773 u96 96),Z2066,Z2066⟩,⟨(R u22 Z2752 22),(R Z6919 u16 16),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,⟨Z1432,(R Z5034 u126 126),Z1432,Z1432⟩,⟨(R u43 Z2243 43),Z5844,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2890,Z7068,Z2890,Z2890⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4224,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1775,Z5291,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6254 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3104,(R Z7307 u16 16),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R Z7430 u24 24),(R u65 Z34 65)⟩,⟨Z1024,Z4592,Z1024,Z1024⟩,⟨Z1981,Z5679,Z1981,Z1981⟩,⟨Z2650,(R Z6806 u24 24),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z213 1),Z3707,(R Z7753 u64 64),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z4931,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R Z2099 u72 72),Z5791,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2804,(R Z6947 u24 24),Z2804,Z2804⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3879,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u29 Z1484 29),Z5050,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u107 Z2275 107),(R Z5862 u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2971 u26 26),Z7133,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z746 u16 16),Z4249,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5308 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2490 49),(R Z6356 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,(R Z7328 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,Z7527,(R u65 Z66 65)⟩,⟨Z1041,Z4632,Z1041,Z1041⟩,⟨Z2015,(R Z5696 u126 126),Z2015,Z2015⟩,⟨Z2670,Z6844,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z282 78),Z3761,(R Z7826 u64 64),(R u78 Z282 78)⟩,⟨Z1365,(R Z4992 u96 96),Z1365,Z1365⟩,⟨Z2203,(R Z5809 u126 126),Z2203,Z2203⟩,⟨(R u87 Z2833 87),(R (R Z6981 u24 24) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4090,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1591,Z5207,Z1591,Z1591⟩,⟨(R u109 Z2315 109),(R Z6028 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3019 43),(R Z7177 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z4474 u96 96),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1867,(R Z5377 u96 96),Z1867,Z1867⟩,⟨(R u113 Z2519 113),Z6538,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3261,(R Z7347 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7608,(R u65 Z118 65)⟩,⟨(R u87 Z1180 87),Z4676,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2050,(R Z5757 u96 96),Z2050,Z2050⟩,⟨(R u49 Z2700 49),(R Z6883 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3811,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1404,(R Z5018 u96 96),Z1404,Z1404⟩,⟨(R u107 Z2226 107),Z5827,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2873,(R Z7026 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z605,(R Z4115 u126 126),Z605,Z605⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5274 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2334 45),(R Z6124 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3075 u64 64),Z7253,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z932 u86 86),Z4500,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1887,Z5398,Z1887,Z1887⟩,⟨(R u113 Z2552 113),Z6721,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3323,(R (R Z7376 u16 16) u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R Z7399 u24 24),(R u65 Z19 65)⟩,⟨Z999,(R Z4572 u96 96),Z999,Z999⟩,⟨Z1956,(R Z5665 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2617 113),(R Z6771 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z183,Z3671,(R Z7676 u24 24),Z183⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),Z4712,(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R Z1253 u72 72) u86 86) u96 96)⟩,⟨Z2076,(R (R Z5777 u96 96) u126 126),Z2076,Z2076⟩,⟨Z2763,(R Z6925 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R Z483 u26 26),Z3861,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1442 90),Z5038,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2247 43),Z5849,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2937 113),Z7076,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z699 78),Z4233,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1780,(R Z5296 u126 126),Z1780,Z1780⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6268 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7313 u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7449,(R u1 Z38 1)⟩,⟨Z1028,Z4603,Z1028,Z1028⟩,⟨Z1988,Z5684,Z1988,Z1988⟩,⟨Z2654,(R Z6819 u24 24),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z226 65),Z3713,Z7759,(R u65 Z226 65)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z4935 u126 126),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5795,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2816,Z6961,Z2816,Z2816⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5054 u126 126),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 Z2297 45),(R Z5866 u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u90 Z2987 90),Z7159,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z750,(R Z4276 u96 96),Z750,Z750⟩,⟨Z1833,(R Z5312 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2507 113),(R Z6448 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3236 u64 64),(R (R Z7332 u16 16) u24 24),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,Z7557,(R u65 Z70 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4642 u126 126),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2021,(R Z5700 u126 126),Z2021,Z2021⟩,⟨Z2674,(R Z6862 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u8 Z302 8),Z3765,(R Z7839 u64 64),(R u8 Z302 8)⟩,⟨Z1371,Z4996,Z1371,Z1371⟩,⟨(R u43 Z2210 43),Z5813,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2843,Z6995,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z558 107),Z4100,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1618 87),Z5252,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2320 109),(R Z6056 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3035 107),(R Z7183 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4480,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,(R Z5381 u96 96),Z1875,Z1875⟩,⟨(R u49 Z2524 49),(R Z6628 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3296,(R (R Z7352 u16 16) u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R Z7629 u64 64),(R u65 Z130 65)⟩,⟨(R u87 Z1184 87),(R Z4688 u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2054,(R Z5761 u96 96),Z2054,Z2054⟩,⟨(R u113 Z2714 113),(R Z6889 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3825,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1410,Z5022,Z1410,Z1410⟩,⟨(R u107 Z2230 107),Z5831,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2878,(R Z7053 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z613,Z4119,Z613,Z613⟩,⟨Z1742,Z5278,Z1742,Z1742⟩,⟨(R u109 Z2357 109),(R Z6172 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3085,(R Z7294 u16 16),Z3085,Z3085⟩⟩,⟨⟨(R Z959 u23 23),(R Z4506 u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1892 45),Z5403,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2556 113),(R Z6730 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3327,(R Z7381 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,Z7413,(R u65 Z24 65)⟩,⟨Z1009,(R Z4578 u96 96),Z1009,Z1009⟩,⟨Z1966,(R Z5669 u96 96),Z1966,Z1966⟩,⟨Z2636,(R Z6775 u16 16),Z2636,Z2636⟩⟩,⟨⟨(R Z190 u72 72),Z3677,(R Z7683 u24 24),(R Z190 u72 72)⟩,⟨(R u90 Z1283 90),Z4728,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2081,(R (R Z5781 u96 96) u126 126),Z2081,Z2081⟩,⟨(R Z2783 u86 86),(R (R Z6931 u16 16) u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u90 Z488 90),Z3866,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1449,Z5042,Z1449,Z1449⟩,⟨(R u43 Z2251 43),Z5853,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2949,Z7090,Z2949,Z2949⟩⟩,⟨⟨(R u78 Z708 78),Z4238,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u43 Z1789 43),Z5300,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2479,(R Z6286 u16 16),Z2479,Z2479⟩,⟨(R u109 Z3145 109),(R Z7318 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z7474,(R u1 Z42 1)⟩,⟨Z1033,Z4612,Z1033,Z1033⟩,⟨Z1992,Z5688,Z1992,Z1992⟩,⟨Z2662,(R Z6825 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7799,(R u65 Z233 65)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z4944,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨Z2155,Z5801,Z2155,Z2155⟩,⟨(R u87 Z2820 87),(R Z6971 u24 24),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z522 43),(R Z3934 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1575 29),(R Z5198 u96 96),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2301 45),Z5870,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z7163,Z2999,Z2999⟩⟩,⟨⟨Z773,Z4294,Z773,Z773⟩,⟨Z1853,Z5359,Z1853,Z1853⟩,⟨(R u113 Z2511 113),(R Z6470 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3241,(R (R Z7337 u16 16) u24 24),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,(R Z7573 u24 24),(R u1 Z89 1)⟩,⟨(R u22 Z1114 22),Z4656,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2032,Z5704,Z2032,Z2032⟩,⟨Z2678,Z6869,Z2678,Z2678⟩⟩,⟨⟨(R u8 Z309 8),Z3774,(R Z7851 u64 64),(R u8 Z309 8)⟩,⟨Z1388,(R Z5000 u126 126),Z1388,Z1388⟩,⟨(R u43 Z2216 43),Z5817,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7012,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z573,Z4104,Z573,Z573⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5256 u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2325 109),Z6080,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3044 107),Z7188,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4492,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,Z5387,Z1879,Z1879⟩,⟨(R u49 Z2528 49),(R Z6700 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3313 u96 96) u126 126),(R Z7357 u16 16),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3635,(R Z7646 u24 24),(R u8 Z152 8)⟩,⟨(R u87 Z1190 87),Z4697,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u8 Z2058 8),(R Z5765 u96 96),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u113 Z2725 113),Z6898,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3829,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1418,Z5026,Z1418,Z1418⟩,⟨(R u107 Z2235 107),(R Z5835 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2882,(R Z7058 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z617,Z4208,Z617,Z617⟩,⟨Z1754,Z5282,Z1754,Z1754⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6236 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3096,(R Z7299 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u87 Z969 87),(R Z4556 u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1913,Z5408,Z1913,Z1913⟩,⟨(R u49 Z2576 49),Z6742,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3351,(R Z7385 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,(R Z7424 u24 24),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z4583 u96 96) u126 126),Z1019,Z1019⟩,⟨Z1970,Z5675,Z1970,Z1970⟩,⟨Z2646,(R Z6781 u24 24),Z2646,Z2646⟩⟩,⟨⟨Z194,Z3683,Z7723,Z194⟩,⟨(R Z1306 u93 93),(R Z4927 u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2089,(R Z5785 u96 96),Z2089,Z2089⟩,⟨Z2787,Z6938,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z498 78),Z3875,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1459,Z5046,Z1459,Z1459⟩,⟨(R u107 Z2271 107),(R Z5858 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2960,(R Z7112 u24 24),Z2960,Z2960⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4243,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R u43 Z1802 43),Z5304,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2483,(R Z6302 u24 24),Z2483,Z2483⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7322 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R Z7501 u24 24),(R u65 Z62 65)⟩,⟨Z1037,Z4624,Z1037,Z1037⟩,⟨Z1996,Z5692,Z1996,Z1996⟩,⟨Z2666,Z6840,Z2666,Z2666⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z3756,(R Z7814 u64 64),(R u22 (R u8 Z250 8) 22)⟩,⟨Z1361,Z4948,Z1361,Z1361⟩,⟨Z2178,(R Z5805 u126 126),Z2178,Z2178⟩,⟨Z2827,(R Z6976 u24 24),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z542 107),Z4076,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,Z5203,Z1582,Z1582⟩,⟨(R u45 Z2310 45),(R Z5968 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3009 43),(R Z7173 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4306 u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1861,(R Z5373 u96 96),Z1861,Z1861⟩,⟨(R u113 Z2515 113),(R Z6480 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3250,(R (R Z7341 u16 16) u24 24),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,Z7584,(R u1 Z104 1)⟩,⟨(R u87 Z1176 87),Z4672,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2046,(R Z5753 u96 96),Z2046,Z2046⟩,⟨(R u49 Z2682 49),(R Z6873 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3797,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1394,(R Z5014 u96 96),Z1394,Z1394⟩,⟨(R u43 Z2222 43),Z5823,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2868,(R Z7021 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z588 u16 16),Z4110,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1678,(R Z5270 u96 96),Z1678,Z1678⟩,⟨Z2329,(R Z6100 u64 64),Z2329,Z2329⟩,⟨Z3061,(R Z7226 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R Z907 u26 26),Z4496,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1883,Z5391,Z1883,Z1883⟩,⟨(R u49 Z2532 49),(R Z6715 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3317,(R Z7370 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3644,(R Z7661 u24 24),(R u8 Z160 8)⟩,⟨(R u87 Z1194 87),(R Z4701 u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2062 8),(R Z5769 u96 96),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u22 Z2743 22),Z6910,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1422,Z5030,Z1422,Z1422⟩,⟨(R u107 Z2239 107),Z5840,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2886,(R Z7063 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4218,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1769,Z5287,Z1769,Z1769⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6246 u16 16) u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3100,(R Z7303 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u87 Z981 87),(R Z4562 u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1930 109),Z5412,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2591 49),(R Z6748 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3366,(R Z7390 u16 16),Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3397,(R Z7395 u16 16),(R u1 Z7 1)⟩,⟨Z993,(R Z4569 u96 96),Z993,Z993⟩,⟨Z1949,(R Z5417 u126 126),Z1949,Z1949⟩,⟨(R u113 Z2613 113),(R (R Z6767 u16 16) u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z177,Z3658,(R Z7667 u24 24),Z177⟩,⟨(R u87 Z1199 87),Z4706,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u8 Z2067 8),(R Z5774 u96 96),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u22 Z2753 22),(R (R Z6920 u16 16) u24 24),(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3858,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1433,Z5035,Z1433,Z1433⟩,⟨(R u43 Z2244 43),(R Z5845 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2891,Z7069,Z2891,Z2891⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4226,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1776,Z5292,Z1776,Z1776⟩,⟨Z2435,(R Z6256 u16 16),Z2435,Z2435⟩,⟨Z3105,(R (R Z7308 u16 16) u24 24),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R Z7432 u24 24),Z35⟩,⟨Z1025,Z4596,Z1025,Z1025⟩,⟨Z1982,Z5681,Z1982,Z1982⟩,⟨Z2651,Z6808,Z2651,Z2651⟩⟩,⟨⟨Z218,Z3708,Z7754,Z218⟩,⟨(R u90 Z1342 90),Z4932,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2100 u72 72),Z5792,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2809 u23 23),Z6953,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),Z3880,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R u29 Z1487 29) u30 30),Z5051,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u107 Z2276 107),Z5863,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2972 u26 26),(R Z7151 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z747 u16 16),Z4250,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),Z5309,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2496 49),(R Z6400 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3232 u64 64),(R Z7329 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,Z7552,(R u65 Z67 65)⟩,⟨Z1042,Z4633,Z1042,Z1042⟩,⟨Z2017,Z5697,Z2017,Z2017⟩,⟨Z2671,Z6846,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z291 78),Z3762,Z7833,(R u78 Z291 78)⟩,⟨Z1367,Z4993,Z1367,Z1367⟩,⟨Z2204,Z5810,Z2204,Z2204⟩,⟨Z2834,Z6988,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z554 107),Z4092,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1615 87),(R Z5248 u96 96),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2316 109),Z6032,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3028 107),(R Z7178 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4475 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1869,(R Z5378 u96 96),Z1869,Z1869⟩,⟨(R u113 Z2521 113),Z6546,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3262,(R Z7348 u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3616,Z7612,(R u65 Z125 65)⟩,⟨(R u87 Z1181 87),Z4680,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2051,(R Z5758 u96 96),Z2051,Z2051⟩,⟨(R u113 Z2708 113),Z6886,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3818,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1407,(R (R Z5019 u96 96) u126 126),Z1407,Z1407⟩,⟨(R u107 Z2227 107),Z5828,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2875,(R Z7033 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z608,(R Z4116 u126 126),Z608,Z608⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5275 u96 96) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2335 45),Z6140,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3077 u64 64),Z7279,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z936,Z4501,Z936,Z936⟩,⟨Z1888,Z5400,Z1888,Z1888⟩,⟨(R u113 Z2553 113),Z6725,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3324,(R Z7377 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7405,(R u65 Z20 65)⟩,⟨Z1003,(R Z4573 u96 96),Z1003,Z1003⟩,⟨Z1962,(R Z5666 u96 96),Z1962,Z1962⟩,⟨Z2626,(R Z6772 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z187,Z3672,(R (R Z7677 u24 24) u64 64),Z187⟩,⟨Z1254,(R Z4716 u126 126),Z1254,Z1254⟩,⟨Z2077,(R Z5778 u96 96),Z2077,Z2077⟩,⟨Z2772,(R Z6927 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3862,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),Z5039,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2248 43),(R Z5850 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2942,Z7077,Z2942,Z2942⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z4234,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1781,Z5297,Z1781,Z1781⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6277 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7314 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R Z7452 u64 64),(R u1 Z39 1)⟩,⟨Z1029,Z4604,Z1029,Z1029⟩,⟨Z1989,(R Z5685 u126 126),Z1989,Z1989⟩,⟨Z2659,(R Z6821 u24 24),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R Z7762 u64 64),(R u65 Z227 65)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z4936,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5796,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2817 87),Z6963,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z516 43),Z3884,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u29 Z1492 29),Z5055,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 Z2298 45),Z5867,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u90 Z2988 90),Z7160,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z758,Z4284,Z758,Z758⟩,⟨Z1837,(R Z5353 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2508 113),(R Z6456 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3237,(R (R Z7333 u16 16) u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R Z7568 u24 24),(R u65 Z71 65)⟩,⟨(R u22 Z1101 22),(R Z4644 u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2022,Z5701,Z2022,Z2022⟩,⟨Z2675,Z6863,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z304 8),Z3767,(R Z7841 u64 64),(R u8 Z304 8)⟩,⟨Z1383,Z4997,Z1383,Z1383⟩,⟨(R u43 Z2212 43),(R Z5814 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2852,Z6997,Z2852,Z2852⟩⟩,⟨⟨Z559,Z4101,Z559,Z559⟩,⟨(R (R Z1621 u93 93) u96 96),Z5253,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 Z2321 109),Z6064,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3037 107),(R Z7184 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4482,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,Z5382,Z1876,Z1876⟩,⟨(R u49 Z2525 49),Z6648,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3298,(R Z7354 u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z141,Z3620,(R Z7639 u24 24),Z141⟩,⟨(R u87 Z1185 87),Z4692,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2055,(R Z5762 u96 96),Z2055,Z2055⟩,⟨(R u113 Z2718 113),Z6895,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3826,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1411,Z5023,Z1411,Z1411⟩,⟨(R u107 Z2232 107),Z5832,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2879,(R Z7054 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z614,Z4120,Z614,Z614⟩,⟨Z1744,Z5279,Z1744,Z1744⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6210,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3087,(R (R Z7295 u16 16) u24 24),Z3087,Z3087⟩⟩,⟨⟨Z960,(R Z4508 u126 126),Z960,Z960⟩,⟨(R u45 Z1898 45),Z5404,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2557 113),(R Z6732 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,(R (R Z7382 u16 16) u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,Z7415,(R u65 Z25 65)⟩,⟨Z1016,(R Z4580 u96 96),Z1016,Z1016⟩,⟨Z1967,(R (R Z5670 u96 96) u126 126),Z1967,Z1967⟩,⟨Z2639,(R Z6776 u16 16),Z2639,Z2639⟩⟩,⟨⟨Z191,Z3679,(R (R Z7684 u24 24) u64 64),Z191⟩,⟨(R u90 Z1284 90),(R Z4732 u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2083,(R Z5782 u96 96),Z2083,Z2083⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z6934 u24 24),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3868,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1453 90),Z5043,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2252 43),Z5854,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2952,Z7101,Z2952,Z2952⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4240,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u43 Z1792 43),(R Z5301 u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2480,(R Z6288 u16 16),Z2480,Z2480⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z7319 u16 16) u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7475,(R u1 Z43 1)⟩,⟨Z1034,(R Z4614 u126 126),Z1034,Z1034⟩,⟨Z1993,Z5689,Z1993,Z1993⟩,⟨Z2663,(R Z6827 u24 24),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z237 65),Z3733,Z7805,(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z4945,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨Z2175,Z5802,Z2175,Z2175⟩,⟨Z2821,(R Z6972 u24 24),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z525 43),Z3954,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u29 Z1576 29),Z5199,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2306 45),(R Z5871 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3002 43),Z7164,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z774,Z4296,Z774,Z774⟩,⟨Z1856,Z5360,Z1856,Z1856⟩,⟨(R u113 Z2512 113),(R Z6472 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3242,(R (R Z7338 u16 16) u24 24),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R Z7574 u24 24),(R u1 Z91 1)⟩,⟨(R (R (R u22 Z1119 22) u24 24) u30 30),Z4660,(R (R (R u22 Z1119 22) u24 24) u30 30),(R (R (R u22 Z1119 22) u24 24) u30 30)⟩,⟨Z2041,(R Z5705 u126 126),Z2041,Z2041⟩,⟨Z2679,Z6870,Z2679,Z2679⟩⟩,⟨⟨(R u87 Z340 87),Z3793,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1391,Z5001,Z1391,Z1391⟩,⟨(R u43 Z2217 43),Z5818,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7015 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z579,Z4106,Z579,Z579⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5257,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2326 109),Z6084,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3045 107),Z7195,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z883,Z4493,Z883,Z883⟩,⟨Z1880,(R Z5388 u126 126),Z1880,Z1880⟩,⟨(R u49 Z2529 49),(R Z6708 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z7358 u16 16),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z156,Z3637,(R Z7648 u24 24),Z156⟩,⟨(R u87 Z1191 87),Z4698,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2059 8),(R (R Z5766 u96 96) u126 126),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u113 Z2726 113),(R Z6901 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3830,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1419,(R Z5027 u126 126),Z1419,Z1419⟩,⟨(R u107 Z2236 107),Z5836,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2883,(R Z7060 u16 16),Z2883,Z2883⟩⟩,⟨⟨Z618,(R Z4214 u96 96),Z618,Z618⟩,⟨Z1755,(R Z5283 u126 126),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6240 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3097,(R Z7300 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z971,(R Z4558 u96 96),Z971,Z971⟩,⟨(R u109 Z1918 109),Z5409,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2577 49),Z6743,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3352,(R Z7386 u16 16),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3439,(R Z7426 u24 24),(R u65 Z29 65)⟩,⟨Z1020,(R (R Z4584 u96 96) u126 126),Z1020,Z1020⟩,⟨Z1973,Z5676,Z1973,Z1973⟩,⟨Z2647,Z6787,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3684,Z7742,(R u1 Z200 1)⟩,⟨(R u94 (R u90 Z1334 90) 94),Z4928,(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z2092,(R (R Z5786 u96 96) u126 126),Z2092,Z2092⟩,⟨Z2790,Z6939,Z2790,Z2790⟩⟩,⟨⟨(R u90 Z499 90),Z3876,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1464 u96 96),Z5047,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u107 Z2272 107),Z5859,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2963,(R Z7114 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z4244,(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨(R u43 Z1804 43),(R Z5305 u126 126),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2484,(R Z6304 u24 24),Z2484,Z2484⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7325 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R Z7507 u24 24),(R u65 Z63 65)⟩,⟨Z1038,Z4628,Z1038,Z1038⟩,⟨Z1999,Z5693,Z1999,Z1999⟩,⟨Z2667,Z6841,Z2667,Z2667⟩⟩,⟨⟨(R u8 Z251 8),Z3758,(R Z7816 u64 64),(R u8 Z251 8)⟩,⟨Z1362,Z4949,Z1362,Z1362⟩,⟨Z2195,Z5806,Z2195,Z2195⟩,⟨(R u87 Z2828 87),(R Z6978 u24 24),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4082 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1584 29),Z5204,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2311 45),(R Z5982 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3011 43),(R Z7174 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4308 u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1862,(R Z5374 u96 96),Z1862,Z1862⟩,⟨(R u113 Z2516 113),(R (R Z6490 u24 24) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3252,(R (R (R Z7342 u16 16) u24 24) u64 64),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,Z7591,(R u65 Z115 65)⟩,⟨(R u87 Z1177 87),Z4673,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2047,(R Z5754 u96 96),Z2047,Z2047⟩,⟨(R u49 Z2688 49),Z6875,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z344,Z3799,Z344,Z344⟩,⟨Z1395,(R Z5015 u96 96),Z1395,Z1395⟩,⟨(R u43 Z2223 43),Z5824,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2870,Z7022,Z2870,Z2870⟩⟩,⟨⟨(R Z590 u16 16),Z4111,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5271 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2330 45),(R Z6108 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,(R Z7232 u24 24),Z3067,Z3067⟩⟩,⟨⟨(R u90 Z923 90),Z4497,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1884,Z5392,Z1884,Z1884⟩,⟨(R u113 Z2549 113),Z6716,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3318,(R Z7372 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3652,(R Z7662 u24 24),Z161⟩,⟨(R u87 Z1195 87),(R Z4702 u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2063,(R Z5770 u96 96),Z2063,Z2063⟩,⟨Z2748,(R Z6916 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨Z1423,Z5031,Z1423,Z1423⟩,⟨(R u107 Z2240 107),(R Z5841 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2887,(R Z7064 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4220,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1770,Z5288,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6248 u16 16) u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3101,(R Z7304 u16 16),Z3101,Z3101⟩⟩,⟨⟨Z986,(R Z4563 u96 96),Z986,Z986⟩,⟨(R u109 Z1931 109),(R Z5413 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),Z6758,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3392,(R (R Z7391 u16 16) u64 64),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R (R Z7397 u16 16) u64 64),(R u1 Z9 1)⟩,⟨Z997,(R Z4570 u96 96),Z997,Z997⟩,⟨Z1950,(R Z5663 u96 96),Z1950,Z1950⟩,⟨(R u113 Z2614 113),(R Z6768 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,Z3665,(R (R Z7672 u24 24) u64 64),Z181⟩,⟨(R u87 Z1200 87),Z4708,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2068 8),(R Z5775 u96 96),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u22 Z2754 22),(R Z6921 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R Z481 u14 14),Z3859,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1437 u26 26),Z5036,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2245 43),Z5846,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u49 Z2902 49),(R Z7070 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z657 109),Z4228,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,Z5294,Z1778,Z1778⟩,⟨(R Z2456 u64 64),(R Z6264 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3108 45),(R Z7309 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R (R Z7433 u24 24) u64 64),(R u1 Z36 1)⟩,⟨Z1026,Z4600,Z1026,Z1026⟩,⟨Z1984,Z5682,Z1984,Z1984⟩,⟨Z2652,Z6812,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3710,Z7755,(R u65 Z221 65)⟩,⟨(R u90 Z1343 90),Z4933,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2101 u72 72),Z5793,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2810 u23 23),(R Z6959 u24 24),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3881,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5052 u126 126),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u107 Z2277 107),(R Z5864 u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2976 90),Z7152,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z748 u16 16),Z4252,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R Z5310 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2505 49),(R Z6404 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),(R Z7330 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,Z7555,(R u65 Z68 65)⟩,⟨(R u29 (R u22 Z1050 22) 29),Z4636,(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨Z2018,Z5698,Z2018,Z2018⟩,⟨Z2672,(R Z6847 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3763,Z7835,(R (R Z296 u72 72) u86 86)⟩,⟨Z1368,Z4994,Z1368,Z1368⟩,⟨Z2205,Z5811,Z2205,Z2205⟩,⟨Z2840,(R Z6991 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z556 107),Z4094,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1616 87),Z5249,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2317 109),Z6044,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3031 107),(R Z7181 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4476 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1870,(R Z5379 u96 96),Z1870,Z1870⟩,⟨Z2522,Z6616,Z2522,Z2522⟩,⟨Z3263,(R Z7349 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,Z7618,(R u65 Z127 65)⟩,⟨(R u87 Z1182 87),Z4684,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2052,(R (R Z5759 u96 96) u126 126),Z2052,Z2052⟩,⟨(R u113 Z2712 113),Z6887,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3821,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1408,(R Z5020 u96 96),Z1408,Z1408⟩,⟨(R u107 Z2228 107),Z5829,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2876,(R Z7037 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z611,Z4117,Z611,Z611⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5276 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2337 45),(R Z6168 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3078 u64 64),(R Z7286 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4503,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1889,(R Z5401 u126 126),Z1889,Z1889⟩,⟨(R u113 Z2554 113),Z6726,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3325,(R Z7378 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,(R Z7411 u24 24),(R u65 Z22 65)⟩,⟨Z1004,(R Z4574 u96 96),Z1004,Z1004⟩,⟨Z1964,(R Z5667 u96 96),Z1964,Z1964⟩,⟨Z2628,(R Z6773 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z188 u72 72),Z3674,(R Z7678 u24 24),(R Z188 u72 72)⟩,⟨(R u29 Z1266 29),Z4720,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2078,(R Z5779 u96 96),Z2078,Z2078⟩,⟨(R Z2781 u126 126),(R Z6928 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3863,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1447,(R Z5040 u126 126),Z1447,Z1447⟩,⟨(R u43 Z2249 43),Z5851,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2946,Z7078,Z2946,Z2946⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4236,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1782,Z5298,Z1782,Z1782⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6278 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7315 u16 16),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,Z7462,(R u1 Z40 1)⟩,⟨Z1031,Z4605,Z1031,Z1031⟩,⟨Z1990,Z5686,Z1990,Z1990⟩,⟨Z2660,(R Z6823 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z231 65),Z3718,Z7763,(R u65 Z231 65)⟩,⟨(R u90 Z1348 90),Z4940,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5799,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2818,Z6965,Z2818,Z2818⟩⟩,⟨⟨(R u43 Z519 43),Z3885,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,(R Z5056 u126 126),Z1572,Z1572⟩,⟨(R u45 Z2299 45),(R Z5868 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2992 90),Z7161,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z764,Z4288,Z764,Z764⟩,⟨Z1849,Z5354,Z1849,Z1849⟩,⟨(R u113 Z2509 113),(R Z6462 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3238,(R (R Z7335 u16 16) u24 24),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z87,Z3575,(R Z7570 u24 24),Z87⟩,⟨(R u22 Z1102 22),Z4648,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2025,Z5702,Z2025,Z2025⟩,⟨Z2676,Z6867,Z2676,Z2676⟩⟩,⟨⟨(R u8 Z305 8),Z3769,(R Z7842 u64 64),(R u8 Z305 8)⟩,⟨Z1384,Z4998,Z1384,Z1384⟩,⟨(R u43 Z2213 43),Z5815,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6999,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5254,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2323 109),Z6070,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3041 107),(R Z7186 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4484,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,Z5384,Z1877,Z1877⟩,⟨(R u49 Z2526 49),(R Z6669 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3307,(R Z7355 u16 16),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3632,(R (R Z7642 u24 24) u64 64),(R u8 Z146 8)⟩,⟨(R u87 Z1186 87),Z4694,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u8 Z2056 8),(R Z5763 u96 96),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u113 Z2719 113),Z6896,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3827,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1412,Z5024,Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R Z5833 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2880,(R Z7055 u16 16),Z2880,Z2880⟩⟩,⟨⟨Z615,Z4192,Z615,Z615⟩,⟨Z1746,Z5280,Z1746,Z1746⟩,⟨(R u109 Z2360 109),(R Z6232 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3089,(R Z7296 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R Z962 u23 23),Z4512,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u45 Z1904 45),Z5405,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2558 113),Z6733,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,(R Z7383 u16 16),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,Z7417,(R u65 Z26 65)⟩,⟨Z1017,(R (R Z4581 u96 96) u126 126),Z1017,Z1017⟩,⟨Z1968,(R Z5671 u96 96),Z1968,Z1968⟩,⟨Z2643,(R Z6777 u16 16),Z2643,Z2643⟩⟩,⟨⟨(R Z192 u72 72),Z3680,(R (R Z7687 u24 24) u64 64),(R Z192 u72 72)⟩,⟨(R u90 Z1290 90),Z4921,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2086,(R Z5783 u96 96),Z2086,Z2086⟩,⟨(R (R Z2785 u86 86) u126 126),Z6935,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),Z3873,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1454 90),Z5044,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2269 107),(R Z5855 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2957,Z7102,Z2957,Z2957⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4241,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u43 Z1793 43),Z5302,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2481,(R (R Z6290 u16 16) u64 64),Z2481,Z2481⟩,⟨(R Z3179 u64 64),(R (R Z7320 u16 16) u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R Z7478 u64 64),(R u1 Z44 1)⟩,⟨Z1035,(R Z4616 u126 126),Z1035,Z1035⟩,⟨Z1994,Z5690,Z1994,Z1994⟩,⟨Z2664,(R (R Z6828 u24 24) u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z7806,(R u65 Z239 65)⟩,⟨(R u90 Z1357 90),Z4946,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2176,Z5803,Z2176,Z2176⟩,⟨(R u87 Z2822 87),(R Z6974 u24 24),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z530 43),Z4056,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1578,Z5200,Z1578,Z1578⟩,⟨(R u45 Z2308 45),(R Z5872 u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3005 43),Z7165,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z775,Z4300,Z775,Z775⟩,⟨Z1858,(R Z5361 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2513 113),(R Z6476 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3244,(R (R Z7339 u16 16) u24 24),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R Z7576 u24 24),(R u1 Z100 1)⟩,⟨(R (R (R u22 Z1121 22) u24 24) u30 30),Z4664,(R (R (R u22 Z1121 22) u24 24) u30 30),(R (R (R u22 Z1121 22) u24 24) u30 30)⟩,⟨Z2043,Z5706,Z2043,Z2043⟩,⟨Z2680,Z6871,Z2680,Z2680⟩⟩,⟨⟨Z341,Z3794,Z341,Z341⟩,⟨Z1392,(R Z5012 u96 96),Z1392,Z1392⟩,⟨(R u43 Z2218 43),(R Z5821 u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7016,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4107,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5268 u96 96),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2327 109),Z6088,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3047,(R Z7203 u24 24),Z3047,Z3047⟩⟩,⟨⟨(R u22 Z895 22),Z4494,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1881,Z5389,Z1881,Z1881⟩,⟨(R u49 Z2530 49),(R Z6712 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3315 u96 96),(R Z7360 u16 16),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3639,(R Z7649 u24 24),(R u8 Z158 8)⟩,⟨(R u87 Z1192 87),Z4699,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2060,(R Z5767 u96 96),Z2060,Z2060⟩,⟨Z2731,Z6902,Z2731,Z2731⟩⟩,⟨⟨Z406,Z3831,Z406,Z406⟩,⟨Z1420,Z5028,Z1420,Z1420⟩,⟨(R u107 Z2237 107),(R Z5837 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2884,(R Z7061 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u45 Z631 45),(R Z4216 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1756,Z5284,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3098,(R Z7301 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u87 Z979 87),(R Z4560 u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1924 109),(R Z5410 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),Z6744,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3355,(R (R Z7387 u16 16) u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3460,(R Z7428 u24 24),(R u65 Z30 65)⟩,⟨Z1021,(R Z4586 u96 96),Z1021,Z1021⟩,⟨Z1976,Z5677,Z1976,Z1976⟩,⟨Z2648,(R Z6794 u24 24),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z206 1),Z3686,Z7744,(R u1 Z206 1)⟩,⟨(R u94 (R u90 Z1338 90) 94),Z4929,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R Z2097 u72 72),(R Z5787 u96 96),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2795,Z6940,Z2795,Z2795⟩⟩,⟨⟨Z500,Z3877,Z500,Z500⟩,⟨(R u29 Z1477 29),Z5048,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2273 107),(R Z5860 u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2968 u26 26),Z7131,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4246 u126 126),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1807,Z5306,Z1807,Z1807⟩,⟨Z2485,Z6320,Z2485,Z2485⟩,⟨(R Z3183 u30 30),(R Z7326 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R Z7508 u24 24),(R u65 Z64 65)⟩,⟨Z1039,Z4629,Z1039,Z1039⟩,⟨Z2006,Z5694,Z2006,Z2006⟩,⟨Z2668,Z6842,Z2668,Z2668⟩⟩,⟨⟨(R u8 Z260 8),Z3759,Z7818,(R u8 Z260 8)⟩,⟨Z1363,(R Z4950 u126 126),Z1363,Z1363⟩,⟨Z2201,Z5807,Z2201,Z2201⟩,⟨Z2830,(R Z6979 u24 24),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z547 107),(R Z4084 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1585 29),Z5205,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2312 45),Z6006,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),(R Z7175 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z810,Z4312,Z810,Z810⟩,⟨Z1863,(R Z5375 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2517 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3258,(R Z7343 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z7593,(R u65 Z116 65)⟩,⟨(R u87 Z1178 87),Z4674,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2048,(R Z5755 u96 96),Z2048,Z2048⟩,⟨(R u49 Z2694 49),Z6876,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3800,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1397,(R Z5016 u96 96),Z1397,Z1397⟩,⟨(R u43 Z2224 43),Z5825,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2871,Z7023,Z2871,Z2871⟩⟩,⟨⟨(R Z591 u16 16),Z4112,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5272 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2331 45),Z6112,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3073 u64 64),(R Z7234 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 Z924 90),Z4498,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1885,Z5393,Z1885,Z1885⟩,⟨(R u113 Z2550 113),Z6718,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3320,(R Z7373 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z165,Z3653,(R Z7663 u24 24),Z165⟩,⟨(R u87 Z1196 87),(R Z4703 u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u8 Z2064 8),(R Z5771 u96 96),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u22 Z2749 22),(R Z6917 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨Z1430,Z5032,Z1430,Z1430⟩,⟨(R u107 Z2241 107),Z5842,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2888,(R Z7065 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4221,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1772,Z5289,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6250 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3102,(R Z7305 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z989,(R Z4564 u96 96),Z989,Z989⟩,⟨Z1939,Z5414,Z1939,Z1939⟩,⟨(R u113 Z2603 113),(R Z6764 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3393,(R Z7392 u16 16),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7398,(R u1 Z18 1)⟩,⟨Z998,(R Z4571 u96 96),Z998,Z998⟩,⟨Z1955,(R Z5664 u96 96),Z1955,Z1955⟩,⟨(R u113 Z2616 113),(R Z6769 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z182,Z3670,(R Z7674 u24 24),Z182⟩,⟨(R u87 Z1234 87),Z4710,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u8 Z2069 8),(R Z5776 u96 96),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2755,(R Z6922 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3860,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),Z5037,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2246 43),(R Z5848 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2924 113),Z7074,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4232,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,Z5295,Z1779,Z1779⟩,⟨(R Z2457 u16 16),(R Z6266 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3113 45),(R Z7310 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z7440,(R u1 Z37 1)⟩,⟨Z1027,Z4601,Z1027,Z1027⟩,⟨Z1985,Z5683,Z1985,Z1985⟩,⟨Z2653,(R Z6817 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z225 65),Z3712,(R Z7758 u64 64),(R u65 Z225 65)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z4934,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5794 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,Z6960,Z2815,Z2815⟩⟩,⟨⟨(R u90 Z505 90),Z3882,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5053,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u107 Z2278 107),Z5865,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2982 90),Z7158,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4268,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),Z5311,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2506 113),Z6420,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),(R (R Z7331 u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,(R Z7556 u64 64),(R u65 Z69 65)⟩,⟨(R u29 (R u22 Z1051 22) 29),Z4640,(R u29 (R u22 Z1051 22) 29),(R u29 (R u22 Z1051 22) 29)⟩,⟨Z2020,Z5699,Z2020,Z2020⟩,⟨Z2673,Z6857,Z2673,Z2673⟩⟩,⟨⟨Z300,Z3764,(R Z7836 u64 64),Z300⟩,⟨Z1369,Z4995,Z1369,Z1369⟩,⟨Z2206,(R Z5812 u126 126),Z2206,Z2206⟩,⟨Z2841,Z6993,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z557 107),Z4096,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1617,Z5250,Z1617,Z1617⟩,⟨(R u109 Z2319 109),(R Z6054 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3033 107),(R Z7182 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4478,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1873,(R (R Z5380 u96 96) u126 126),Z1873,Z1873⟩,⟨(R u49 Z2523 49),(R Z6625 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3295,(R Z7351 u16 16),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R Z7622 u64 64),(R u65 Z128 65)⟩,⟨(R u87 Z1183 87),(R Z4686 u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u8 Z2053 8),(R Z5760 u96 96),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u113 Z2713 113),Z6888,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3823,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1409,Z5021,Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R Z5830 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2877,Z7047,Z2877,Z2877⟩⟩,⟨⟨Z612,Z4118,Z612,Z612⟩,⟨Z1731,Z5277,Z1731,Z1731⟩,⟨(R u109 Z2356 109),(R Z6170 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3080,(R Z7293 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R Z958 u23 23),Z4504,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1890,Z5402,Z1890,Z1890⟩,⟨(R u113 Z2555 113),Z6727,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3326,(R Z7379 u16 16),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,Z7412,(R u65 Z23 65)⟩,⟨Z1005,(R Z4576 u96 96),Z1005,Z1005⟩,⟨Z1965,(R Z5668 u96 96),Z1965,Z1965⟩,⟨Z2633,(R Z6774 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R Z189 u72 72),Z3675,(R (R Z7681 u24 24) u64 64),(R Z189 u72 72)⟩,⟨(R Z1278 u26 26),(R Z4724 u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2080,(R Z5780 u96 96),Z2080,Z2080⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6930 u16 16),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),Z3864,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1448,Z5041,Z1448,Z1448⟩,⟨(R u43 Z2250 43),(R Z5852 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2947,Z7089,Z2947,Z2947⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4237,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1784,Z5299,Z1784,Z1784⟩,⟨Z2478,(R Z6280 u16 16),Z2478,Z2478⟩,⟨(R u109 Z3143 109),(R Z7316 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7464,(R u1 Z41 1)⟩,⟨Z1032,Z4608,Z1032,Z1032⟩,⟨Z1991,Z5687,Z1991,Z1991⟩,⟨Z2661,(R Z6824 u24 24),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7765 u64 64),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z4942 u96 96),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5800 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2819,(R Z6970 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z521 43),Z3886,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u29 Z1573 29),Z5196,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2300 45),(R Z5869 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2993 u126 126),(R Z7162 u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z772,Z4292,Z772,Z772⟩,⟨Z1850,Z5358,Z1850,Z1850⟩,⟨(R u113 Z2510 113),(R Z6464 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3239,(R (R Z7336 u16 16) u24 24),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z88,Z3579,(R Z7572 u24 24),Z88⟩,⟨(R u22 Z1105 22),Z4652,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2026,(R Z5703 u126 126),Z2026,Z2026⟩,⟨Z2677,(R Z6868 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z307 8),Z3773,(R Z7848 u64 64),(R u8 Z307 8)⟩,⟨Z1385,Z4999,Z1385,Z1385⟩,⟨(R u43 Z2214 43),(R Z5816 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2863 u24 24),(R Z7000 u64 64),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z568,Z4103,Z568,Z568⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5255,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2324 109),Z6072,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3042 107),(R (R Z7187 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4488,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1878,Z5385,Z1878,Z1878⟩,⟨(R u49 Z2527 49),Z6696,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3312 u96 96) u126 126),(R Z7356 u16 16),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3633,(R Z7644 u24 24),(R u8 Z148 8)⟩,⟨(R u87 Z1188 87),Z4696,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2057,(R Z5764 u96 96),Z2057,Z2057⟩,⟨(R u113 Z2720 113),Z6897,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3828,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1413,Z5025,Z1413,Z1413⟩,⟨(R u107 Z2234 107),Z5834,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2881,(R (R Z7056 u16 16) u24 24),Z2881,Z2881⟩⟩,⟨⟨Z616,Z4206,Z616,Z616⟩,⟨Z1749,Z5281,Z1749,Z1749⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6234 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3091,(R Z7297 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R u87 Z967 87),(R Z4554 u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u45 Z1905 45),(R Z5406 u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2575,(R Z6736 u24 24),Z2575,Z2575⟩,⟨Z3339,(R Z7384 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3436,(R Z7422 u64 64),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z4582 u96 96) u126 126),Z1018,Z1018⟩,⟨Z1969,Z5674,Z1969,Z1969⟩,⟨Z2645,(R (R Z6778 u16 16) u64 64),Z2645,Z2645⟩⟩,⟨⟨(R Z193 u72 72),Z3682,Z7708,(R Z193 u72 72)⟩,⟨Z1296,Z4925,Z1296,Z1296⟩,⟨Z2087,(R (R Z5784 u96 96) u126 126),Z2087,Z2087⟩,⟨(R (R Z2786 u86 86) u126 126),Z6936,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3874,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1455 90),(R Z5045 u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2270 107),Z5856,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2958,(R Z7108 u24 24),Z2958,Z2958⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z4242,(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨(R u43 Z1801 43),Z5303,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2482,(R (R Z6292 u16 16) u64 64),Z2482,Z2482⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7321 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R Z7485 u64 64),(R u1 Z45 1)⟩,⟨Z1036,Z4620,Z1036,Z1036⟩,⟨Z1995,(R Z5691 u126 126),Z1995,Z1995⟩,⟨Z2665,Z6833,Z2665,Z2665⟩⟩,⟨⟨Z247,Z3739,(R Z7807 u64 64),Z247⟩,⟨Z1360,Z4947,Z1360,Z1360⟩,⟨Z2177,Z5804,Z2177,Z2177⟩,⟨(R u87 Z2823 87),(R Z6975 u24 24),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4074,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1579,Z5202,Z1579,Z1579⟩,⟨(R u45 Z2309 45),(R Z5966 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3007 43),(R Z7172 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z776,Z4304,Z776,Z776⟩,⟨Z1859,Z5362,Z1859,Z1859⟩,⟨(R u113 Z2514 113),(R Z6477 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3246,(R (R Z7340 u16 16) u24 24),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R (R Z7577 u24 24) u64 64),(R u1 Z101 1)⟩,⟨(R u87 Z1175 87),(R Z4668 u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2044,(R Z5707 u126 126),Z2044,Z2044⟩,⟨Z2681,Z6872,Z2681,Z2681⟩⟩,⟨⟨(R u87 Z342 87),Z3795,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1393,(R Z5013 u96 96),Z1393,Z1393⟩,⟨(R u43 Z2221 43),Z5822,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2867,Z7018,Z2867,Z2867⟩⟩,⟨⟨(R Z587 u16 16),Z4108,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5269 u96 96),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2328 109),Z6092,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,Z7210,Z3052,Z3052⟩⟩,⟨⟨(R u22 Z896 22),Z4495,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1882,Z5390,Z1882,Z1882⟩,⟨(R u49 Z2531 49),Z6713,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3316 u96 96) u126 126),(R (R Z7361 u16 16) u64 64),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3641,(R (R Z7651 u24 24) u64 64),(R u8 Z159 8)⟩,⟨(R u87 Z1193 87),Z4700,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2061,(R Z5768 u96 96),Z2061,Z2061⟩,⟨Z2734,(R Z6905 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1421,Z5029,Z1421,Z1421⟩,⟨(R u107 Z2238 107),Z5838,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2885,(R Z7062 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u45 Z633 45),Z4217,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1768,Z5286,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3099,(R Z7302 u16 16),Z3099,Z3099⟩⟩,⟨⟨(R u87 Z980 87),(R Z4561 u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1925 109),Z5411,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),(R Z6747 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3357,(R Z7388 u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3462,(R Z7429 u24 24),(R u65 Z32 65)⟩,⟨Z1022,(R Z4588 u96 96),Z1022,Z1022⟩,⟨Z1979,(R Z5678 u126 126),Z1979,Z1979⟩,⟨Z2649,Z6800,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z207 1),Z3688,(R Z7747 u64 64),(R u1 Z207 1)⟩,⟨(R u94 (R u90 Z1339 90) 94),Z4930,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R Z2098 u72 72),(R (R Z5788 u96 96) u126 126),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2801,(R Z6945 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u90 Z501 90),Z3878,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u29 Z1480 29),(R Z5049 u126 126),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u107 Z2274 107),Z5861,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2970 u26 26),Z7132,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z724,(R Z4248 u126 126),Z724,Z724⟩,⟨(R u107 Z1815 107),Z5307,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2486,(R Z6348 u64 64),Z2486,Z2486⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7327 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,Z7518,(R u65 Z65 65)⟩,⟨Z1040,Z4630,Z1040,Z1040⟩,⟨Z2012,Z5695,Z2012,Z2012⟩,⟨Z2669,Z6843,Z2669,Z2669⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3760,Z7821,(R u22 (R u8 Z263 8) 22)⟩,⟨Z1364,Z4951,Z1364,Z1364⟩,⟨Z2202,Z5808,Z2202,Z2202⟩,⟨(R u87 Z2831 87),(R Z6980 u24 24),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z548 107),Z4088,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1588 29),(R Z5206 u126 126),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2313 109),Z6008,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3018 43),(R (R Z7176 u16 16) u24 24),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4473 u96 96),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1866,(R Z5376 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2518 113),(R Z6532 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3260,(R Z7346 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R Z7596 u64 64),(R u65 Z117 65)⟩,⟨(R u87 Z1179 87),Z4675,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2049,(R Z5756 u96 96),Z2049,Z2049⟩,⟨(R u49 Z2699 49),(R Z6880 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3810,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1403,(R Z5017 u96 96),Z1403,Z1403⟩,⟨(R u43 Z2225 43),(R Z5826 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,Z7024,Z2872,Z2872⟩⟩,⟨⟨Z599,(R Z4114 u126 126),Z599,Z599⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5273 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2332 45),Z6120,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3074 u64 64),(R (R Z7237 u24 24) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u90 Z929 90),Z4499,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1886,(R Z5395 u126 126),Z1886,Z1886⟩,⟨(R u113 Z2551 113),(R Z6719 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3322,(R Z7374 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z175,Z3654,(R Z7664 u24 24),Z175⟩,⟨(R u87 Z1197 87),(R Z4704 u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2065 8),(R (R Z5772 u96 96) u126 126),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u22 Z2750 22),(R Z6918 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z463,Z3849,Z463,Z463⟩,⟨Z1431,Z5033,Z1431,Z1431⟩,⟨Z2242,Z5843,Z2242,Z2242⟩,⟨Z2889,(R Z7066 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4222,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1774,(R Z5290 u126 126),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6252 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3103,(R (R Z7306 u16 16) u64 64),Z3103,Z3103⟩⟩,⟨⟨Z991,(R Z4566 u96 96),Z991,Z991⟩,⟨Z1943,(R Z5415 u126 126),Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R Z6765 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3394,(R Z7393 u16 16),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41860 ok41860)
