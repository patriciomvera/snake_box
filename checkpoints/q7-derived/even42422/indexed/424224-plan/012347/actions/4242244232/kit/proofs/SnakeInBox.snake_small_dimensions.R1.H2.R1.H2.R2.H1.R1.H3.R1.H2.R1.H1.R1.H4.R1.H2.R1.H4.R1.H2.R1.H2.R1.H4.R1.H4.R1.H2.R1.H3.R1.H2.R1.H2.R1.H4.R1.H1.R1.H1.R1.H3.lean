import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32342 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207141) (lf 6909076073117716) (lf 3589)) (node (lf 30781297317) (lf 13768365740086) (lf 30781297317) (lf 30781297317)) (node (lf 8809037429298330) (lf 24444431388) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 120551) (lf 17070915889216) (lf 120551) (lf 120551))) (node (node (lf 5509489161) (lf 210255) (lf 8174890991509540) (lf 5509489161)) (node (lf 5372024291182269986) (lf 16791568) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 100933) (lf 8949358694788126) (lf 100933) (lf 100933)) (node (lf 28087851) (lf 13081955302460) (lf 28087851) (lf 28087851))) (node (node (lf 11978432910470) (lf 51150883) (lf 8177093504442430) (lf 11978432910470)) (node (lf 14911036967) (lf 28476211216) (lf 14911036967) (lf 14911036967)) (node (lf 10354461197) (lf 11980291202092) (lf 10354461197) (lf 10354461197)) (node (lf 64349875) (lf 6697968228399112) (lf 64349875) (lf 64349875))) (node (node (lf 19253271211028) (lf 26894700572) (lf 19253271211028) (lf 19253271211028)) (node (lf 16016917) (lf 7471889128649752) (lf 16016917) (lf 16016917)) (node (lf 108231) (lf 7473266470984750) (lf 108231) (lf 108231)) (node (lf 33349183) (lf 8174475453420556) (lf 33349183) (lf 33349183)))) (node (node (node (lf 83595) (lf 201009) (lf 12254388970534) (lf 83595)) (node (lf 23532490375) (lf 26886312000) (lf 23532490375) (lf 23532490375)) (node (lf 97855) (lf 27669331996) (lf 97855) (lf 97855)) (node (lf 28625445) (lf 17488066179148) (lf 28625445) (lf 28625445))) (node (node (lf 3938827) (lf 217431) (lf 8174891259944998) (lf 3938827)) (node (lf 8200149547) (lf 17063668104208) (lf 8200149547) (lf 8200149547)) (node (lf 101959) (lf 8739489411272734) (lf 101959) (lf 101959)) (node (lf 12814616116631596) (lf 11014210853896) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 9575649051678728) (lf 42762256) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 25682075303) (lf 17488066179088) (lf 25682075303) (lf 25682075303)) (node (lf 27836386959) (lf 7049679344792620) (lf 27836386959) (lf 27836386959)) (node (lf 17075377129684) (lf 8599298724896776) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 7616019) (lf 11841668929566) (lf 7616019) (lf 7616019)) (node (lf 10915271640894486) (lf 17475181254680) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 65385173) (lf 14592978747446) (lf 65385173) (lf 65385173)) (node (lf 206083) (lf 8175712404011020) (lf 206083) (lf 206083)))) (node (node (node (lf 37032581) (lf 212283) (lf 12942925920304) (lf 37032581)) (node (lf 14105727527) (lf 17481641819208) (lf 14105727527) (lf 14105727527)) (node (lf 17062196767) (lf 17070915889180) (lf 17062196767) (lf 17062196767)) (node (lf 27577895) (lf 14523468636172) (lf 27577895) (lf 27577895))) (node (node (lf 10342373899) (lf 209257) (lf 8175716430542890) (lf 10342373899)) (node (lf 14645746213) (lf 13766999693328) (lf 14645746213) (lf 14645746213)) (node (lf 10890807817) (lf 7048716735240232) (lf 10890807817) (lf 10890807817)) (node (lf 62772943) (lf 11291504691208) (lf 62772943) (lf 62772943))) (node (node (lf 7614997) (lf 34124367376) (lf 7614997) (lf 7614997)) (node (lf 8386960926002318) (lf 7258858749180952) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 43603) (lf 8950597524426796) (lf 43603) (lf 43603)) (node (lf 127609) (lf 6695219986180108) (lf 127609) (lf 127609))) (node (node (lf 5119330265992800268) (lf 17063668123166) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 65367705) (lf 14589757504540) (lf 65367705) (lf 65367705)) (node (lf 63051) (lf 13768878751802) (lf 63051) (lf 63051)) (node (lf 197903) (lf 12940773718030) (lf 197903) (lf 197903)))) (node (node (node (lf 37556871) (lf 206149) (lf 16243071440956) (lf 37556871)) (node (lf 31317118601) (lf 11840162639888) (lf 31317118601) (lf 31317118601)) (node (lf 17480431529134) (lf 8737565265909790) (lf 17480431529134) (lf 17480431529134)) (node (lf 14119375401) (lf 28364587050) (lf 14119375401) (lf 14119375401))) (node (node (lf 45161092) (lf 214393) (lf 8316454993688626) (lf 45161092)) (node (lf 25413638797) (lf 13768341875728) (lf 25413638797) (lf 25413638797)) (node (lf 31327621769) (lf 22568534056) (lf 31327621769) (lf 31327621769)) (node (lf 62771889) (lf 6626087655197704) (lf 62771889) (lf 62771889))) (node (node (lf 6565383) (lf 14182424550424) (lf 6565383) (lf 6565383)) (node (lf 46489257) (lf 8737564460603416) (lf 46489257) (lf 46489257)) (node (lf 14872050501780) (lf 8949360842271790) (lf 14872050501780) (lf 14872050501780)) (node (lf 66975475) (lf 16789063919628) (lf 66975475) (lf 66975475))) (node (node (lf 13078081645710) (lf 23105394723) (lf 13078081645710) (lf 13078081645710)) (node (lf 5660817894048289818) (lf 13766999693340) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 48671) (lf 8951011720338490) (lf 48671) (lf 48671)) (node (lf 220441) (lf 12253580518420) (lf 220441) (lf 220441))))) (node (node (node (node (lf 34311) (lf 202023) (lf 11429486808100) (lf 34311)) (node (lf 15691170269858) (lf 14180682603574) (lf 15691170269858) (lf 15691170269858)) (node (lf 8740173357) (lf 14592978742300) (lf 8740173357) (lf 8740173357)) (node (lf 124651) (lf 17069305272392) (lf 124651) (lf 124651))) (node (node (lf 4757210232804084740) (lf 218447) (lf 6697971986495524) (lf 4757210232804084740)) (node (lf 25144679083) (lf 28476192784) (lf 25144679083) (lf 25144679083)) (node (lf 11428727301) (lf 7260783699850270) (lf 11428727301) (lf 11428727301)) (node (lf 62248619) (lf 11013942417416) (lf 62248619) (lf 62248619))) (node (node (lf 14179607584390) (lf 17578000) (lf 14179607584390) (lf 14179607584390)) (node (lf 6319525391) (lf 14595394670608) (lf 6319525391) (lf 6319525391)) (node (lf 5984586550283113540) (lf 7471067179277356) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 125557) (lf 8316449356544008) (lf 125557) (lf 125557))) (node (node (lf 21649239701) (lf 27700010012) (lf 21649239701) (lf 21649239701)) (node (lf 30696981) (lf 20421050392) (lf 30696981) (lf 30696981)) (node (lf 102039) (lf 8951422426589230) (lf 102039) (lf 102039)) (node (lf 34291182782) (lf 6626775386841100) (lf 34291182782) (lf 34291182782)))) (node (node (node (lf 6836920372497540) (lf 199987) (lf 14315973287974) (lf 6836920372497540)) (node (lf 31052357287) (lf 27691621440) (lf 31052357287) (lf 31052357287)) (node (lf 17062723131) (lf 26863505436) (lf 17062723131) (lf 17062723131)) (node (lf 62247653) (lf 8953901428043860) (lf 62247653) (lf 62247653))) (node (node (lf 37558923) (lf 215387) (lf 8175853332626470) (lf 37558923)) (node (lf 6051088909) (lf 12804386476048) (lf 6051088909) (lf 6051088909)) (node (lf 60658375) (lf 17063668127774) (lf 60658375) (lf 60658375)) (node (lf 121573) (lf 7328125834763272) (lf 121573) (lf 121573))) (node (node (lf 9575653213214728) (lf 51157008) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 32124526223) (lf 12802238986264) (lf 32124526223) (lf 32124526223)) (node (lf 16383207117966) (lf 8738529217639468) (lf 16383207117966) (lf 16383207117966)) (node (lf 31254071) (lf 5780013988191244) (lf 31254071) (lf 31254071))) (node (node (lf 41760403) (lf 21223196190) (lf 41760403) (lf 41760403)) (node (lf 64843443) (lf 8740313239693336) (lf 64843443) (lf 64843443)) (node (lf 111257) (lf 7472855227863094) (lf 111257) (lf 111257)) (node (lf 220075) (lf 8316587332369420) (lf 220075) (lf 220075)))) (node (node (node (lf 39131781) (lf 199997) (lf 16241460828208) (lf 39131781)) (node (lf 14103628297) (lf 33337176140) (lf 14103628297) (lf 14103628297)) (node (lf 17062190623) (lf 11566095290398) (lf 17062190623) (lf 17062190623)) (node (lf 64869095) (lf 13075512851468) (lf 64869095) (lf 64869095))) (node (node (lf 10346570253) (lf 204141) (lf 8175853869497386) (lf 10346570253)) (node (lf 23801976485) (lf 17065547159568) (lf 23801976485) (lf 23801976485)) (node (lf 5911824443228325896) (lf 8737566608087080) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62770863) (lf 13078211099656) (lf 62770863) (lf 62770863))) (node (node (lf 22297109) (lf 13421544225816) (lf 22297109) (lf 22297109)) (node (lf 6589012497) (lf 11565293129752) (lf 6589012497) (lf 6589012497)) (node (lf 108227) (lf 17477865609260) (lf 108227) (lf 108227)) (node (lf 65399529) (lf 8384069859026956) (lf 65399529) (lf 65399529))) (node (node (lf 10069198377858070) (lf 11842341328936) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 65105048) (lf 11979749609500) (lf 65105048) (lf 65105048)) (node (lf 108235) (lf 17067426218042) (lf 108235) (lf 108235)) (node (lf 211217) (lf 8385581955961870) (lf 211217) (lf 211217)))) (node (node (node (lf 39657095) (lf 211273) (lf 6626091413294116) (lf 39657095)) (node (lf 44386953) (lf 13764315328528) (lf 44386953) (lf 44386953)) (node (lf 8740698673) (lf 11978412153886) (lf 8740698673) (lf 8740698673)) (node (lf 65393383) (lf 14525085546532) (lf 65393383) (lf 65393383))) (node (node (lf 6316368399) (lf 221561) (lf 8316592432643122) (lf 6316368399)) (node (lf 6626779844921484) (lf 17066889341968) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 8177095005538440) (lf 17477328732200) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62235313) (lf 8385306272746504) (lf 62235313) (lf 62235313))) (node (node (lf 14433815) (lf 21918923804) (lf 14433815) (lf 14433815)) (node (lf 30174771) (lf 7471064494922776) (lf 30174771) (lf 30174771)) (node (lf 45639) (lf 13767268139054) (lf 45639) (lf 45639)) (node (lf 65918651) (lf 6696319497816076) (lf 65918651) (lf 65918651))) (node (node (lf 20003) (lf 17068647837740) (lf 20003) (lf 20003)) (node (lf 25416263339) (lf 17065547159580) (lf 25416263339) (lf 25416263339)) (node (lf 110752) (lf 26863505472) (lf 110752) (lf 110752)) (node (lf 217373) (lf 14315164835860) (lf 217373) (lf 217373))))) (node (node (node (node (lf 75397) (lf 197931) (lf 12941315307556) (lf 75397)) (node (lf 85543) (lf 25007259706) (lf 85543) (lf 85543)) (node (lf 8202770973) (lf 13768878748700) (lf 8202770973) (lf 8202770973)) (node (lf 8530729332999330) (lf 8740319682144328) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 4758337233298133508) (lf 211285) (lf 8386821859342372) (lf 4758337233298133508)) (node (lf 31590276779) (lf 11978407427088) (lf 31590276779) (lf 31590276779)) (node (lf 30791799493) (lf 13765120655390) (lf 30791799493) (lf 30791799493)) (node (lf 65918635) (lf 6272457225279496) (lf 65918635) (lf 65918635))) (node (node (lf 6581132809) (lf 23128201232) (lf 6581132809) (lf 6581132809)) (node (lf 14910510607) (lf 28476217360) (lf 14910510607) (lf 14910510607)) (node (lf 14919441935) (lf 12530047020076) (lf 14919441935) (lf 14919441935)) (node (lf 13096848487663700) (lf 8175849306094600) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 42283669) (lf 28505319452) (lf 42283669) (lf 42283669)) (node (lf 30689813) (lf 17475181248536) (lf 30689813) (lf 30689813)) (node (lf 23374409) (lf 12806270252086) (lf 23374409) (lf 23374409)) (node (lf 33354305) (lf 8174887770284044) (lf 33354305) (lf 33354305)))) (node (node (node (lf 9703941) (lf 219445) (lf 12117486886954) (lf 9703941)) (node (lf 8104385361822854) (lf 33328787520) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8740691487) (lf 17481623703580) (lf 8740691487) (lf 8740691487)) (node (lf 64346853) (lf 12112906444808) (lf 64346853) (lf 64346853))) (node (node (lf 40705675) (lf 220075) (lf 6908254392180778) (lf 40705675)) (node (lf 14641550861) (lf 14178781253648) (lf 14641550861) (lf 14641550861)) (node (lf 60657287) (lf 8951007962242078) (lf 60657287) (lf 60657287)) (node (lf 122479) (lf 6202638236395528) (lf 122479) (lf 122479))) (node (node (lf 40708755) (lf 28476212752) (lf 40708755) (lf 40708755)) (node (lf 25681548943) (lf 14176633763864) (lf 25681548943) (lf 25681548943)) (node (lf 10892384785) (lf 14179318136876) (lf 10892384785) (lf 10892384785)) (node (lf 65400551) (lf 7328126371634188) (lf 65400551) (lf 65400551))) (node (node (lf 49100427) (lf 13770109259806) (lf 49100427) (lf 49100427)) (node (lf 48058007) (lf 11840967949340) (lf 48058007) (lf 48058007)) (node (lf 48733) (lf 14592978753590) (lf 48733) (lf 48733)) (node (lf 201993) (lf 8388193027661836) (lf 201993) (lf 201993)))) (node (node (node (lf 51718789) (lf 215361) (lf 13492950173746) (lf 51718789)) (node (lf 44388005) (lf 14596220692558) (lf 44388005) (lf 44388005)) (node (lf 25684696735) (lf 6133921711937566) (lf 25684696735) (lf 25684696735)) (node (lf 62770887) (lf 14522663851022) (lf 62770887) (lf 62770887))) (node (node (lf 4830534739116168196) (lf 201071) (lf 7331292299425840) (lf 4830534739116168196)) (node (lf 25412589221) (lf 23370685456) (lf 25412589221) (lf 25412589221)) (node (lf 28104298121) (lf 7471066642406440) (lf 28104298121) (lf 28104298121)) (node (lf 34288293551) (lf 5992631513925640) (lf 34288293551) (lf 34288293551))) (node (node (lf 14588969297028) (lf 13424765463576) (lf 14588969297028) (lf 14588969297028)) (node (lf 8737020457) (lf 6133920906631192) (lf 8737020457) (lf 8737020457)) (node (lf 15725791765) (lf 8740315924047916) (lf 15725791765) (lf 15725791765)) (node (lf 128635) (lf 12116139466764) (lf 128635) (lf 128635))) (node (node (lf 21650814607) (lf 12530072972332) (lf 21650814607) (lf 21650814607)) (node (lf 95803) (lf 14178781253660) (lf 95803) (lf 95803)) (node (lf 104091) (lf 8739493169369146) (lf 104091) (lf 104091)) (node (lf 218385) (lf 8316450161850382) (lf 218385) (lf 218385)))) (node (node (node (lf 52252295) (lf 221513) (lf 6626366291203108) (lf 52252295)) (node (lf 61170345) (lf 17062862794768) (lf 61170345) (lf 61170345)) (node (lf 21998972991536) (lf 8948808938970142) (lf 21998972991536) (lf 21998972991536)) (node (lf 65393321) (lf 14525087119402) (lf 65393321) (lf 65393321))) (node (node (lf 10611334663) (lf 210303) (lf 8317006091683900) (lf 10611334663)) (node (lf 8316454338906252) (lf 24984450064) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 104011) (lf 8950596987555880) (lf 104011) (lf 104011)) (node (lf 16386971771056) (lf 7330049980126216) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 48050839) (lf 26217568284) (lf 48050839) (lf 48050839)) (node (lf 5516420955310408722) (lf 12527362665496) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 42519) (lf 17065815605294) (lf 42519) (lf 42519)) (node (lf 65661164) (lf 8385169370662924) (lf 65661164) (lf 65661164))) (node (node (lf 85667) (lf 12805194150958) (lf 85667) (lf 85667)) (node (lf 25684694683) (lf 23370685468) (lf 25684694683) (lf 25684694683)) (node (lf 54885) (lf 17481623703616) (lf 54885) (lf 54885)) (node (lf 213279) (lf 6274108103346196) (lf 213279) (lf 213279))))) (node (node (node (node (lf 75399) (lf 208171) (lf 16239850215460) (lf 75399)) (node (lf 5299825134215644166) (lf 26221254714) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 16013853) (lf 17067426214940) (lf 16013853) (lf 16013853)) (node (lf 27576901) (lf 17070110579788) (lf 27576901) (lf 27576901))) (node (node (lf 13764332424324) (lf 218453) (lf 8317827504185380) (lf 13764332424324)) (node (lf 8245948021818506) (lf 13765120637968) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14595424355460) (lf 17063668121630) (lf 14595424355460) (lf 14595424355460)) (node (lf 14657821229) (lf 7327988395808776) (lf 14657821229) (lf 14657821229))) (node (node (lf 10876099081) (lf 26220194832) (lf 10876099081) (lf 10876099081)) (node (lf 23802500775) (lf 17070110579728) (lf 23802500775) (lf 23802500775)) (node (lf 6020685853485730830) (lf 7471616935095340) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65399525) (lf 8176261622958088) (lf 65399525) (lf 65399525))) (node (node (lf 56963721) (lf 34134096924) (lf 56963721) (lf 56963721)) (node (lf 8470160935) (lf 8739488605966360) (lf 8470160935) (lf 8470160935)) (node (lf 23368217) (lf 8949636793922614) (lf 23368217) (lf 23368217)) (node (lf 199939) (lf 6697281570497548) (lf 199939) (lf 199939)))) (node (node (node (lf 18094597) (lf 214327) (lf 15965777612842) (lf 18094597)) (node (lf 6587436581) (lf 26894702664) (lf 6587436581) (lf 6587436581)) (node (lf 8471211551) (lf 34124371996) (lf 8471211551) (lf 8471211551)) (node (lf 64342693) (lf 21511579148) (lf 64342693) (lf 64342693))) (node (node (lf 53302923) (lf 209251) (lf 8315766725174314) (lf 53302923)) (node (lf 8200149517) (lf 11980286482448) (lf 8200149517) (lf 8200149517)) (node (lf 9816541705) (lf 6133923054114856) (lf 9816541705) (lf 9816541705)) (node (lf 12886153764588590) (lf 7328538151626760) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 76309) (lf 33317488144) (lf 76309) (lf 76309)) (node (lf 32123997839) (lf 6062590089247768) (lf 32123997839) (lf 32123997839)) (node (lf 54894281) (lf 13767000756268) (lf 54894281) (lf 54894281)) (node (lf 66973415) (lf 5991532539160588) (lf 66973415) (lf 66973415))) (node (node (lf 9996488740972556) (lf 14182426123294) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 33201942183) (lf 21223193628) (lf 33201942183) (lf 33201942183)) (node (lf 47643) (lf 8739904949361718) (lf 47643) (lf 47643)) (node (lf 199949) (lf 6624851509913614) (lf 199949) (lf 199949)))) (node (node (node (lf 3936775) (lf 222127) (lf 16791485081650) (lf 3936775)) (node (lf 23800925833) (lf 17482447125582) (lf 23800925833) (lf 23800925833)) (node (lf 34275684015) (lf 7048715393062942) (lf 34275684015) (lf 34275684015)) (node (lf 8671741968485542) (lf 12939147638804) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 37033092) (lf 199029) (lf 7331429738380336) (lf 37033092)) (node (lf 31855040141) (lf 17065815596048) (lf 31855040141) (lf 31855040141)) (node (lf 31329718981) (lf 12804388058152) (lf 31329718981) (lf 31329718981)) (node (lf 62773993) (lf 7329637663262728) (lf 62773993) (lf 62773993))) (node (node (lf 28494080644) (lf 20418691096) (lf 28494080644) (lf 28494080644)) (node (lf 5478632320136138768) (lf 7048714587756568) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 6128982939130169364) (lf 12530315455534) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 130811) (lf 14315162738700) (lf 130811) (lf 130811))) (node (node (lf 25677872783) (lf 23102248995) (lf 25677872783) (lf 25677872783)) (node (lf 8471209515) (lf 11980286482460) (lf 8471209515) (lf 8471209515)) (node (lf 24422941) (lf 17067426224186) (lf 24422941) (lf 24422941)) (node (lf 213273) (lf 11291507836948) (lf 213273) (lf 213273)))) (node (node (node (lf 5507387911) (lf 215373) (lf 8315216164049956) (lf 5507387911)) (node (lf 87595) (lf 23096997904) (lf 87595) (lf 87595)) (node (lf 38467) (lf 12528171117598) (lf 38467) (lf 38467)) (node (lf 29153899) (lf 16246161070122) (lf 29153899) (lf 29153899))) (node (node (lf 23529856651) (lf 221567) (lf 8390123615475772) (lf 23529856651)) (node (lf 8468586027) (lf 17479744648208) (lf 8468586027) (lf 8468586027)) (node (lf 54367883) (lf 8739903070313512) (lf 54367883) (lf 54367883)) (node (lf 124531) (lf 7330462296989704) (lf 124531) (lf 124531))) (node (node (lf 48049799) (lf 26221245468) (lf 48049799) (lf 48049799)) (node (lf 16655125669538) (lf 8738251655375896) (lf 16655125669538) (lf 16655125669538)) (node (lf 111315) (lf 8950597792862254) (lf 111315) (lf 111315)) (node (lf 64084156) (lf 6626363069977612) (lf 64084156) (lf 64084156))) (node (node (lf 11817509) (lf 14591925725230) (lf 11817509) (lf 11817509)) (node (lf 6697975103968410) (lf 14591904996380) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 120549) (lf 34124372032) (lf 120549) (lf 120549)) (node (lf 220447) (lf 6697145205284884) (lf 220447) (lf 220447)))))) (node (node (node (node (node (lf 5637) (lf 208165) (lf 7331288541329428) (lf 5637)) (node (lf 30780246661) (lf 13770115551286) (lf 30780246661) (lf 30780246661)) (node (lf 8809174868251802) (lf 13768341875740) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124647) (lf 17483234322496) (lf 124647) (lf 124647))) (node (node (lf 9804456457) (lf 213327) (lf 8315628480913444) (lf 9804456457)) (node (lf 5372023466279846922) (lf 26862434320) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 11428729413) (lf 12803045880862) (lf 11428729413) (lf 11428729413)) (node (lf 62773995) (lf 16246165788732) (lf 62773995) (lf 62773995))) (node (node (lf 14177456166022) (lf 33337176099) (lf 14177456166022) (lf 14177456166022)) (node (lf 14914708015) (lf 33317486608) (lf 14914708015) (lf 14914708015)) (node (lf 14651005509) (lf 7048854711065644) (lf 14651005509) (lf 14651005509)) (node (lf 64874163) (lf 6909074462504968) (lf 64874163) (lf 64874163))) (node (node (lf 9857674860046344) (lf 42768412) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 30702131) (lf 8738526533284888) (lf 30702131) (lf 30702131)) (node (lf 126675) (lf 8739903875619886) (lf 126675) (lf 126675)) (node (lf 6885977045520137278) (lf 8315212942824460) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 99979) (lf 203057) (lf 12941583743014) (lf 99979)) (node (lf 31050257063) (lf 26894700608) (lf 31050257063) (lf 31050257063)) (node (lf 8740697655) (lf 28476211228) (lf 8740697655) (lf 8740697655)) (node (lf 30722629) (lf 8740320487450702) (lf 30722629) (lf 30722629))) (node (node (lf 11278859) (lf 221527) (lf 6697285060158502) (lf 11278859)) (node (lf 6588487181) (lf 17475986537488) (lf 6588487181) (lf 6588487181)) (node (lf 20746823) (lf 8950595645378590) (lf 20746823) (lf 20746823)) (node (lf 12814616116631596) (lf 6202225919532040) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 4902734445166467080) (lf 17596432) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 23802498703) (lf 11565283686424) (lf 23802498703) (lf 23802498703)) (node (lf 32132404879) (lf 12804928074796) (lf 32132404879) (lf 32132404879)) (node (lf 126583) (lf 8389841758244872) (lf 126583) (lf 126583))) (node (node (lf 7616011) (lf 13423424854046) (lf 7616011) (lf 7616011)) (node (lf 10915272581729302) (lf 7473263518194712) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 56994457) (lf 17479207780406) (lf 56994457) (lf 56994457)) (node (lf 207763) (lf 8316449893414924) (lf 207763) (lf 207763)))) (node (node (node (lf 39129733) (lf 219451) (lf 13080364874800) (lf 39129733)) (node (lf 14103629321) (lf 27700010060) (lf 14103629321) (lf 14103629321)) (node (lf 8470158879) (lf 17483234322460) (lf 8470158879) (lf 8470158879)) (node (lf 29150759) (lf 12938073896972) (lf 29150759) (lf 29150759))) (node (node (lf 3896777221) (lf 199021) (lf 8316453919946794) (lf 3896777221)) (node (lf 14641547789) (lf 23105394704) (lf 14641547789) (lf 14641547789)) (node (lf 14112033289) (lf 11842318522408) (lf 14112033289) (lf 14112033289)) (node (lf 62772911) (lf 11703821554696) (lf 62772911) (lf 62772911))) (node (node (lf 11416121877) (lf 34142485520) (lf 11416121877) (lf 11416121877)) (node (lf 8386960790473870) (lf 7469964983286808) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 58963) (lf 14179318143020) (lf 58963) (lf 58963)) (node (lf 31779433) (lf 6906326220285964) (lf 31779433) (lf 31779433))) (node (node (lf 9998691925764108) (lf 17068644167710) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 65360537) (lf 17063668104220) (lf 65360537) (lf 65360537)) (node (lf 38427) (lf 24984453178) (lf 38427) (lf 38427)) (node (lf 200975) (lf 6625951021549582) (lf 200975) (lf 200975)))) (node (node (node (lf 39654023) (lf 209221) (lf 16380510395452) (lf 39654023)) (node (lf 46486181) (lf 12527360028688) (lf 46486181) (lf 46486181)) (node (lf 17480431529118) (lf 8948671500015646) (lf 17480431529118) (lf 17480431529118)) (node (lf 16267907625) (lf 28366684210) (lf 16267907625) (lf 16267907625))) (node (node (lf 73231) (lf 215971) (lf 8597929972496434) (lf 73231)) (node (lf 25412586125) (lf 24447577104) (lf 25412586125) (lf 25412586125)) (node (lf 31329718921) (lf 14178781265960) (lf 31329718921) (lf 31329718921)) (node (lf 62759601) (lf 6696456399899656) (lf 62759601) (lf 62759601))) (node (node (lf 14430743) (lf 14594741413912) (lf 14430743) (lf 14430743)) (node (lf 46488233) (lf 8948670694709272) (lf 46488233) (lf 46488233)) (node (lf 16796599297172) (lf 12805193364526) (lf 16796599297172) (lf 16796599297172)) (node (lf 66975467) (lf 5992632050796556) (lf 66975467) (lf 66975467))) (node (node (lf 42286745) (lf 23128217644) (lf 42286745) (lf 42286745)) (node (lf 5660817893911712794) (lf 23105394716) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 56992417) (lf 8740317803096122) (lf 56992417) (lf 56992417)) (node (lf 211229) (lf 12940775290900) (lf 211229) (lf 211229))))) (node (node (node (node (lf 4650039322884967428) (lf 207143) (lf 11704364717092) (lf 4650039322884967428)) (node (lf 8033879178167428) (lf 14182432414774) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740173341) (lf 17066889341980) (lf 8740173341) (lf 8740173341)) (node (lf 120483) (lf 17481623705672) (lf 120483) (lf 120483))) (node (node (lf 4758337232222555140) (lf 221519) (lf 7331290688813092) (lf 4758337232222555140)) (node (lf 31587130027) (lf 33317468176) (lf 31587130027) (lf 31587130027)) (node (lf 5840188786643076100) (lf 7471889933956126) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 65920747) (lf 5779876012365832) (lf 65920747) (lf 65920747))) (node (node (lf 2285640201) (lf 51132432) (lf 2285640201) (lf 2285640201)) (node (lf 14910510631) (lf 17069305270288) (lf 14910510631) (lf 14910510631)) (node (lf 5984022775292528652) (lf 8737704583912492) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 30729813) (lf 8386818101245960) (lf 30729813) (lf 30729813))) (node (node (lf 42283671) (lf 28476196380) (lf 42283671) (lf 42283671)) (node (lf 16009749) (lf 14176633782296) (lf 16009749) (lf 16009749)) (node (lf 126615) (lf 8953896327770158) (lf 126615) (lf 126615)) (node (lf 34291178686) (lf 6697144131543052) (lf 34291178686) (lf 34291178686)))) (node (node (node (lf 68101) (lf 211253) (lf 16240118650918) (lf 68101)) (node (lf 31050256007) (lf 27700010048) (lf 31050256007) (lf 31050256007)) (node (lf 8740695599) (lf 14183076237340) (lf 8740695599) (lf 8740695599)) (node (lf 64344805) (lf 9639002118152) (lf 64344805) (lf 64344805))) (node (node (lf 40704651) (lf 218459) (lf 6274935689863210) (lf 40704651)) (node (lf 14641550885) (lf 22565376016) (lf 14641550885) (lf 14641550885)) (node (lf 52792967) (lf 17475986561054) (lf 52792967) (lf 52792967)) (node (lf 62245549) (lf 11015016163336) (lf 62245549) (lf 62245549))) (node (node (lf 6040083) (lf 27700010000) (lf 6040083) (lf 6040083)) (node (lf 25681548967) (lf 20417886232) (lf 25681548967) (lf 25681548967)) (node (lf 16383207115918) (lf 8949635451745324) (lf 16383207115918) (lf 16383207115918)) (node (lf 33353271) (lf 5991120222297100) (lf 33353271) (lf 33353271))) (node (node (lf 41760395) (lf 21918941214) (lf 41760395) (lf 41760395)) (node (lf 50163367) (lf 8951419473799192) (lf 50163367) (lf 50163367)) (node (lf 65385161) (lf 8739492632498230) (lf 65385161) (lf 65385161)) (node (lf 222127) (lf 8386956077071372) (lf 222127) (lf 222127)))) (node (node (node (lf 43326085) (lf 209815) (lf 16791216646192) (lf 43326085)) (node (lf 14105727497) (lf 34124372003) (lf 14105727497) (lf 14105727497)) (node (lf 25684700847) (lf 7470652983365662) (lf 25684700847) (lf 25684700847)) (node (lf 61198023) (lf 14525347691532) (lf 61198023) (lf 61198023))) (node (node (lf 10342373893) (lf 207213) (lf 8316591358901290) (lf 10342373893)) (node (lf 25413638827) (lf 17477865592848) (lf 25413638827) (lf 25413638827)) (node (lf 5912387943877872648) (lf 8948672842192936) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 66969295) (lf 13490527963144) (lf 66969295) (lf 66969295))) (node (node (lf 28628560531) (lf 11841667356696) (lf 28628560531) (lf 28628560531)) (node (lf 8737021481) (lf 7470652178059288) (lf 8737021481) (lf 8737021481)) (node (lf 124627) (lf 7473266202549292) (lf 124627) (lf 124627)) (node (lf 65399513) (lf 11291505739788) (lf 65399513) (lf 65399513))) (node (node (lf 10069198377858062) (lf 13423427475496) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 33333792920) (lf 22565376028) (lf 33333792920) (lf 33333792920)) (node (lf 128723) (lf 17479744651322) (lf 128723) (lf 128723)) (node (lf 213265) (lf 6626775655276558) (lf 213265) (lf 213265)))) (node (node (node (lf 43851399) (lf 213321) (lf 6696460157996068) (lf 43851399)) (node (lf 61166245) (lf 20421029904) (lf 61166245) (lf 61166245)) (node (lf 17071677) (lf 11978415299614) (lf 17071677) (lf 17071677)) (node (lf 61197993) (lf 14522670142502) (lf 61197993) (lf 61197993))) (node (node (lf 10611335695) (lf 199555) (lf 8316593774820412) (lf 10611335695)) (node (lf 8316454742348964) (lf 17479207775248) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 8177644761352328) (lf 13766463885352) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61186737) (lf 6204150064894984) (lf 61186737) (lf 61186737))) (node (node (lf 40185491) (lf 26213891100) (lf 40185491) (lf 40185491)) (node (lf 15492627) (lf 8737701899557912) (lf 15492627) (lf 15492627)) (node (lf 61017) (lf 23373840430) (lf 61017) (lf 61017)) (node (lf 65923821) (lf 7329638200133644) (lf 65923821) (lf 65923821))) (node (node (lf 22051) (lf 17477875334188) (lf 22051) (lf 22051)) (node (lf 25416259227) (lf 17477865592860) (lf 25416259227) (lf 25416259227)) (node (lf 106656) (lf 14183076237376) (lf 106656) (lf 106656)) (node (lf 218397) (lf 16239310198804) (lf 218397) (lf 218397))))) (node (node (node (node (lf 83589) (lf 199979) (lf 13491071125540) (lf 83589)) (node (lf 7394316839) (lf 26221248570) (lf 7394316839) (lf 7394316839)) (node (lf 17070637) (lf 24984450076) (lf 17070637) (lf 17070637)) (node (lf 117349) (lf 8951425916250184) (lf 117349) (lf 117349))) (node (node (lf 27017941639) (lf 212309) (lf 8597928093448228) (lf 27017941639)) (node (lf 6556273527833738) (lf 12528165338128) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 28641168005) (lf 21226356766) (lf 28641168005) (lf 28641168005)) (node (lf 61707947) (lf 6624300948789256) (lf 61707947) (lf 61707947))) (node (node (lf 10876100105) (lf 26217568272) (lf 10876100105) (lf 10876100105)) (node (lf 14914706983) (lf 33317492752) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853485732934) (lf 7049404466883628) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 65399539) (lf 8316586795498504) (lf 65399539) (lf 65399539))) (node (node (lf 40184457) (lf 33328787484) (lf 40184457) (lf 40184457)) (node (lf 21181183845396) (lf 13764316401688) (lf 21181183845396) (lf 21181183845396)) (node (lf 31765077) (lf 7260786921075766) (lf 31765077) (lf 31765077)) (node (lf 100724800) (lf 8315625259687948) (lf 100724800) (lf 100724800)))) (node (node (node (lf 18092549) (lf 220469) (lf 12254925841450) (lf 18092549)) (node (lf 8104935117636742) (lf 33337176128) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062723119) (lf 27669338140) (lf 17062723119) (lf 17062723119)) (node (lf 62245573) (lf 14525346642952) (lf 62245573) (lf 62245573))) (node (node (lf 44899979) (lf 197987) (lf 7330466860392490) (lf 44899979)) (node (lf 8200149541) (lf 14591099686928) (lf 8200149541) (lf 8200149541)) (node (lf 8106588688450694) (lf 8740314044999710) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 17074804303) (lf 6624850704607240) (lf 17074804303) (lf 17074804303))) (node (node (lf 47000211) (lf 28505319440) (lf 47000211) (lf 47000211)) (node (lf 32128196267) (lf 14588952197144) (lf 32128196267) (lf 32128196267)) (node (lf 10892382737) (lf 14591636570156) (lf 10892382737) (lf 10892382737)) (node (lf 65400503) (lf 8313288797461516) (lf 65400503) (lf 65400503))) (node (node (lf 12803069781130) (lf 21918947358) (lf 12803069781130) (lf 12803069781130)) (node (lf 64843431) (lf 11978407427100) (lf 64843431) (lf 64843431)) (node (lf 47699) (lf 17066889353270) (lf 47699) (lf 47699)) (node (lf 206089) (lf 8319473550413836) (lf 206089) (lf 206089)))) (node (node (node (lf 51726981) (lf 217409) (lf 14317583900722) (lf 51726981)) (node (lf 22726658697) (lf 14596229081166) (lf 22726658697) (lf 22726658697)) (node (lf 34275686063) (lf 6415396690745374) (lf 34275686063) (lf 34275686063)) (node (lf 62770855) (lf 12113708605454) (lf 62770855) (lf 62770855))) (node (node (lf 4830535840238408708) (lf 205711) (lf 8175717235849264) (lf 4830535840238408708)) (node (lf 23264578189) (lf 23373831184) (lf 23264578189) (lf 23264578189)) (node (lf 31325523593) (lf 8737704047041576) (lf 31325523593) (lf 31325523593)) (node (lf 34288291503) (lf 6203737748031496) (lf 34288291503) (lf 34288291503))) (node (node (lf 28494080658) (lf 13425302336536) (lf 28494080658) (lf 28494080658)) (node (lf 6588486161) (lf 6415395885439000) (lf 6588486161) (lf 6588486161)) (node (lf 6128983214411523140) (lf 8951422158153772) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33355323) (lf 12940773193740) (lf 33355323) (lf 33355323))) (node (node (lf 25677872795) (lf 13424770706476) (lf 25677872795) (lf 25677872795)) (node (lf 8471737907) (lf 14591099686940) (lf 8471737907) (lf 8471737907)) (node (lf 128667) (lf 8950599403475002) (lf 128667) (lf 128667)) (node (lf 220433) (lf 6909212706765838) (lf 220433) (lf 220433)))) (node (node (node (lf 6977933276680327) (lf 209227) (lf 6696735035905060) (lf 6977933276680327)) (node (lf 31319216777) (lf 17475181228048) (lf 31319216777) (lf 31319216777)) (node (lf 99907) (lf 6556821374921758) (lf 99907) (lf 99907)) (node (lf 33481396905) (lf 14525355555882) (lf 33481396905) (lf 33481396905))) (node (node (lf 10615537167) (lf 211867) (lf 8177093236006972) (lf 10615537167)) (node (lf 8316454742345868) (lf 14181197181968) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 20748875) (lf 14591099705384) (lf 20748875) (lf 20748875)) (node (lf 32005791920) (lf 6626774849970184) (lf 32005791920) (lf 32005791920))) (node (node (lf 41758355) (lf 24470383644) (lf 41758355) (lf 41758355)) (node (lf 25146779283) (lf 7049401782529048) (lf 25146779283) (lf 25146779283)) (node (lf 36375) (lf 17478134038574) (lf 36375) (lf 36375)) (node (lf 65661116) (lf 6626088192068620) (lf 65661116) (lf 65661116))) (node (node (lf 87715) (lf 13425308103726) (lf 87715) (lf 87715)) (node (lf 33738815147) (lf 13767268129820) (lf 33738815147) (lf 33738815147)) (node (lf 54887) (lf 27669338176) (lf 54887) (lf 54887)) (node (lf 215327) (lf 6625951826855956) (lf 215327) (lf 215327))))) (node (node (node (node (lf 83591) (lf 216365) (lf 16789606033444) (lf 83591)) (node (lf 5299825683971458054) (lf 14594750326842) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 11122667829090332) (lf 17479744648220) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 27576869) (lf 17482429013068) (lf 27576869) (lf 27576869))) (node (node (lf 13766479907972) (lf 221525) (lf 8319476771639332) (lf 13766479907972)) (node (lf 8245948290253962) (lf 21226339344) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 15694935983236) (lf 17475986554910) (lf 15694935983236) (lf 15694935983236)) (node (lf 14656248365) (lf 8172413332232200) (lf 14656248365) (lf 14656248365))) (node (node (lf 10884489741) (lf 25007256592) (lf 10884489741) (lf 10884489741)) (node (lf 25682075307) (lf 17482429013008) (lf 25682075307) (lf 25682075307)) (node (lf 6020685853350202382) (lf 8738254339730476) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 65399509) (lf 8177086256685064) (lf 65399509) (lf 65399509))) (node (node (lf 7610840062175368) (lf 34124367388) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 10911423350197270) (lf 8950594840072216) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 31765017) (lf 13768341880886) (lf 31765017) (lf 31765017)) (node (lf 201607) (lf 6697968765270028) (lf 201607) (lf 201607)))) (node (node (node (lf 9710085) (lf 219447) (lf 16240655521834) (lf 9710085)) (node (lf 5513169417) (lf 14183106911304) (lf 5513169417) (lf 5513169417)) (node (lf 17062196791) (lf 14596199980060) (lf 17062196791) (lf 17062196791)) (node (lf 60132005) (lf 11288806443020) (lf 60132005) (lf 60132005))) (node (node (lf 7118946179815563) (lf 199017) (lf 6697972791801898) (lf 7118946179815563)) (node (lf 14645748269) (lf 12530044393488) (lf 14645748269) (lf 14645748269)) (node (lf 14112034313) (lf 6415398032922664) (lf 14112034313) (lf 14112034313)) (node (lf 12885122300288046) (lf 8172963088050184) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 6564371) (lf 33337176080) (lf 6564371) (lf 6564371)) (node (lf 8386960926004390) (lf 10878095211544) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 54894281) (lf 7261747651579948) (lf 54894281) (lf 54894281)) (node (lf 66973367) (lf 6202638773266444) (lf 66973367) (lf 66973367))) (node (node (lf 9998687764228108) (lf 14594742986782) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8668436843023510) (lf 13765120637980) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 48667) (lf 8951011183467574) (lf 48667) (lf 48667)) (node (lf 203021) (lf 11291506264078) (lf 203021) (lf 203021)))) (node (node (node (lf 10228231) (lf 198981) (lf 13081975487548) (lf 10228231)) (node (lf 31319216807) (lf 17483252431956) (lf 31319216807) (lf 31319216807)) (node (lf 34275683999) (lf 11840976345118) (lf 34275683999) (lf 34275683999)) (node (lf 119401) (lf 14525081352212) (lf 119401) (lf 119401))) (node (node (lf 23122482308) (lf 203659) (lf 8175854674803760) (lf 23122482308)) (node (lf 25413638821) (lf 17478134029328) (lf 25413638821) (lf 25413638821)) (node (lf 29178038921) (lf 12804391203880) (lf 29178038921) (lf 29178038921)) (node (lf 62773969) (lf 8174062599686152) (lf 62773969) (lf 62773969))) (node (node (lf 77335) (lf 26212335640) (lf 77335) (lf 77335)) (node (lf 10700453750265896) (lf 11840171038744) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 32940337861) (lf 7260510969424942) (lf 32940337861) (lf 32940337861)) (node (lf 128755) (lf 15964430192652) (lf 128755) (lf 128755))) (node (node (lf 11016497343630) (lf 23128211500) (lf 11016497343630) (lf 11016497343630)) (node (lf 5658706694147429402) (lf 12530044393500) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 24418845) (lf 17479744657466) (lf 24418845) (lf 24418845)) (node (lf 214297) (lf 11428946791444) (lf 214297) (lf 214297)))) (node (node (node (lf 9804452359) (lf 216397) (lf 8385584908751908) (lf 9804452359)) (node (lf 7931189803) (lf 23365957648) (lf 7931189803) (lf 7931189803)) (node (lf 101059) (lf 7260508821941278) (lf 101059) (lf 101059)) (node (lf 28628523) (lf 16383600024618) (lf 28628523) (lf 28628523))) (node (node (lf 27824823947) (lf 199041) (lf 8601229849581628) (lf 27824823947)) (node (lf 14911036971) (lf 26862452752) (lf 14911036971) (lf 14911036971)) (node (lf 61707915) (lf 8951009304419368) (lf 61707915) (lf 61707915)) (node (lf 30729779) (lf 8174887233413128) (lf 30729779) (lf 30729779))) (node (node (lf 78361) (lf 42762268) (lf 78361) (lf 78361)) (node (lf 16654588003474) (lf 12802240574488) (lf 16654588003474) (lf 16654588003474)) (node (lf 111303) (lf 14591905011758) (lf 111303) (lf 111303)) (node (lf 130687) (lf 6696731814679564) (lf 130687) (lf 130687))) (node (node (lf 11815429) (lf 13425310200886) (lf 11815429) (lf 11815429)) (node (lf 8809175004832938) (lf 17065815596060) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 124645) (lf 14596199980096) (lf 124645) (lf 124645)) (node (lf 198949) (lf 6626913899537428) (lf 198949) (lf 198949)))))) (node (node (node (node (node (lf 9733) (lf 197927) (lf 8316450967156756) (lf 9733)) (node (lf 30781295237) (lf 24470394934) (lf 30781295237) (lf 30781295237)) (node (lf 96829) (lf 24447577116) (lf 96829) (lf 96829)) (node (lf 118467) (lf 17488066179136) (lf 118467) (lf 118467))) (node (node (lf 9808650761) (lf 215375) (lf 6626916047021092) (lf 9808650761)) (node (lf 5372024290913567754) (lf 19937296) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 13576213061) (lf 7049677465744414) (lf 13576213061) (lf 13576213061)) (node (lf 65919723) (lf 5005819820644360) (lf 65919723) (lf 65919723))) (node (node (lf 14179603649670) (lf 26212315152) (lf 14179603649670) (lf 14179603649670)) (node (lf 14911036943) (lf 34124365840) (lf 14911036943) (lf 14911036943)) (node (lf 10891856397) (lf 11980294347820) (lf 10891856397) (lf 10891856397)) (node (lf 65922739) (lf 7331286930716680) (lf 65922739) (lf 65922739))) (node (node (lf 19253271211016) (lf 51157020) (lf 19253271211016) (lf 19253271211016)) (node (lf 13388309) (lf 8949632767390744) (lf 13388309) (lf 13388309)) (node (lf 108183) (lf 8951010109725742) (lf 108183) (lf 108183)) (node (lf 34290392767) (lf 8385581687526412) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 83603) (lf 207153) (lf 13079022697510) (lf 83603)) (node (lf 24606232199) (lf 42768448) (lf 24606232199) (lf 24606232199)) (node (lf 8740697647) (lf 33317486620) (lf 8740697647) (lf 8740697647)) (node (lf 30722597) (lf 8951426721556558) (lf 30722597) (lf 30722597))) (node (node (lf 11279883) (lf 210267) (lf 8175715893671974) (lf 11279883)) (node (lf 14642600491) (lf 11842310131728) (lf 14642600491) (lf 14642600491)) (node (lf 5876288089845695494) (lf 14177439094814) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 121579) (lf 6624438387743752) (lf 121579) (lf 121579))) (node (node (lf 9575653213215756) (lf 51150864) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32124526247) (lf 11840162641944) (lf 32124526247) (lf 32124526247)) (node (lf 16383207118022) (lf 7260785578898476) (lf 16383207118022) (lf 16383207118022)) (node (lf 33354359) (lf 5217064030575628) (lf 33354359) (lf 33354359))) (node (node (lf 15481371) (lf 11979107884062) (lf 15481371) (lf 15481371)) (node (lf 50163379) (lf 8739900922829848) (lf 50163379) (lf 50163379)) (node (lf 111305) (lf 13768342933558) (lf 111305) (lf 111305)) (node (lf 208131) (lf 8386818638116876) (lf 208131) (lf 208131)))) (node (node (node (lf 43324037) (lf 220475) (lf 13492681738288) (lf 43324037)) (node (lf 6587435529) (lf 28496930892) (lf 6587435529) (lf 6587435529)) (node (lf 17062194735) (lf 17488066179100) (lf 17062194735) (lf 17062194735)) (node (lf 27037223) (lf 14525079255052) (lf 27037223) (lf 27037223))) (node (node (lf 6047408653) (lf 200045) (lf 8386822664648746) (lf 6047408653)) (node (lf 14645746189) (lf 14179318126608) (lf 14645746189) (lf 14645746189)) (node (lf 14114132489) (lf 7259822969346088) (lf 14114132489) (lf 14114132489)) (node (lf 66969319) (lf 12116138418184) (lf 66969319) (lf 66969319))) (node (node (lf 6564357) (lf 21917349912) (lf 6564357) (lf 6564357)) (node (lf 90673) (lf 6063277284020248) (lf 90673) (lf 90673)) (node (lf 42515) (lf 14591636576300) (lf 42515) (lf 42515)) (node (lf 13237654830239832) (lf 7328538688497676) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 81439) (lf 17476666063902) (lf 81439) (lf 81439)) (node (lf 47796376) (lf 17475986537500) (lf 47796376) (lf 47796376)) (node (lf 63003) (lf 14181197185082) (lf 63003) (lf 63003)) (node (lf 203023) (lf 8314800894396430) (lf 203023) (lf 203023)))) (node (node (node (lf 43848327) (lf 206151) (lf 14319999819844) (lf 43848327)) (node (lf 23800924809) (lf 12802238984208) (lf 23800924809) (lf 23800924809)) (node (lf 17480431525022) (lf 6415534129699870) (lf 17480431525022) (lf 17480431525022)) (node (lf 12674634408839208) (lf 14522669618212) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10607664651) (lf 217465) (lf 6909217538604082) (lf 10607664651)) (node (lf 31859235493) (lf 14180660309008) (lf 31859235493) (lf 31859235493)) (node (lf 8177645701663940) (lf 14591099699240) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62247633) (lf 7329775102217224) (lf 62247633) (lf 62247633))) (node (node (lf 8138259) (lf 17068642594840) (lf 8138259) (lf 8138259)) (node (lf 23802239144) (lf 6415533324393496) (lf 23802239144) (lf 23802239144)) (node (lf 16796195850388) (lf 8738529486074926) (lf 16796195850388) (lf 16796195850388)) (node (lf 66975419) (lf 6203738284902412) (lf 66975419) (lf 66975419))) (node (node (lf 42286232) (lf 23105406508) (lf 42286232) (lf 42286232)) (node (lf 25685227187) (lf 14179318126620) (lf 25685227187) (lf 25685227187)) (node (lf 110800) (lf 8951424037201978) (lf 110800) (lf 110800)) (node (lf 212253) (lf 13078214245396) (lf 212253) (lf 212253))))) (node (node (node (node (lf 69253) (lf 208167) (lf 12116681580580) (lf 69253)) (node (lf 15690632610948) (lf 14594749278262) (lf 15690632610948) (lf 15690632610948)) (node (lf 16021037) (lf 17479207775260) (lf 16021037) (lf 16021037)) (node (lf 124611) (lf 8739907365280840) (lf 124611) (lf 124611))) (node (node (lf 4758337233296296964) (lf 201041) (lf 8175715625236516) (lf 4758337233296296964)) (node (lf 25144153739) (lf 34124347408) (lf 25144153739) (lf 25144153739)) (node (lf 5840189336398889988) (lf 8738527338591262) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62772939) (lf 5990982246471688) (lf 62772939) (lf 62772939))) (node (node (lf 6581132813) (lf 21918923792) (lf 6581132813) (lf 6581132813)) (node (lf 8468059663) (lf 17481623703568) (lf 8468059663) (lf 8468059663)) (node (lf 5984586550283113484) (lf 8948810818018348) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 31779413) (lf 6909211901459464) (lf 31779413) (lf 31779413))) (node (node (lf 40185481) (lf 28496930844) (lf 40185481) (lf 40185481)) (node (lf 30702117) (lf 14588952215576) (lf 30702117) (lf 30702117)) (node (lf 16934037458070) (lf 12806267106358) (lf 16934037458070) (lf 16934037458070)) (node (lf 34290130110) (lf 6908250365648908) (lf 34290130110) (lf 34290130110)))) (node (node (node (lf 3412485) (lf 212277) (lf 16377557605414) (lf 3412485)) (node (lf 6415535501558918) (lf 28496930880) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740695583) (lf 14595394670620) (lf 8740695583) (lf 8740695583)) (node (lf 61196997) (lf 14522662278152) (lf 61196997) (lf 61196997))) (node (node (lf 44898955) (lf 221531) (lf 6626779413372970) (lf 44898955)) (node (lf 8199099917) (lf 13766462820368) (lf 8199099917) (lf 8199099917)) (node (lf 60661447) (lf 7473264323501086) (lf 60661447) (lf 60661447)) (node (lf 121517) (lf 5780425768183816) (lf 121517) (lf 121517))) (node (node (lf 13380115) (lf 28476196368) (lf 13380115) (lf 13380115)) (node (lf 23533014671) (lf 13764315330584) (lf 23533014671) (lf 23533014671)) (node (lf 107089) (lf 13766999703596) (lf 107089) (lf 107089)) (node (lf 65400563) (lf 6202226456402956) (lf 65400563) (lf 65400563))) (node (node (lf 49102491) (lf 21223997470) (lf 49102491) (lf 49102491)) (node (lf 50163351) (lf 8953893374980120) (lf 50163351) (lf 50163351)) (node (lf 56988313) (lf 8950598866604086) (lf 56988313) (lf 56988313)) (node (lf 198921) (lf 7331837223405580) (lf 198921) (lf 198921)))) (node (node (node (lf 51714693) (lf 211265) (lf 12943194355762) (lf 51714693)) (node (lf 10421727417093128) (lf 34124372035) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 25684700831) (lf 8737290388000798) (lf 25684700831) (lf 25684700831)) (node (lf 61197991) (lf 13487829714956) (lf 61197991) (lf 61197991))) (node (node (lf 10346576397) (lf 209261) (lf 6697973597108272) (lf 10346576397)) (node (lf 23801976461) (lf 12530312829968) (lf 23801976461) (lf 23801976461)) (node (lf 28104298181) (lf 11979754331176) (lf 28104298181) (lf 28104298181)) (node (lf 66969263) (lf 14315161690120) (lf 66969263) (lf 66969263))) (node (node (lf 28628560517) (lf 13423423281176) (lf 28628560517) (lf 28628560517)) (node (lf 6589010449) (lf 8737289582694424) (lf 6589010449) (lf 6589010449)) (node (lf 108179) (lf 8739903607184428) (lf 108179) (lf 108179)) (node (lf 65393369) (lf 11428944694284) (lf 65393369) (lf 65393369))) (node (node (lf 10069198377856014) (lf 22591340584) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 33333792920) (lf 13766462820380) (lf 33333792920) (lf 33333792920)) (node (lf 108187) (lf 13768879804474) (lf 108187) (lf 108187)) (node (lf 215313) (lf 6697144399978510) (lf 215313) (lf 215313)))) (node (node (node (lf 52240007) (lf 214345) (lf 8174203796737060) (lf 52240007)) (node (lf 31317117577) (lf 14176633761808) (lf 31317117577) (lf 31317117577)) (node (lf 17071665) (lf 7471065300229150) (lf 17071665) (lf 17071665)) (node (lf 65393381) (lf 14523476500522) (lf 65393381) (lf 65393381))) (node (node (lf 10615529999) (lf 201607) (lf 7331843665856572) (lf 10615529999)) (node (lf 8315629705185420) (lf 24981304336) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 8177645701663880) (lf 7472853348814888) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32005804240) (lf 6626362533106696) (lf 32005804240) (lf 32005804240))) (node (node (lf 41759383) (lf 22591328284) (lf 41759383) (lf 41759383)) (node (lf 30176819) (lf 8948808133663768) (lf 30176819) (lf 30176819)) (node (lf 45591) (lf 14179586572334) (lf 45591) (lf 45591)) (node (lf 65923773) (lf 8174063136557068) (lf 65923773) (lf 65923773))) (node (node (lf 26147) (lf 17480964701228) (lf 26147) (lf 26147)) (node (lf 33738290859) (lf 12530312829980) (lf 33738290859) (lf 33738290859)) (node (lf 56729760) (lf 14595394670656) (lf 56729760) (lf 56729760)) (node (lf 220445) (lf 16376749153300) (lf 220445) (lf 220445))))) (node (node (node (node (lf 99973) (lf 203051) (lf 14315704852516) (lf 99973)) (node (lf 5298136284355380230) (lf 13770116599866) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17070621) (lf 14181197181980) (lf 17070621) (lf 17070621)) (node (lf 28627557) (lf 8953899817431112) (lf 28627557) (lf 28627557))) (node (node (lf 27022135943) (lf 214357) (lf 8175853064191012) (lf 27022135943)) (node (lf 8245948290520738) (lf 12803044293648) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 30791797381) (lf 14177439088670) (lf 30791797381) (lf 30791797381)) (node (lf 8812479994762410) (lf 6694669693491208) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10884489743) (lf 26218093584) (lf 10884489743) (lf 10884489743)) (node (lf 14910508559) (lf 34124371984) (lf 14910508559) (lf 14910508559)) (node (lf 6020121941324106766) (lf 12530050165804) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33484564181) (lf 8386955540200456) (lf 33484564181) (lf 33484564181))) (node (node (lf 42283657) (lf 33337176092) (lf 42283657) (lf 42283657)) (node (lf 21181183838228) (lf 7261744967225368) (lf 21181183838228) (lf 21181183838228)) (node (lf 23374361) (lf 7471893155181622) (lf 23374361) (lf 23374361)) (node (lf 197891) (lf 8385994004389900) (lf 197891) (lf 197891)))) (node (node (node (lf 5511685) (lf 210231) (lf 12942120613930) (lf 5511685)) (node (lf 8104935922943110) (lf 34134096960) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062723103) (lf 28476217372) (lf 17062723103) (lf 17062723103)) (node (lf 62245541) (lf 14526151952392) (lf 62245541) (lf 62245541))) (node (node (lf 53288587) (lf 200035) (lf 8174891796815914) (lf 53288587)) (node (lf 6588484109) (lf 17065010286608) (lf 6588484109) (lf 6588484109)) (node (lf 102985) (lf 8951420279105566) (lf 102985) (lf 102985)) (node (lf 17074802255) (lf 6695219449309192) (lf 17074802255) (lf 17074802255))) (node (node (lf 47001235) (lf 33317471760) (lf 47001235) (lf 47001235)) (node (lf 32123999887) (lf 17062862796824) (lf 32123999887) (lf 32123999887)) (node (lf 10891858449) (lf 17065547169836) (lf 10891858449) (lf 10891858449)) (node (lf 66973427) (lf 11015017211916) (lf 66973427) (lf 66973427))) (node (node (lf 8194897429) (lf 26213914654) (lf 8194897429) (lf 8194897429)) (node (lf 25683650215) (lf 12528165338140) (lf 25683650215) (lf 25683650215)) (node (lf 47691) (lf 17479207786550) (lf 47691) (lf 47691)) (node (lf 208137) (lf 8390117173024780) (lf 208137) (lf 208137)))) (node (node (node (lf 6907426824589445) (lf 219457) (lf 16241729263666) (lf 6907426824589445)) (node (lf 31317118629) (lf 17070130262094) (lf 31317118629) (lf 31317118629)) (node (lf 34275686047) (lf 6556134180149278) (lf 34275686047) (lf 34275686047)) (node (lf 64868007) (lf 28361959444) (lf 64868007) (lf 64868007))) (node (node (lf 4830535840239196676) (lf 209263) (lf 8316454725253168) (lf 4830535840239196676)) (node (lf 31855040165) (lf 14179586563088) (lf 31855040165) (lf 31855040165)) (node (lf 31327621829) (lf 12529510149160) (lf 31327621829) (lf 31327621829)) (node (lf 34288279215) (lf 6625950216243208) (lf 34288279215) (lf 34288279215))) (node (node (lf 14588969297028) (lf 20417889816) (lf 14588969297028) (lf 14588969297028)) (node (lf 8737020433) (lf 6556133374842904) (lf 8737020433) (lf 8737020433)) (node (lf 6128138514200037396) (lf 8953896059334700) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32302651) (lf 13078212148236) (lf 32302651) (lf 32302651))) (node (node (lf 21650812559) (lf 12804950881324) (lf 21650812559) (lf 21650812559)) (node (lf 8471737899) (lf 17065010286620) (lf 8471737899) (lf 8471737899)) (node (lf 33609585818) (lf 14181197191226) (lf 33609585818) (lf 33609585818)) (node (lf 210195) (lf 7331425174977550) (lf 210195) (lf 210195)))) (node (node (node (lf 70153) (lf 211277) (lf 7330053738222628) (lf 70153)) (node (lf 61166217) (lf 21214279696) (lf 61166217) (lf 61166217)) (node (lf 35395) (lf 12528167971870) (lf 35395) (lf 35395)) (node (lf 8741766846058664) (lf 14526160865322) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 4865508142411944966) (lf 217471) (lf 8317830725410876) (lf 4865508142411944966)) (node (lf 89647) (lf 14593515615248) (lf 89647) (lf 89647)) (node (lf 5948486421909898250) (lf 17065010305064) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 32004743344) (lf 6697143594672136) (lf 32004743344) (lf 32004743344))) (node (node (lf 41758343) (lf 26220194844) (lf 41758343) (lf 41758343)) (node (lf 32664022707) (lf 12527365811224) (lf 32664022707) (lf 32664022707)) (node (lf 60951) (lf 13767269191726) (lf 60951) (lf 60951)) (node (lf 65657020) (lf 6204150601765900) (lf 65657020) (lf 65657020))) (node (node (lf 91811) (lf 23396646958) (lf 91811) (lf 91811)) (node (lf 25145726619) (lf 23373831196) (lf 25145726619) (lf 25145726619)) (node (lf 6381115388755739682) (lf 28476217408) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 217375) (lf 8596276678510612) (lf 217375) (lf 217375))))) (node (node (node (node (lf 99975) (lf 216367) (lf 11704633152550) (lf 99975)) (node (lf 5299825684776764422) (lf 17068651507770) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 49641133) (lf 26862452764) (lf 49641133) (lf 49641133)) (node (lf 30726757) (lf 17070915889228) (lf 30726757) (lf 30726757))) (node (node (lf 13766483841670) (lf 210263) (lf 8390120394250276) (lf 13766483841670)) (node (lf 88621) (lf 14177439071248) (lf 88621) (lf 88621)) (node (lf 8036632260609156) (lf 7261745772531742) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 25028547102796) (lf 8313150821636104) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 10884489737) (lf 26221245456) (lf 10884489737) (lf 10884489737)) (node (lf 23802500751) (lf 17070915889168) (lf 23802500751) (lf 23802500751)) (node (lf 32132931271) (lf 8949360573836332) (lf 32132931271) (lf 32132931271)) (node (lf 33484557013) (lf 8317823746088968) (lf 33484557013) (lf 33484557013))) (node (node (lf 79387) (lf 34142485532) (lf 79387) (lf 79387)) (node (lf 10915272581735462) (lf 14588952221720) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 111317) (lf 24447582262) (lf 111317) (lf 111317)) (node (lf 201987) (lf 6909074999375884) (lf 201987) (lf 201987)))) (node (node (node (lf 18098693) (lf 220471) (lf 16790411339818) (lf 18098693)) (node (lf 14103629349) (lf 14595423774792) (lf 14103629349) (lf 14103629349)) (node (lf 8471207455) (lf 17070110579740) (lf 8471207455) (lf 8471207455)) (node (lf 118375) (lf 14521858017292) (lf 118375) (lf 118375))) (node (node (lf 72205) (lf 201065) (lf 6909079025907754) (lf 72205)) (node (lf 14642600461) (lf 12804923349008) (lf 14642600461) (lf 14642600461)) (node (lf 11966648901) (lf 6556135522326568) (lf 11966648901) (lf 11966648901)) (node (lf 12886153764576302) (lf 8313700577454088) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 11415071251) (lf 34124350992) (lf 11415071251) (lf 11415071251)) (node (lf 8385998717799566) (lf 7047752515075096) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 107215) (lf 7472853885685804) (lf 107215) (lf 107215)) (node (lf 64868023) (lf 6273007517968396) (lf 64868023) (lf 64868023))) (node (node (lf 9998691925767188) (lf 17063668106782) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 48059033) (lf 21226339356) (lf 48059033) (lf 48059033)) (node (lf 42571) (lf 8740317266225206) (lf 42571) (lf 42571)) (node (lf 206093) (lf 12116139991054) (lf 206093) (lf 206093)))) (node (node (node (lf 10231303) (lf 200005) (lf 13494292351036) (lf 10231303)) (node (lf 44387977) (lf 17488084270200) (lf 44387977) (lf 44387977)) (node (lf 34275679903) (lf 7259821627168798) (lf 34275679903) (lf 34275679903)) (node (lf 16267923017) (lf 28363014180) (lf 16267923017) (lf 16267923017))) (node (node (lf 45161098) (lf 211321) (lf 8388197859500080) (lf 45161098)) (node (lf 23801973389) (lf 12806265531408) (lf 23801973389) (lf 23801973389)) (node (lf 31325522569) (lf 7471891276133416) (lf 31325522569) (lf 31325522569)) (node (lf 62773937) (lf 8385168833792008) (lf 62773937) (lf 62773937))) (node (node (lf 6565395) (lf 13770107686936) (lf 6565395) (lf 6565395)) (node (lf 10699422554935312) (lf 7259820821862424) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 32939281045) (lf 7471617203530798) (lf 32939281045) (lf 32939281045)) (node (lf 128747) (lf 16239308101644) (lf 128747) (lf 128747))) (node (node (lf 13078217176214) (lf 23103045676) (lf 13078217176214) (lf 13078217176214)) (node (lf 5660817894048293930) (lf 12804923349020) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 48719) (lf 7473268081597498) (lf 48719) (lf 48719)) (node (lf 217369) (lf 11703824700436) (lf 217369) (lf 217369)))) (node (node (node (lf 3359904261) (lf 218445) (lf 6626778608066596) (lf 3359904261)) (node (lf 6320051723) (lf 24441796624) (lf 6320051723) (lf 6320051723)) (node (lf 102083) (lf 7471615056047134) (lf 102083) (lf 102083)) (node (lf 32300651) (lf 16795916888106) (lf 32300651) (lf 32300651))) (node (node (lf 23529856647) (lf 201089) (lf 7331843934292030) (lf 23529856647)) (node (lf 8468586023) (lf 19955728) (lf 8468586023) (lf 8468586023)) (node (lf 16108059722890) (lf 8951421621282856) (lf 16108059722890) (lf 16108059722890)) (node (lf 64875251) (lf 6697281033626632) (lf 64875251) (lf 64875251))) (node (node (lf 19244814706696) (lf 51150876) (lf 19244814706696) (lf 19244814706696)) (node (lf 16655124874386) (lf 7049676660438040) (lf 16655124874386) (lf 16655124874386)) (node (lf 126681) (lf 17065815611438) (lf 126681) (lf 126681)) (node (lf 33355375) (lf 6907838048785420) (lf 33355375) (lf 33355375))) (node (node (lf 5263725831013024772) (lf 24470388790) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8809175004832922) (lf 17478134029340) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 117443) (lf 17070110579776) (lf 117443) (lf 117443)) (node (lf 199973) (lf 8597238751192084) (lf 199973) (lf 199973)))))) (node (node (node (node (node (lf 5639) (lf 200999) (lf 8597925945964564) (lf 5639)) (node (lf 11842341913732) (lf 26220206134) (lf 11842341913732) (lf 11842341913732)) (node (lf 17070651) (lf 14180660309020) (lf 17070651) (lf 17070651)) (node (lf 118435) (lf 14595394672712) (lf 118435) (lf 118435))) (node (node (lf 9808654857) (lf 216399) (lf 8597240898675748) (lf 9808654857)) (node (lf 5372024291182003210) (lf 27669313552) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 10353936901) (lf 12803049026590) (lf 10353936901) (lf 10353936901)) (node (lf 62248651) (lf 5216926054750216) (lf 62248651) (lf 62248651))) (node (node (lf 14179607584394) (lf 42743824) (lf 14179607584394) (lf 14179607584394)) (node (lf 8468059687) (lf 26863505424) (lf 8468059687) (lf 8468059687)) (node (lf 14649952781) (lf 7259960945171500) (lf 14649952781) (lf 14649952781)) (node (lf 8813030826419378) (lf 8175711867140104) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 19253271209992) (lf 27691621404) (lf 19253271209992) (lf 19253271209992)) (node (lf 30696997) (lf 13764315349016) (lf 30696997) (lf 30696997)) (node (lf 126663) (lf 8740316192483374) (lf 126663) (lf 126663)) (node (lf 34291182830) (lf 6274931663331340) (lf 34291182830) (lf 34291182830)))) (node (node (node (lf 99987) (lf 208177) (lf 13491339560998) (lf 99987)) (node (lf 31052354215) (lf 51157056) (lf 31052354215) (lf 31052354215)) (node (lf 8740697631) (lf 34124365852) (lf 8740697631) (lf 8740697631)) (node (lf 26511909) (lf 8953900622737486) (lf 26511909) (lf 26511909))) (node (node (lf 19682827) (lf 212315) (lf 8316453383075878) (lf 19682827)) (node (lf 8199099941) (lf 11979749609488) (lf 8199099941) (lf 8199099941)) (node (lf 54366919) (lf 14589757528094) (lf 54366919) (lf 54366919)) (node (lf 62248621) (lf 6694807132445704) (lf 62248621) (lf 62248621))) (node (node (lf 9575653213215752) (lf 26894700560) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 25682075279) (lf 12527360030744) (lf 25682075279) (lf 25682075279)) (node (lf 14321487285390) (lf 7471891813004332) (lf 14321487285390) (lf 14321487285390)) (node (lf 31780407) (lf 11014211902476) (lf 31780407) (lf 31780407))) (node (node (lf 15482395) (lf 13425303909406) (lf 15482395) (lf 15482395)) (node (lf 48064167) (lf 8951007156935704) (lf 48064167) (lf 48064167)) (node (lf 127705) (lf 7261748993757238) (lf 127705) (lf 127705)) (node (lf 209815) (lf 7331424906542092) (lf 209815) (lf 209815)))) (node (node (node (lf 51712645) (lf 198973) (lf 15966582919216) (lf 51712645)) (node (lf 14105727525) (lf 28505319500) (lf 14105727525) (lf 14105727525)) (node (lf 17062194719) (lf 6063278089326622) (lf 17062194719) (lf 17062194719)) (node (lf 62771943) (lf 12938077042700) (lf 62771943) (lf 62771943))) (node (node (lf 10342375949) (lf 203117) (lf 6909216464862250) (lf 10342375949)) (node (lf 5408123594653059084) (lf 14591636559888) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 5912387943877872708) (lf 7470929203451944) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62770895) (lf 12940772145160) (lf 62770895) (lf 62770895))) (node (node (lf 22295061) (lf 26212317208) (lf 22295061) (lf 22295061)) (node (lf 8737021485) (lf 11565289984024) (lf 8737021485) (lf 8737021485)) (node (lf 109267) (lf 17065547175980) (lf 109267) (lf 109267)) (node (lf 65400553) (lf 8313701114325004) (lf 65400553) (lf 65400553))) (node (node (lf 10069194215795726) (lf 17480961031198) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 65105064) (lf 11842310131740) (lf 65105064) (lf 65105064)) (node (lf 6237280849675981850) (lf 14593515618362) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 206095) (lf 6626363338413070) (lf 206095) (lf 206095)))) (node (node (node (lf 52236935) (lf 209223) (lf 6203878945082404) (lf 52236935)) (node (lf 31319216805) (lf 20417884176) (lf 31319216805) (lf 31319216805)) (node (lf 17480430476446) (lf 6556271619103774) (lf 17480430476446) (lf 17480430476446)) (node (lf 12673603213496360) (lf 14523474927652) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10607664647) (lf 219513) (lf 8175854943239218) (lf 10607664647)) (node (lf 31855037069) (lf 14592978742288) (lf 31855037069) (lf 31855037069)) (node (lf 7614145052117128) (lf 17065010298920) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62247601) (lf 8174200038640648) (lf 62247601) (lf 62247601))) (node (node (lf 8138247) (lf 17480959458328) (lf 8138247) (lf 8138247)) (node (lf 15494707) (lf 11977606847512) (lf 15494707) (lf 15494707)) (node (lf 48729) (lf 8949635720180782) (lf 48729) (lf 48729)) (node (lf 65922747) (lf 6625950753114124) (lf 65922747) (lf 65922747))) (node (node (lf 18979) (lf 17065558470700) (lf 18979) (lf 18979)) (node (lf 25685227179) (lf 14591636559900) (lf 25685227179) (lf 25685227179)) (node (lf 56729760) (lf 8953897938382906) (lf 56729760) (lf 56729760)) (node (lf 215325) (lf 13490531108884) (lf 215325) (lf 215325))))) (node (node (node (node (lf 71301) (lf 216361) (lf 12254120535076) (lf 71301)) (node (lf 15691169481860) (lf 17480967322678) (lf 15691169481860) (lf 15691169481860)) (node (lf 16021021) (lf 24981304348) (lf 16021021) (lf 16021021)) (node (lf 124579) (lf 8951013599386696) (lf 124579) (lf 124579))) (node (node (lf 4758337233298133510) (lf 203089) (lf 8316453114640420) (lf 4758337233298133510)) (node (lf 25144678027) (lf 11840967949328) (lf 25144678027) (lf 25144678027)) (node (lf 5840189336935760900) (lf 8949633572697118) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62772907) (lf 6202088480577544) (lf 62772907) (lf 62772907))) (node (node (lf 10876100109) (lf 26213891088) (lf 10876100109) (lf 10876100109)) (node (lf 14914706987) (lf 27669338128) (lf 14914706987) (lf 14914706987)) (node (lf 106063) (lf 6556823253969964) (lf 106063) (lf 106063)) (node (lf 30722645) (lf 7331424369671176) (lf 30722645) (lf 30722645))) (node (node (lf 21649238665) (lf 28476212764) (lf 21649238665) (lf 21649238665)) (node (lf 30702101) (lf 17062862815256) (lf 30702101) (lf 30702101)) (node (lf 111193) (lf 7049680686969910) (lf 111193) (lf 111193)) (node (lf 17557085609150) (lf 7330462833860620) (lf 17557085609150) (lf 17557085609150)))) (node (node (node (lf 5509637) (lf 214325) (lf 16789874468902) (lf 5509637)) (node (lf 8104935923207842) (lf 28505319488) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17062723127) (lf 17069305270300) (lf 17062723127) (lf 17062723127)) (node (lf 61196965) (lf 14523467587592) (lf 61196965) (lf 61196965))) (node (node (lf 53287563) (lf 207763) (lf 6697148158074922) (lf 53287563)) (node (lf 14645746219) (lf 22568521744) (lf 14645746219) (lf 14645746219)) (node (lf 54365831) (lf 8739901728136222) (lf 54365831) (lf 54365831)) (node (lf 62245549) (lf 5991532002289672) (lf 62245549) (lf 62245549))) (node (node (lf 4938833749578622995) (lf 28496930832) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32123999911) (lf 20421031960) (lf 32123999911) (lf 32123999911)) (node (lf 10892384841) (lf 23105404972) (lf 10892384841) (lf 10892384841)) (node (lf 66974455) (lf 6624438924614668) (lf 66974455) (lf 66974455))) (node (node (lf 49100435) (lf 26213908510) (lf 49100435) (lf 49100435)) (node (lf 64847543) (lf 11566088993820) (lf 64847543) (lf 64847543)) (node (lf 65385113) (lf 14180660320310) (lf 65385113) (lf 65385113)) (node (lf 200969) (lf 8317824282959884) (lf 200969) (lf 200969)))) (node (node (node (lf 43330181) (lf 213313) (lf 13080633310258) (lf 43330181)) (node (lf 23800925861) (lf 34142485580) (lf 23800925861) (lf 23800925861)) (node (lf 34275686071) (lf 8948396622106654) (lf 34275686071) (lf 34275686071)) (node (lf 64872167) (lf 16236615345676) (lf 64872167) (lf 64872167))) (node (node (lf 4829408839209325572) (lf 197999) (lf 6909079831214128) (lf 4829408839209325572)) (node (lf 31856089771) (lf 12805191785488) (lf 31856089771) (lf 31856089771)) (node (lf 31325523653) (lf 11979757476904) (lf 31325523653) (lf 31325523653)) (node (lf 62758575) (lf 5851894024521736) (lf 62758575) (lf 62758575))) (node (node (lf 20440228996) (lf 13423691717656) (lf 20440228996) (lf 20440228996)) (node (lf 8737021457) (lf 8948395816800280) (lf 8737021457) (lf 8737021457)) (node (lf 109141) (lf 8951009841290284) (lf 109141) (lf 109141)) (node (lf 17144231350488) (lf 11703822603276) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 5155429569463331854) (lf 26216529960) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 65097880) (lf 22568521756) (lf 65097880) (lf 65097880)) (node (lf 128715) (lf 7472855764734010) (lf 128715) (lf 128715)) (node (lf 216337) (lf 7330463102296078) (lf 216337) (lf 216337)))) (node (node (node (lf 43855495) (lf 216393) (lf 6204153822991396) (lf 43855495)) (node (lf 46486153) (lf 14588952195088) (lf 46486153) (lf 46486153)) (node (lf 17070641) (lf 8737702704864286) (lf 17070641) (lf 17070641)) (node (lf 65393353) (lf 14523744937002) (lf 65393353) (lf 65393353))) (node (node (lf 10611334667) (lf 213919) (lf 8176268602279996) (lf 10611334667)) (node (lf 8316454742348940) (lf 13768878748688) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 8177645701662856) (lf 8739490753450024) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32005804208) (lf 6696731277808648) (lf 32005804208) (lf 32005804208))) (node (node (lf 40185479) (lf 23128201244) (lf 40185479) (lf 40185479)) (node (lf 15449482771) (lf 6556820569615384) (lf 15449482771) (lf 15449482771)) (node (lf 42567) (lf 14591905005614) (lf 42567) (lf 42567)) (node (lf 64346813) (lf 8314800625960972) (lf 64346813) (lf 64346813))) (node (node (lf 84643) (lf 13424771230766) (lf 84643) (lf 84643)) (node (lf 25684698795) (lf 12805191785500) (lf 25684698795) (lf 25684698795)) (node (lf 52837) (lf 17069305270336) (lf 52837) (lf 52837)) (node (lf 210207) (lf 16789066016788) (lf 210207) (lf 210207))))) (node (node (node (node (lf 71303) (lf 207147) (lf 15964972306468) (lf 71303)) (node (lf 5299825684777029154) (lf 25007265850) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740166173) (lf 14593515615260) (lf 8740166173) (lf 8740166173)) (node (lf 30724709) (lf 14596199980108) (lf 30724709) (lf 30724709))) (node (node (lf 11565309168772) (lf 217429) (lf 8316590553594916) (lf 11565309168772)) (node (lf 8245123388097674) (lf 21223193616) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 15696547384002) (lf 14589757521950) (lf 15696547384002) (lf 15696547384002)) (node (lf 121453) (lf 6905775927597064) (lf 121453) (lf 121453))) (node (node (lf 6581131785) (lf 24470383632) (lf 6581131785) (lf 6581131785)) (node (lf 5444222897855681550) (lf 14596199980048) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 6020685853485732878) (lf 7260510700989484) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64349909) (lf 7331836686534664) (lf 64349909) (lf 64349909))) (node (node (lf 56967833) (lf 34124351004) (lf 56967833) (lf 56967833)) (node (lf 93751) (lf 7472851201331224) (lf 93751) (lf 93751)) (node (lf 31765065) (lf 8738530559816758) (lf 31765065) (lf 31765065)) (node (lf 199555) (lf 8597100238495756) (lf 199555) (lf 199555)))) (node (node (node (lf 9705989) (lf 213303) (lf 13491876431914) (lf 9705989)) (node (lf 86569) (lf 34142485568) (lf 86569) (lf 86569)) (node (lf 8471211567) (lf 33317492764) (lf 8471211567) (lf 8471211567)) (node (lf 64342725) (lf 14519710525452) (lf 64342725) (lf 64342725))) (node (node (lf 44906123) (lf 207203) (lf 8315629286219818) (lf 44906123)) (node (lf 14642600485) (lf 17477328719888) (lf 14642600485) (lf 14642600485)) (node (lf 14112034373) (lf 8953894180286494) (lf 14112034373) (lf 14112034373)) (node (lf 17074789935) (lf 6906325683415048) (lf 17074789935) (lf 17074789935))) (node (node (lf 7400970914441363) (lf 33328787472) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25681546895) (lf 17475181230104) (lf 25681546895) (lf 25681546895)) (node (lf 11827525788405776) (lf 17477865603116) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 64874167) (lf 5780426305054732) (lf 64874167) (lf 64874167))) (node (node (lf 8194894349) (lf 14178131155998) (lf 8194894349) (lf 8194894349)) (node (lf 25683644055) (lf 12803044293660) (lf 25683644055) (lf 25683644055)) (node (lf 63069) (lf 7473267544726582) (lf 63069) (lf 63069)) (node (lf 198925) (lf 11015017736206) (lf 198925) (lf 198925)))) (node (node (node (lf 69127) (lf 220481) (lf 16379168218162) (lf 69127)) (node (lf 46486183) (lf 17482438736974) (lf 46486183) (lf 46486183)) (node (lf 25683648159) (lf 11840973199390) (lf 25683648159) (lf 25683648159)) (node (lf 60657319) (lf 14522665423892) (lf 60657319) (lf 60657319))) (node (node (lf 23122482308) (lf 218023) (lf 6909217270168624) (lf 23122482308)) (node (lf 25412589197) (lf 14591904996368) (lf 25412589197) (lf 25412589197)) (node (lf 28104297097) (lf 8949360036965416) (lf 28104297097) (lf 28104297097)) (node (lf 8953285932850350) (lf 6696318960945160) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 28493292676) (lf 21917368344) (lf 28493292676) (lf 28493292676)) (node (lf 8737018385) (lf 11840167893016) (lf 8737018385) (lf 8737018385)) (node (lf 6128983214411523092) (lf 6556823522405422) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32298555) (lf 13490529011724) (lf 32298555) (lf 32298555))) (node (node (lf 25677872791) (lf 13425307579436) (lf 25677872791) (lf 25677872791)) (node (lf 8202774059) (lf 17477328719900) (lf 8202774059) (lf 8202774059)) (node (lf 24422989) (lf 14593515624506) (lf 24422989) (lf 24422989)) (node (lf 211225) (lf 8386956345506830) (lf 211225) (lf 211225)))) (node (node (node (lf 3359904263) (lf 212301) (lf 8174478674646052) (lf 3359904263)) (node (lf 8174891678910600) (lf 22559078416) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 36419) (lf 7049402587835422) (lf 36419) (lf 36419)) (node (lf 120427) (lf 15971283161130) (lf 120427) (lf 120427))) (node (node (lf 4866635141830415366) (lf 219519) (lf 8319479992864828) (lf 4866635141830415366)) (node (lf 6589011495) (lf 17067426214928) (lf 6589011495) (lf 6589011495)) (node (lf 61710027) (lf 17477328738344) (lf 61710027) (lf 61710027)) (node (lf 31736307888) (lf 6908249828777992) (lf 31736307888) (lf 31736307888))) (node (node (lf 48053911) (lf 25007256604) (lf 48053911) (lf 48053911)) (node (lf 12806297306258) (lf 7471614250740760) (lf 12806297306258) (lf 12806297306258)) (node (lf 6165082517612825622) (lf 8739491558756398) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33618516156) (lf 6274519346467852) (lf 33618516156) (lf 33618516156))) (node (node (lf 84517) (lf 26218102830) (lf 84517) (lf 84517)) (node (lf 33737762475) (lf 14179586563100) (lf 33737762475) (lf 33737762475)) (node (lf 118501) (lf 33317492800) (lf 118501) (lf 118501)) (node (lf 218399) (lf 6626776460582932) (lf 218399) (lf 218399))))) (node (node (node (node (lf 75403) (lf 198961) (lf 12116950016038) (lf 75403)) (node (lf 24607806119) (lf 17480968371258) (lf 24607806119) (lf 24607806119)) (node (lf 49640620) (lf 19955740) (lf 49640620) (lf 49640620)) (node (lf 28625477) (lf 17483234322508) (lf 28625477) (lf 28625477))) (node (node (lf 13766483841668) (lf 214359) (lf 6626778876502054) (lf 13766483841668)) (node (lf 6588487205) (lf 14589757504528) (lf 6588487205) (lf 6588487205)) (node (lf 15696546595972) (lf 7472852006637598) (lf 15696546595972) (lf 15696546595972)) (node (lf 25028547102764) (lf 8383519566338056) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 9573450028423176) (lf 16795152) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 32124526251) (lf 17483234322448) (lf 32124526251) (lf 32124526251)) (node (lf 32132931215) (lf 12804924929068) (lf 32132931215) (lf 32132931215)) (node (lf 64342741) (lf 8388192490790920) (lf 64342741) (lf 64342741))) (node (node (lf 8141339) (lf 13422887981086) (lf 8141339) (lf 8141339)) (node (lf 10915272581735446) (lf 17062862821400) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 56994505) (lf 14180660314166) (lf 56994505) (lf 56994505)) (node (lf 203659) (lf 7331287467587596) (lf 203659) (lf 203659)))) (node (node (node (lf 18106885) (lf 210235) (lf 12255731147824) (lf 18106885)) (node (lf 6587436553) (lf 17069324955720) (lf 6587436553) (lf 6587436553)) (node (lf 17062196783) (lf 17482429013020) (lf 17062196783) (lf 17062196783)) (node (lf 29151847) (lf 14522663326732) (lf 29151847) (lf 29151847))) (node (node (lf 10339228171) (lf 207209) (lf 7331291494119466) (lf 10339228171)) (node (lf 8199096845) (lf 23102248976) (lf 8199096845) (lf 8199096845)) (node (lf 14114132549) (lf 11842315376680) (lf 14114132549) (lf 14114132549)) (node (lf 66969323) (lf 8384069322156040) (lf 66969323) (lf 66969323))) (node (node (lf 11416119827) (lf 34134096912) (lf 11416119827) (lf 11416119827)) (node (lf 8386960926004366) (lf 10878098357272) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 107209) (lf 8739491290320940) (lf 107209) (lf 107209)) (node (lf 8953906156129462) (lf 6624851241478156) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 9998691925767180) (lf 17064349200414) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 65367721) (lf 14177439071260) (lf 65367721) (lf 65367721)) (node (lf 42523) (lf 8951423500331062) (lf 42523) (lf 42523)) (node (lf 208141) (lf 12253578945550) (lf 208141) (lf 208141)))) (node (node (node (lf 18632199) (lf 202053) (lf 14318926078012) (lf 18632199)) (node (lf 61166247) (lf 20408446992) (lf 61166247) (lf 61166247)) (node (lf 13150432353438) (lf 7470927861274654) (lf 13150432353438) (lf 13150432353438)) (node (lf 16267921993) (lf 28363538470) (lf 16267921993) (lf 16267921993))) (node (node (lf 23122482308) (lf 213369) (lf 6697973865543730) (lf 23122482308)) (node (lf 31856089765) (lf 24444431376) (lf 31856089765) (lf 31856089765)) (node (lf 29180138121) (lf 13766462832680) (lf 29180138121) (lf 29180138121)) (node (lf 62771921) (lf 6203875186985992) (lf 62771921) (lf 62771921))) (node (node (lf 8139287) (lf 26212341784) (lf 8139287) (lf 8139287)) (node (lf 46489261) (lf 7470927055968280) (lf 46489261) (lf 46489261)) (node (lf 16796599297220) (lf 8738254608165934) (lf 16796599297220) (lf 16796599297220)) (node (lf 128699) (lf 16376747056140) (lf 128699) (lf 128699))) (node (node (lf 13078217174158) (lf 26217578540) (lf 13078217174158) (lf 13078217174158)) (node (lf 5660817894048293914) (lf 23102248988) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65119) (lf 8739905486232634) (lf 65119) (lf 65119)) (node (lf 218393) (lf 12116141563924) (lf 218393) (lf 218393)))) (node (node (node (lf 9804452357) (lf 221517) (lf 7330466055086116) (lf 9804452357)) (node (lf 5370334616419582986) (lf 24979716112) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 104131) (lf 8738252460682270) (lf 104131) (lf 104131)) (node (lf 29152811) (lf 14525088692272) (lf 29152811) (lf 29152811))) (node (node (lf 27829026447) (lf 205185) (lf 8176268870715454) (lf 27829026447)) (node (lf 6589009423) (lf 27669331984) (lf 6589009423) (lf 6589009423)) (node (lf 14649955909) (lf 6415536008748076) (lf 14649955909) (lf 14649955909)) (node (lf 65923827) (lf 7330599735944200) (lf 65923827) (lf 65923827))) (node (node (lf 9857674860046344) (lf 26886311964) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16016933) (lf 12802243720216) (lf 16016933) (lf 16016933)) (node (lf 111255) (lf 17478134044718) (lf 111255) (lf 111255)) (node (lf 33353327) (lf 7330050516997132) (lf 33353327) (lf 33353327))) (node (node (lf 23264053893) (lf 26220199990) (lf 23264053893) (lf 23264053893)) (node (lf 8809175004828826) (lf 12806265531420) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 117411) (lf 17482429013056) (lf 117411) (lf 117411)) (node (lf 202021) (lf 6697969839011860) (lf 202021) (lf 202021)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x772883613f9dfe11b83de347852e19a86667549e1e02e873210a900a4038f2e3cd90b645d8f32414916a002841e0158096029809e74c9e2e75c814223a825a005400b1359e361289dca32084fe77f846e3098c6a31d8c7278e9e2e79088ea37d8cca2fa86e23868d32002891d8abc53a10e9df20f7801e056841e74c8c6a15e9e3920dc43a20d84a289f48d389c9e2d20dc5ea10e9df20f784a21359dca18085fe78f9d52347816614b85aa37b44ff0f784fe75c809e234841e2fda20a0998835140ccf614048d313f9d7211b843a0f788d277884a21359092772a27e78d872e1da8c8288290223808f2e790917630b8cca3a09d9a0c88791342cd0a3438ba91dac53a10ea2f677c45f37789df289f85f21da9e1d424dde214e846e10ea2fa77c48d313f9d72099809e0f788d220d86ed234c5a2782853a099809e11b843a77c83de1f7851a78788d24248c1a01480ae12884d67729e3617e8c8210c86b646cd00a475903d424c26602783de88288371de829d1f4c96201444ff11b843a77c84fe77887d214e85a21699e0a74c836e1c79e421289dca46c87de78785fa23486b64108f36424883546cce02782843a77c83de1bc874a78788d260747d30f791b22fc8bf631c9e421c79e0a1f486fa00f853146cc3de107801e00891b21be8c1214c51b30f7841e388809674c843a77c87de1f49e1e782836e23497bd388c09674c801e10e9df20f7857215e9e0a78e87d28b844ff10e9df20f7a30213f8df3151854a74c9e3a0258c6a10744ff8ac872e8c084d678d84f210e84a289f83de13f8bf631a8c76101a2ae1bd9e3a78b803e28381b674c44ff8c29e4230b843a77c83de107802202580a61bd9d3278b8df213f8aa24088f2e46c8e86388630b0f78c72380841e00886f58c0c4f211b843a14e84a2135a27e78da30278e8cf630a85028c1d0223cb918688d630314e843a77c85ca1739e0a74c84fe4088f2e40f88de1ad62ff23788358acc4f211b843a77ca2b214ea2fb12884d6772a27e78d8c8210b900e3cd90268bdc4fe1409d3233d85ce78e62b313c846e10e9df20f784a21359dca89f9e36320842e4038f3640984fe74c80961078c6a78e8cf6152850113fc14615184fd10ee2b210e62f3403a2ef47690258b3c49e0f786328bb84162fb8bf28b362ef006801e1188c0214b4f6f8b78f6d8bac8f60298c7624d62e72798a298b8cd1214c62df47590218b3c46200b852d8acc3de16f85b616e859278e9e0a74c9de28b3a2b278b8c7613184198b6d15e3de62d78aa85098b4d1b642f62b316e9d3201c85be78e8a0e30f88ea16d9e0a1649de28b3814633d83d614e83de131841a2fd8c727908d46461918e3cb8f3e40890be142891e1e887ae2a89dfe8ac9d718b3c14633d83d614e83de0088056029809e78b9d7223a8c3e283836e0698f6e3dd8f2e3cf902242f850a24787a21eb8aa277f9e428b2ce021be443b13183de76c9e2e8b284120279d720259d32015802200788ea0f78bf22fd8c263178c6a31c9e3678e9e422838aa224790b642f8f2e3cf900a459918e10e9de233d8562351443b14b85ea18f863a18c9e3e7549dca33c8c7e02e83d22fa843a37d872e1bd9dfd8b2c4c68afc3de1035db30f780a631d84153ffd1b63ff53c74f1870a76ca2be107841277c84d612893c278d62c7349817214c62bf8af9d7213184121038bf231c801e79085321c4871e77f87d278262c331c8e021be802210762bf02784c610362b309986f94f2c1661a28cb64f1841e2fc8c6a14b866a37853c38ac9dca32d868a1208c8217a93c24f193ca008805602580a60279d328a99e2e75c8c328ae9de219a8de98aec1468ad8f2e402902210b84fe1cb86ce1e886ee77f62b73db90b6069829224762b377293c61a29a0a89f85fe1809d5278f8166347852d8abcc2631a9e3a33d85028aacd4240891d646162a774c9d5208695858a8c3d602e861210c629f3e4a29b4798fdd8a5cc663b842132bb8fe6471913d083c20e00b82118a4ce02390628f02d8c8210c628b2f18f0e2e78a498a1d1ca8a0d1ae437627f7729df217b9de189eca8e2ce8b1976dc48211c9db526cc15a16681ad267c9b22678b1989dcd2214b4ed33b48ece30849df0d58051274c9de2bd89d189cc8f62ae8c6e24f4d173468d162ea626f477912589acbb22aa8376899d12a4718fcd898c82a238625f2798a15809e026131a089444de961319ea13d4cf52444625b2d28a722f262573af851220e87fd894c94e295624f3b28f15892cd1e14d62472f08b360af839a0c2a2433f791e63eb623f39d88c947bcfee45891ed88ec34a20787bd446cd262ea47f742e91da44647f31fd8ba61fc623733d8d3d88ccc7e33f8d7588bc2e60d483c111ac67211a4d5f2f0833e2d84d4f3538d5e308622b0d683b9889c846888c6ce1cf621f1b3880e1c94b63216a2192b3ca822b38b622ab621b0b48391885c1560578ba9884cc162fca20f027841d882c2661bd62070f383f9) (ReplayFast.packedGroup 6 0x13f5dff2bd8afa8a25df305286121415de30388461754c1667544d4733c8d45772cbe63505d9b88581bd75cc3ea38086f5430d15e4305d5318e852d667c8363fd53cb25489d94f1c3221e753c33c08d71466c8ea2a8891945cc3ea00c86f534fccf234f50bf2cf8b19424c0e2119508f32b8b19409c0a289c50230d8835e0144f734768f713ded02a404a2a13d5cebe2004f2b3ca80153d3c6061ad4f333cc80153d1c1660804f3f3488ba93cbc096107c3de1074e2323a8c462a8891d37cc3de8834def0c2893f3d58fc11dac3de31a84191b8c0da2c646db23d893d17ec0e22c645f334f86b611a9189103c3de02585c6103401333d83d60518a0e00444ff035846111ad1da410443b116845e00b8c0214d440b31c84070f78411004e2aa141400b0f786e200287a2004846a14e840a106802210e9e42101a2ca16a85ca77f9de21eb9e0910ec0120f7840a106809e75c809674c8056008846a14e86b278b88ea1b8800a1e8843a31187121c79dfe78286ee16885ca17c9de278e85fa0518a0e141a2de8ad440b11a853a00486e200283de31a84fe778840a74c85c678287ae3889dfd102c46a14e801231a84fe778843a78e8c7279085fa1028c262fb86b278b88ea1b883de01c81462838d42461918e3cb8f3e40890be141891e17aa27e2a78aa21189d7200c82ad11ac01210e9df20f784121038c6a0259e3a1da846910bc3de8b04013004846e1b8800a1e8843a77c83de12884d67729e36320842e31c841e008805602580a6027a2ca74c9e2e75c9dfe23a8c321c09e0a1b69de289f854675446db0f786e200287a231c841e008a2ca77f809e75c809674c80a6007843a77c85323449e3a15e93c510bc4d678d80121b8800a0f79e4210b9dfe37b9e0a388871e7788df275c442f1359e3630b84a27728c82004846e1b8800a10e83de1b686ce1c49d72027841e31a8c7678e9e2e23a8df2778a27e33d842e2fa900e476916937ce21202786e200287a20f78532056a2ae37c4def00486e200287a220f40131b8800a10e83de14e80127788dee77f84a2135a27e78d8e2278285c61729d3278e814633d8c2a3cde3061414e231e887aa787874a1bc86ee3808266790871e75c4def0049de214e86e200286ce1eb9e0a17185ca74c9e3a0518cf6778846e10e84a21359dca89f9e36320842e8bc8505234cf4e466483747590091b8c3d277284a20f59de20f786e213f8c6a16a84111b8c3da77f83d677883de14e8e2210344ff101846a13f9e41002c43a77c83de00286e214e84121038c6a0259e3a1dac57a74c46e3002843a77c83de1b88c6a104841a17285ce16a80220279e0a74c9de275c871e1c0836e7909dfe38086f617c876a4088f2e423a2fd1b8c00a1ac9e2e23a83de78e84067908c3a17e846a13f9de21b8841a01580960279d3275c8146283a2b68b785091b8c00a1019e4211a84fe77885fa78e8c3a1ac9e2e10e83de2fd86d274c85c678287061c79dfe75ca236882918617c8f2e40887691b4c146283a2d51acc3de0298c76106446b1019e4278e843a77c83de76c84121039e2e2fb8c5e00680960279e3674c9d72283a2a61c493c23789dfe1d3846917ec4067909e3a10e9df20f78cee33c8cf678f9de213f9db21039e2e007809614b9d3219a8a0e8a944ff78e843a77c83de16885a67829d321c1871e77f9d7202782661068bf63178c7688286fa78d9e2e1d3874a1448a0e77284fe787440778e843a77c83de31c8412106802200a805602580a60279d3278b9d72283840633b8cf233d9e3e77885a2782870277f8e028b286f630887de144874e3239e1e7729e3613fc48217e999d101de3a30f8a0e23a8c7210e8d4246391963cf8f4642f8f7a2478a9e0a481a60519de21689e0a1c09dfe8a48e9237b400b101800a004c5aa135843a37b400b101800a1359e361289dca320883613f9dfe11b9de2424876a1b490263cd900e10c80121ac9e3a30a86e11acc4a277284d678d8c8211b88361019de21da90263cd900e10c801200090223cb84fe77f83fe002843a77c85ca1739e0a74c87021c19d7279088d242d8c321ac891e2a79d9a0c882b11acd08e40fa2fe20a818e1ac440700284d678d84a27728c8220d84fe77f846e0f79172008805602580a6101809e74c9e2e75c88ea30c87021c49e0a79093ca7789d538ae8a0e3b79e394f2cede4f1de2e74c9e3a28393c545cc00a1359e361289dca320883613f9dfe0f7841e3098c6a31d8c7278e9e2e79088ea37d86e27788df2414c15a06b50133cf901137cc3de1078c7678b8c6a78e843a77c9d3228393ca8a946e31408cf640c842b2fa8f4e45c400b10e9df20f7853a0028df2778400b14e84d678d84a27728c8220d84fe77f846e10e9df20f7a2ae0029e3e10a841e2fc8c2631a8c7631c853278e9e2e790857633c88ea37d9e0a2fa87ce45a9e1e3cd8732403842d10ac4fe77f843a77c80960279d3275c857a15c871278e9e0a3b79e41002e2ae14e84a2)) (q (ReplayFast.packedGroup 6 0x6888bca0f08baa0b18a5a28f81c6278978e6988fc22ee8a2e42c91152afe44e5ab8ebe0a08b362af91ce8fa91626968fbe043830d2afce4a4efa3ea6968cc63a28e123868ee26998d522a38b3a2b18abe028893541ace4a3b98e128fa8e8a3319a59109e44e5ab8b3621088aa22688a269b9a226808e4a0b1842641a644f0f1a3fd912d97662f64473a7a3a28da64432e28b6e0de643f66190a190ec6ae1a5957165dca8e65d63db2a08b260a48e1a2ec8aad8f4c18e29882498f1ccc62cb810a2518a6626563b30638385665c18e0a49e81663ce623348e9d662ccda3548ddd660cb1a3a78cde25949232488abd65fce5e3c4597b3668f1565dce362b15973426a261623cb2a8f6506b1d1906a4798fae5e3c2820c0568b29da25140ed1ae40e554b89083914e4d78e65f99768f1988e4e4997a8f4884e6658e763ac8f0e3c488b265c8d620cf8bc28ec880a8fa8d96660998a25181e60e58fde3fa91e646b8fc6443954a28d8b3a2d48b6a663968a0a183798f1d97e65da3d2665a38b39da3894e4d39265f63b35e3a43e5a2997e65da3c66658e763aca43a3c48b3a22d998e8ec988d90fcb5290ed9768f1999639d8eb290dcbca3c3a43336d8ee990bc2ee90ac35a0f064270d2881e908c2820de641f0638375906c296014641738b8c21904c2922ec8e1a8be632f2ec82860afa30d664ce768d4539365d93926648f228cb63b30af833e4e499922cd8bb20a183028c38fae3ec8e1247991de3f78fca8c8837a8ec9979903e26e46f640b0d387bf1cf87be41bd06e420d1de42064072a089062a9640347990698ffcb522f463fb368a3f18fdc94644ed1e644e8aed8fcce6a39c8c218fbcb462b163eb29fa3e72d28bc942bd0b242b63e347aa3df46b910d8f3c1060c2597765d93922d4879965dd97665f978e8f3988e3578fea46b910e552cbc255263cf4e4a3ce0f187998f6c2860c063d7393a2218f4d3923c899918f3d78e4e4999265d8bd22d48b3a5a2998e0b1a3cb2ec8286386a30d8f1d3926648f2265f623b1b3a2398f0c8aa88a63bf2a58ba98eec1060bf63b73528eba3b863af31784113fcd0b23fc63073f9873e8bdd1c641c59874718fb54e5ce623968c214e4d3924e5988e5e3997e65d8d5e3fa91ae443a2f66658bbe2d3954b2f28a5a29e8a7e5529986662998227981d62518a294e5e3ae4e4ce662d3a3064e493963a78cda3348bca3728ef23b88ed220f63af8bf83c62d3a2f6665a3ae65d63b32028ebe3b963af5a282c6395954a5e38bbe2f28a7e29e998606e998204e998a8eac18e2cc81062519c560c2a3a72bb8fae47991398bde2f665f63a32a58ec2383639f2a38ac58e6c2d28c8639742aa2d60e563932a38abd8e3c2661bb638b22da3518e1c34a20583798e0c37a8dfe2c23ec62af0cf82be8ab83918dde2420c063570afa3218bde356623954a397a2f647991028db99728dda37b3ac8f0d8ddce5e8c18d62365998a2ee81da2d38e9e3379982299894628c636f22e813f3668f1904ec13a006813d8bdce5e552a356623a36e8c1909a2d38e9e8bd88428d462f78bd88e18dcceb23b962f72028e5e8c193924e58cda8bd8ec23c38db23bc636f1a7a36e65c88ba3c663573aca3558daccda8bd6357552a3565a282be397a3063c48f0e210a36a3f791e6426a36e3b9880a23863575528e5e3ac8f123c388421e099760b4a3568da8fde479909a238a36f1a78d9a65c636b2f0a3220e6997a07481d665c998a2298daa3c763673688da63086363397a3618c1e3066658e5e4e493968d8ce2638c8eb28d3635f0a1a2fb2a0a2f98d6ce5e8d4635720a978d8d4ceb23c4634f3c3a34b35f8d8a30863470f18bd18c4d1623f583798c1d78e65fa3126238e36663882a8c1630f2ca8a828c363438c28aad41ed0b241e633f45890a98ceca822ca82be0a383023eb8fb247991de3f791260e48b722ab6337344852d478d1e6478631365fa2fe38d998e384978e20aa311148c522308633311487758cbd9968cac89e89c632725389d98c8cbc2213834e0e4631f0638106744631b449a31747790d544ad1c644a630721aa3058c4c2922ec8a820f1968a5528b2a2ab912a4718fce0e1818e661630f2ab83028c2d1264778fb18c1cbbe2ec8a82384833e0a4837a3f28fce47791c63f8912a0e48ada2ab630344991de3f862ff2d38bd18becaae44a91c63f383798bdce5e3348c223b18d7e3c362e33898e3230862d74588fed8b0d1de3f262bb3f791e642662b30cf8d5e8abc37a8aacfde4798fc58a9c2da88a43fb01f83f98a2cb360c2627f045900b40291d63d64cab32b8caa2c662733b2a23739d8f11778cc2e3a18cc9424c3e232b9091423c3e242387662c68cae778508f0f8845e1e38e6242362133058c020328461883c09206f620b05681b1790cb122735e3f316899e33a45030f387b2155850178ecd1205685b214c446b11a8ff9070c16e2ea41bb06e801e0705e3733f8622052850578bc64632684b6) (ReplayFast.packedGroup 6 0x11f8745916ceb2216a4598f2ceb23c38db620f8ee9791d1c641ca22569bc1e67915a3f3ac93bf22e99794edccc24ed9a7e3c89a814edd3920c38cc2469834a2f2a44e2968a7a3e98bc2213a49e3c895966a786ae47fc1d665c51a76948f22695519391398a93efcfce66182f9330cfbe2d38bca296a3ca5ab8e820c39a3e0d293b64ef93928fa8a7a696957e04e9a6269781ba2cc810e2ee8bb606389e67158f2647f91a64648cc22e38ea23a99a6e397a3623c38dbe3a74cc327989462ee914e45291de47990d644190ea2658a262868cc234f63cb3ef8b5e4e48bca913a48a62b62372d78eb2397a3623c38e9e36c883e3bc5a6b3a9887688e49df0d489dd3efd39269aa2368f29a6e3ac8fbe62ba47f47387998f2c30e69aa23668f834a2ef8ea65ab93928fa9a5a043957e04ea3ca91f8a7a4349a6269781ba4798bb6279818e4529c562e363cb2f28b3a6998bb20a182fa3ec91de3f283760639a5d8d0d78e3ec91de3f2a42588de44e62b9a6a8d0939165cc10a92b554b32d8e89473c8b688d510f68890d1440ca822aa4ac7063837d0c3c30e0e2910241a939247391020c3838a8faa4962be8b1e2ce99725528ebe8f2910e0cf8bc2898909a42791e64778fde44983922b182be5af554b3af954a8f2c8423c496c66aa9aa60afa3c9552d10e0cf8bc2928954a8ca96c66a98e1a8ce64a30cf8bc22d882d23938fde3f991e64718fae44890722b187465af847e8a259730c3838a4409972925510f20a910d65ccb3a440830e65c91cd921cbb291bc2868c3597321a882a3c8910f2f096c26a882822eca2ad440d1ce0c3910e44099724e4645f6a0a4568ecc10a09459732d48bca0cf8ebe29ea3b29178ebe65c8842216997e1e09a39917d59691ba2e58eccebe1aba43a9179595440d392473910e0c3886a2d48bca296833e8fa8a7a440a2e665cc33e2f099724798fde3578396075878268b62e7561882a8ec8bb68b988e1440c86a0cf86ae560958a561882a2518bb6279a3b20de8fc647991018ecc2720a4997656351032f08fde440914a0e48a262b88efa2e362e70de9ca78b0909d443c30e0cf91ce2d48bca729910e0e2939229e81ba8b995926aa9a9a6a386ae92c62e72d48bca0c3833e4739ca64438b2e8ec510f2b68bc221a83923fa91ae4438ad22968bc229e8f225649a9a6a381d68b95ca72d48bca9288a5a0c391ce2f093928fa8a7a729959269f9a9a6a386ae0758946279a4868f45ca706ea3ea0c391ce0cf838a4e49ca61aba4aa6a09a7669ca4b391981d606386ca0839e5992ac6ae042a4a64798fde357a4aa075a4af8f1824e43691c63e663b38faa3b26a064ab6a7a32a68b64a704290d23e4a3c6094818e6a15ca72f0838a4e4959656295828caa46625195761b2a43a55c820e2d88e4e0b481e67298211928c30e473939221a8bca0cf8bc229e8f22927d5926a69a8e923c6ae07583968a7a3d18e5c6ae0759e478e588e1473c30e0e28ebe4e4a48e3ef9a6a41ac3ca8bf4fbf5ab82be0cf8bc20e28b367918fae3ec8fbe47991de4588fde3f291ce0e488425ab8b369258afa2ce8f126999a6e2ec828641aa49b2028379925c3ca2f464932518995923c30e4e48b522f2a48b55f8a5a2f0a3ea29e9a5a6989a5e04281d625189e60638242921ca2a920da223e4641f2eda41d8d0cb522f2957e2968bc28fa8a7a91f9a5a6989a5e43481d625189e6479a34191fe3ea29e9a5a8f19a612b1cbb22b1647b2d09975552cbc268996a604382be55283098becbb28be64770a4a2f991cc2920de646f210997d91ae2f61d14f43005915e3d064673afa45d918c2be0c063ef2a3a3ed917c8a665e645b210886265e99fd915d596914c18e6a4644b55d818e68a621b2f0888e88663b38ca878d791c2be5e34ac72a082923868aad0c3d3920c398ae2b18b4e2f2882a54786ae7918a5a8fa98b262d810a8cdcbb606382520e1a2738b08f95791c2720a4a449774e2823ee5a032eda3b12b1c30e63098ae4e48fa60f2951e2b18bd544cd16244c4fa763098ae4e48b522f2951e2b1c6ae296a3ea29e98b262e98b6042a3c606390e2094841342c8fa50c3cac68bf83c60c3835a3af9a02226a42e0bba2721045c630be9c5f6618f99104d3922d38e668cd86ae0718bca296a3ea29e813a2af81ba0938f923e68f9e47991c646b91023ed90a671786ca3718dd637486463a78eea1dd8e3220283ea10488e27188f025b19dbb0a082f9718de4676e847a7745c5f7189c5e7478baa2c6818e278894228a9a858cdc1c62f2939253095962ef82828cd63434408a298cdca5a8fa8a7a560958a561810e25189e60be8a2a3eb9a234799101680cac68bf83c61e24ac7913879d2afc10204296b1109c3e68cd430f1099a6a8bf83c65ab939255f81022d38bca3af8abe3b8878a3998dca3a742fb0c38ada0be4abf3848e3669982822a08bb22caa3420c344270d68ebe4e4a44e5ab8b361098abe69b8f123c5a2722be8b162c18d62))) (q (q (ReplayFast.packedGroup 6 0x470c8ea8ad51b72eea33d1b4cc3e1b451af299997146acbb291d519f2f0a2ad462cbb28d751832a0a26945bcbc28ce516b31f93c1004c56200443fb31383f910ec3e610e4d3f30a8d3d459c3d277c516311f9db5457c4868a350b30f197710e5cbc20e544330f48431141c3d6141450b0f58509143c3d6143491723a8915246c8ea246491f23a891d2acca822ac4a2b2ee8a292abca822ab4aa72a08aa50e7cbc20e7438f2f0838d0e6cbc20e64f072ef8f0528dcbba28d4a332ee8a31289cbba2894a2f2ee8a2d422d0b2422506742c906544fd16244f4fa34588fa13f5d1623f54f3b46d8f393d8d1b63d8514747691453ccd1da3cc50bb47690b93fed1da3fe515b476918943dd1ae43d503746b90353e7d1ae3e7501f46b901d3ead1c63ea50ef47191c1417d1c641750cf47790cd439d1de43b505b4779059425d1e6439425f479825d41fd1e641f49eb42589e93d2d0963d2515742591a9454d09646050c742590c5252d15e2524f8f4578f8d3d9d15e3d94beb4758be93cad1d63ca514f475919d3e0d1d63e04beb4598be9452d16e2fa514745a8be92e3d15a2e351434548b8d44fd1562e350e74528b8d433d14e2e34aef4508aed432d1462bb4fab44f8aed27ad0e627a494b43289493d2d0ce252425f3ea825d005cf4a0054f3b3ce80153cdc55e33d83d63cd63cb32084370f484358f0c2d20e4cbc20e44b632f08b6165eceb265e638f0faa38d388c07a3885e370f59e35754c3e675444ff0f884fd8a4cc728a462cb0faa2c989dc3e689d624b0f9a249106c3de106492f23d892d24ec8f624e4e0f2a58e0d09bca9a09b44170f78415119c3e211945270f98525118c3e2118445f0f8845d116c3e21164acb2a38ac92b0ca8e2b049fb23f89f924cc8f624c493723d8935259c8fa25945370f9853514ac3e614a45330f9853114bc3e614b46fb0fa86f91bdc3ea1bd46ef0fa86ed1bcc3ea1bc63af226a42d8e8ce6a8e85e3b0f99e3978bc3e278b62c70f9a2c58b3c5928b363970bb88ae0f063832548b198cfc38e2e18a298c5cb563378e9d8b9c08204b49232a38e3e24862a738f8e2e8d26247352a3f188dce5e8db5ca72698b1969dcb5629f8bd9437d0de46b8fba0be512744991de3ec82f943ed16243e5a47251a25e26499778c590ed55ee31a26353b79038e8947fc2da8f051938e082f9436c3c68a94fdf2f082be0e44fcb2ec82868e14fc30f7a3ad3e9ceba3ad8c210c3c30e2d38fa52aad1c6436436b2a082868e1a2662aa430f8fa93923308fa60da8eb20c38fc23f291ce9254fcb0c38fa60da9392330878a3f0ceb23978f0e366997e3f0881620f8fca3f7878222f4fdf0b68b1a3ba8dba90e9cfd3f2ceb23978f0e3658d8a23e896600da2353f0d3aa4eba2350dae3ea0da4fb7238a43e0c24abf35491fd0daccc20c393923f0836a2058abe6a096c6043813a06ea45620f9d252afccc2214a49633088160d293923e9830e2f28a5a04e8fb620f8fca8b98abe7809de622b86c93f2c6ae90e94c256088ae0439e013edc8163f286ae2af88e242890a647191ae3ed8f9e094818e91296b669c82c62cc83093f2d4c2560958655d8b320438bb60b19d360c2958e3ec997647782723f2a3850daccc23f093920c39a565aa9a422ef810e2f28a5a29e813a55e9a4a69181ba1ab8bb6279818e7159d1e0948dc63e48f9a3e79d3e47991c646b8f023be914a3ed90a62e382fa0da88e13f0d3920c38cc23f088163f78bca9138a5a631884e4ed4fdf4e4830e3308fa63f088160d28bbe3a988529138bca29e878206e88c646486ae238909a4798fde69d883e7cd5a77063a44a2d898b5464d58a55d951e5618b622ed89e63f8a2b2477827245399762e38a825634fef3fba33e2384fc369591922ef8bca0cf886a29e957a692a48e6914fa73e98b4a3f05a6f8e191a772988e13f0d3920c38cc23e991a63ac8afa3c38d963668f122108b1e2d48b3a3f0834a205a39669b9a760439d368919aa169dda7a69d98b22ec82862eea2ad891dd3662f9a126a581e68915a6f5a896ba59c86962ee9a6d3f0cd965aa9a426939a4a04382862519a460be8a5e2418fc226490b243851a72d291a53f6d0b23f651a72d491a62cea3ca3c896c269fa39a6a863cb5b19a826a9a39b0439d372ec82860bea37e8e14fa78fa8fa69258fa674da3973aca47d74dd3920c38cc23e991a62f2813a06e9d365649a8e5b09aaa1ab810206388527479d2a1b288ae1e65d3706e8f225b19a82565a4560438cc61ab9d363759d1d4edd5961ab959623890a646b8f9e91751ff3528c213e9e3ea3e950730639a8d3e9ccc20c393923e99a422f2a44e0d2881629e98b25609a762f0884e8e54fa74ed8cc20c393922f2a44e29e8fa62f0833e41c9a525649a9a6a3884e92350730cf8bc22968cc62cba3ca3918e76916907247f8b623f791e6426a4a6238881655e51ff68b91fe55d50731ab957a5629576251a39a0b48fde3f991e647190d241c8996) (ReplayFast.packedGroup 6 0x9802a8fc43872ed819a0e043730dc8b720e166ab27284ea27366a73548e3e3b866a30a78ac19a7c986897669b026a69705481b19a4d17e333668f0f883de13b668b0278ac99a1c09e0298ac19a0e3523c58d7e8fc47430f483da1d0667f3faa3de3f98bc207589463eaa67b2de8a29946cfe20638bb694666772cd830199ce39299ca39d382cd4e3ba4e071bc8e0a3818f1199cc0a20a7666f00681b199ac1da7e666670638a6a090666327c8051997ca562948b12996cba20f066573af8ba9994ceb23baa2b63b94d0f34389f9993c0920268ac192dcd6e25189e692d8f058adceb2891a2b5992e3f23c665ef025a5ed991c15208263fb3c4a3fa3c566432fd86f1984ccce4549005826e09a984870a1c0a021826dfc2826871680742e70d482e60ee663f333811698ecf6645f66372798a2d98cc18e2419e85983cebe947cd5a3ba50779839076947662f14487f198acebe1fe64a78d48eb239a9a5f3b99a5e3ba42eb0baa4a5989cb262cb972d988ce4e39298198fdcbba8fd4e872aa8e8626353b72c993b62ab646f2ec82c691b661f0cf8fdd986cb36041a4cd983c2d298362d727e8ba941de2d641d6617079a5b396c839d984dfc61bf9fb1983c8728f551332ab91321c94f773ff8f75981cd5a1796603980a60a981a15a15f9ee9982c53e15a85667bc660715385527c46603474a0fa7b2855a83751d34749ec615ca0e197fc53e15b85668616377153855686a51d315185427b351bb3018e4125dc09e25bcc7210743072a0896e448913689b913a24f91be0c189763a2507b35685d52b3c2be8dd8fdd2acc0a21b6497341e90c925bca822b38ab225c83063eb893e44e91d225b497325c898644e91ba3a265fb2eb8aad97dcc963248b1997ccc7239065ef31a85ce10765eb0b18301979c90644065e329e8bd516cc5b2109513344c9061977c2c641bc6ce21d8e5669a906e1cf62ef8bb9041793de4e750822e7de65a796989c9976e2c20df65d74498aad974cd6237765cb0afa5ca5ef42b304082f90a9c2b200882a5973e29a88665cb76d8fe52d5cb5633789c9971c01e04c65c34258fc592ccb2292c65bf02581ad10ac16601440ef10a80ee00565bb3748bc996dca7a3678de996ce4f228c65af056852d96ae4023eb65a702386d9968c8fe2ea496f25b8e89967c10a093643b3658a49699c8860748399698c87a0e55a5f3188e41369c1d63698a2d696c1d609058af075838d5efc34e90e557f43190051adc6b62d48bd21ad8b520f1957e62b97be0cf9a5e2ed818e8fa9a5a29a9a669038a7a69889e625181d628a91068b090e60dda5128975a671ad957e697a3ea69697be06383c662b833e699a5932c8a591966e39e8e48ee20a6a555965ce4e3a26593241829246062878a18e89963cf0e3c48d62210a56e28c621b0cfa219962da2228a43930cf8391961c9662c66583075914595fc01a081657b2eba25e92b8aa595dc9067ab657342590e995bd1163fc839595acfc68a69a22948e5220e365678a68395958c0da259655f1e1830d956cc6e24b655735489352c3cb0e27665532e08a19891cd52891654f2799095952c09a24c654731b8939950c1d60e5653f251a2ad94ec3c294dc1f207e805194cceb294bce5e3c3652b34b8ee1383c6ea383652731d86d9948cae628a651f21c834e8f04da72e1838d368cda6368a2e1946e2c20dd65173af8ee9943c902285643b2208fdd74cc09a24d56af66191b54ecc94607593b246d53bb90e8aad4eccaaa2654cc32d28bd11add57e330846e5ab93ba4ec9d32296a50e69681062cc97be29e9a5e698818e2ed9a4624382820be8fb23eea2c23e783760d086b5944c90209c8ac1937e4de264650f29f9d311adc24209481ce07281da1ad8f42412650b286a50743d8fd1940c0c204c64ff22aa4f593ec13200c829d93dceca3c464f38f78fe98c3c28e8c35d3355f96ae8faa40e6999a5e5ef81ba0a1818e74c5f5b2e18a157a2c51e1ff5d336999a5e55f96ae696810629a890674c9e8a7d6808624c64ef27b8d8229247ef1fb8ba993ac08604c64e700f829d8c6e31a2a951b73f9910a46d64e33ca8ff5937cae60c264db2d0a47a38d82728e482fe240a4d72b98991291cd1629189f9934d98e3e98ee5933c2c60c251472518a29332ccca4519179932c08e24c64c705481bd930cb4e2f264bf2bd8bc992ec2be0cf838d92de3e228964b32419102284a4af43d912d55ecbae241957a44064ab2ce8bd165dc98e65d8a11929c2e601464a30ed835a230649f31b8935923cb4e2f6648b2798a2991fcb8628a647730da205917ceb23c5626b2ed828689a645b4658d3d452cf424526457316893590ee30a0bf642f10f8681903cb3a2f2635f029a33f31d841d8cecd968de62b78a98f0d8abc9e6289628f028893589ac906440913624f988d77cc2c66235db7661988d65ccd2e37751e7316892d477c94e2724cc333097bd476c0860238ac1475c0ce2c651c72848a2668890e9)) (q (ReplayFast.packedGroup 6 0x34989f9a38ca6289768df1a78249a36ca6228a658329a89e696068d72cea39da34cb4a2538a7227368cf29a8251a32cf9209368c73e48249a30c27229468bf2cea64ea1a689f3e9a89d969ca722538b4a969a325a2ece7622c8f1da2de29e0925dff3658a7a9789dfe2f268b339d8f0da2bc9e69f8444311084eda09ceb2a09a7e5a2ace3e8e768a72258681a28ceb2947689f3ba8ee638b8d4da26e3de44b68972799a224258ade8ab68930438309a23c096a0d688b32a8465a21cc0a3068e7e9ff41b700681b5a20c0c208056975a5810a5376527029a525a1fcdb63c351433ea9141a1eddbe24b5c5f717824da1dc09e10647c70f583da1f16873027a83d099c2661be686f116845e0378ca9a1acb3aa19e39e9278a51a18c9ae4768935a17c17214d685b3448531915c3de0f985d126ac9aa91568570758a29a14dc5e090684f030812da12d7562419735a11ce763c668433448529a0fcc6a107683b14687fda0dcc7210668330fc8729a0be29a3d266e73ac8ee99a4c5d63aea6e5252c94a9a44fdf21e8fdda0aceea34ba551a09e2463ba4ab33198ab1a08c4b2a07c0ca04d681b0748395a05d1da0cd674f216884e6cc660b9d3a60a64763272d28a728c9681327981d60e3a80f93c8a29954cb6e954628b1be8775890c84e0af8fde890a289a02c8b266468078419a6685b68033938e4a6d1617385ca19687487ae8756173a00a1861e9a171a00c7b21eaa1c19ffc8fa2a48b19419d06697e5f2f7cb8aa279d67fb2fc8c0233a67f70b5826d039c2de03967f39ab840631c8ee19fbc956039660b213a6099fac9da2738c5a1b667e73ac8d9a3c367e32a08bae43353234c69322014631b4ba92e601441238c6898d047c11e0008121049c2de049833588ac8a288a674b3ac8f128fe8afa8a566e339d8e6a1bd4bcf2d28a722f366d72148846606557b0a39579979cbae979660b211885264051b312091b12b1cbb62b1578f0b1978d55ecb2255e44570f884558ddc85e9d24b132bd8b11699c53e8dd51d398291d13d2c2d2699425f2a2825d27ac8f227a48ef23b8f49252c8ee25247bb31b87b9998c15a9b86313022a311989cb3698943fb0f383f9294cb3a2b049232cf8921257ca56294895e99850bf2a390bd840cbaa291c16a29151c727991c50edc35a0ed60db2cea391773c19a4945d9f2e98ee9458dd9e8409162836848a7735eff9b59efd9f7c3ee9af85829b467db1f88ba90e0cfda0e067cf9b985d57a1c18e7a1654339da7cd90ec882950614323f88fa90e61037679df684084768504b5723d88fa2d567d7133a7a59f4cb5e2a488fa399a7cf0b88b199f1c82a9f167cb23da6f99f1c2922eca2b19f0d1a63f254b7513890651751df527948224194b529dca764774b8b3588cb63774abb062818e62d47bb2ae89391edc7ba2e287b5462cb2a462558b9f09a0e07495899f0c1e607595719c3c166347a70d9efcca637a67bb31986d99edcd923618c21457cc9a1278c5e105801a11845b305685b10f4c3d245767b3032812d9ebcdce3ba67ab05685259e9cc5e02584159e8c64e083679f1d5a79b326845d9e5cc5633a4fdf0d38fdd9e4cc5e136a78f02284159dcc4c29dc678b2839a719e1c9c204d44573028456014678332684659dfc0ca03086799ded54621395f19d0e74264d67772209b19004cc3e004677332680ca119676f2aaa4919dac0d611667672249b959d8dada07595a188cca2288c675f03284619d6c0ca116675732684619d4c21602c811147bd1ee3c1674f21a885e21498e53ddcf76067674b2238876641674702da72d9d0c8726e5673f32984619cec0b610d673731f8ccd9ccc0ba18aa72f3218431892c166892672b3339152406672703082051cecca613f47371ce8aea1cd6723059865a14b671f018a205167cd121679d519c6cc7e30da6129c5c06e881671326ba2e98bbccfe17d86ba8bb850546cc0ba46c670f19a852d46ccc8217f86ba46c8431772cbde772670b4318f699c1d48e52280519c0c1fe8eb66ff020a6959becb4238da3919bdcd8e2568a499bcc9ba316808e24e5a5b2989a599bbcaae899a41d2c4cb122698335314cc523188e9d9badf1283e858686a66e714a853605685e59b8c5a696f60cf009804206b5dbf3198c6e3bc5d9f76f848e12084967675dbf833849211e9dbd833e0ce76966df9b7a182846853e86966df9b78542159a0ed9b7e102153a1699b6e6da8469f4215aa1a59b6e6da7c885667b666db15f857284066d79b5a1161549f3d9b5c55a1539ed57bfe17e7bf857e83a66bf9b5a6be7bc85567b366bf158a6bd9b5df46847855286166d39b4855a15fa0f19b4df061539edd058c3a20588201912e44a5ed66cf20791a99b2c18e09466c78459f3e15aa1a19b0c19a06295c59afc58683866bb025a2bd976e5da3f8629738fa2968e466b70d291a9419d1364198729833c4868336313132a2bd418c7268c490619acc28246464132c9a4119abcc6a1014b73) (ReplayFast.packedGroup 6 0x56a5fe300b801e04d471b1d78e8e13a878d1c5dfe21c59ff61c686fe7fe5fe37f89fea84987128425feb1c0871e8435fe37f89fe61c19fe97fdc7167fd870e80347171c887161c2a1c59b4c02e007812d9afe6be9b4858a1579ec5aadc7669dc49b302089b1271c3322718139aacc14a78daaaf07b8f8e40b6aab4069032aa9c4320038505aa8cba60f06a9f07982d20e66a9b3168ce98f3cb328f368c70758da6a315127449a5e5aa5da228a6833ea6a65072eda8d68368272240a5060dc6a9331b9d31aa3c03200f82090e0c38244d6a8b0988365aa1c16614d6a8322a835a93da24e2c5a70e0f0670b30c8986047a70a2456a7f97d8b463906a7b0598525a9dca9a2a382ada05cb460a6a815a9cc34e0b488720e764179a9a4163b86a6f02c805a0858115a9ac4dea99c32a04b6a638f6829244da9f33f683719bae6eaa7c67f72b68ae62654353054812e014a8820d4a7f5a97cd2214c6a5b365a531a95c08aa94cc5e1066a4f02e85fe10c66eba93a6ea159856a7d166eba939f2615fa6e9a93c582161856e7c469f3a93a9f27b2858a9ba69f315da9f1a93e1067b785728476a4b32aa585a91c8961e46a433958745a8fcd2214a6a3b1afa7b63776a370a0919da8cda228a6a521a88c9e629881da28ba84b920a3d1928e84a5d051c30f182da92891c18f2cb7e0e74213084839d470c2da0f183bd1ecceca3c345a3008801a1bd8c06119417f029a08a23a80967a8808a762809e7ef805600683da1c4825a1c0a0968208c7205fa06205185a2101853a172a09233d91c28b78f2a14280b202d87b27dea03e82187331d5aa21168c0967a8809e7ef870282087128258c7205fa06205180a6822808a762805611b84d6128aa32823a03e3d690b62618c3202d811a0a3891905fc09e7ef825a0f680a682280967a8808a762805600785a2101846e13584a2823a03e2618c3232080b605fa3ca10c873217aa0861f3852505fc8ea403901642e8f323d9891605f81158f2c46e135a3ca8236a33029a08a23a808a762809e7ef80560f6825a3ca84a202da03d470cc3e28391c1a8bc05a30a8a0ea8ac9862456a2716aa83da88c66e1288459a87c29220c9e7d9b3c34a9b36a1b2cd9a0a55c8bd28fa8b3a681a5e268489066838bae041aa17691818e5ec6a133588aa5349cd2614b6a0f0a18acda82c28646769cb0d3884e0e5674f1e093f96f0dbc2220884e6ff5bc36e2886a6f04da7688a29a369659f1aba59d18bc1d218b660b9d3a609291cba2291435f0d7a9c9979cb2297941272d68125a17cd26a17598366399810c1cb320c166ef2eca6ed470c072470667f299a67d92dca5e92d626b2caa2694eecb2a4ee5a472979a451b4c3d61b46a0707581d26c16a0321688626af6957075a95628b69ff216a9fb2189599a7dcd9a94b69f315e9ecd559d56604199d97e7c1066785e63798822e7e769ef55a810667769eb2a68a961bd69e73978e9e3388789a78da228a681d691fc39a0e58ae691f691b39d88b2a5fa919a77cc9e39f68df074a8dd21ec87a6c669db1a6824d968ca9296869d71aa8249a74cbfa3068e41a73ca9639069cb1b9a7f5a71cd2e1b08ddda70c6aa1ab9391a6fc4521a069bb42e9179369c1d63698ae628c5a630d39a61a6dc8a68fe69b3386a90918bc87a18b69af41d8f0e39d95bd8efcc223b4a3bda6ac9e6948c1d6948462f1a484f618b5a630749a61256c95a2c669a7221833e8f069a32079b898b5c3668b5634b3aca6a68a9a3a28d25e8b4089e8a0146333225a3312abc2862ab699f009804a0a766833aca6a69a0699b208a939280ca029f869978e78aca2cfa2e9a64c1c690b68a710fa8a598bc83a98b47bb02887b945bce1a45b6937216a935a63d156406698b027a2bd94ace1294a6987216886a60669830b4885a0e649272d6829a249697f0fa83e21dd697b15d8a19a5dcd5a20f674f21aa74da5cc33e0a08acd383ce2e383696f11fa745112c44a9fb696b0a39885a59c3ea0f987f11b6ddbe1b6696320ba939a57c9462978991774ddd2924695b02482a1a55d1163fc838da54e37e918694f2a18a8aa52c90e4525ae721e9ae5943c9e694369470308051a50c18e2419181a4fcb6a0df693b2ed819a0df68b7a2d8395a4dc8626ab513f44f908590ec34e90e6933062837da4bd85a2979875a4ad806297980da49c86221697d9080c0d60804aa72418aa6a47692399381b1249c926476a64e9a180a9a47ca5e94f691b8d9a8b9941c9e69418a15468d0ba4686917366a8b9959e5664264d172ea8d1627e68c3240a8c195ac1d6279a56a0df69135e486ae53d4f533d490a98becb26386a2f9a43c18e9428ac58bec33e0a4882a8be689b251a8ed9ddc88e9dd4aa7a268aa5a42c9062a968db279a8d92a9cb262eb8aa5a41c89610f86c21a0638339ea381a3bc1d6279a8eda40cc6624b68ff3aca8fb9f988be3c468f729ea40da3cc1e6963656f0d3884e075a56e96068ef0e6a4f2a3668eb1ffa8e7)))) (q (q (q (ReplayFast.packedGroup 6 0x77f962e251830a54f82d22f08b2e39387963518b862de8211351e3ea5849dfe58b89460c2953e28a8a5a0a28bd51e5cbc244291163ea8ff28f2430b0c2963a3c8963e3ac879657a8d430d688aa93d8f162c58b06840a4291e5c796573830a58e8f2258f9a3e56b885691394de0b195128faa6268f5a5aa5e34c43228a2551e5c30a58e8f228e2963d0c2c30a57aa44e54494de20aa2fe310962220e8796563430b1e8a44e54488165378c42588830a20f4d3b22da359324e4c23ac8e5ea1fa3623b847af21588e28aeaa9d0c2d5123568a0657a834a0c2962e29e9dfe93087ad281cebe20e8ee90c2c9e68fa96122ee8d5a5448bb65378b320a9828220a837a464830a3f18fce0db9a2242590ee66186c6a478ea20c08d623b88aea3778e1232d8ce23a296390c2c82a0a08ae28d09cb220e95e90a2d5128fa961249692620e28bc20cf83ca2d48bca5888a5a29e962e279882a01a828a563a51ea288ea23af963e57a886a3c8825658e9d021e088c501ad51220a9622279a3ea58489462ed833e49692620c2958e20e8d5a57a884e32482562b88a8a0e48fe23faa2c2420a3de0dfa3861f0a91e28a806a0608a05324d2664978ea23a98ee258fa36258e9076573a80a39da8f256b425721389e62ed833e2f090962e390ce3f18ff242291060dfa386a72a3221f0a91e01a81820958a070789e363d0902d0c2d622279a3ea58489465448bb60cf8bc214e819aa5881ba20f8fc63f6a29a6888d5ea478a2a57381e68ca95ae58f889621a9c923be8b8d0a2c53a0668a0606e9c8503de3ea58494de2cc82be499925a498925e0d3884e8c88fe63fa99868bda3de324963a9308a5a29e962258ba91e25189e62b3830a28a828a09d836e04380f607981de56b8f42a09901658fa746a90877e5734c930afa3228a6909a21392664978f22238963ea28a826563868e56b4c4393096225448bb629e962e2798bba0bd8c42563a51e3a88ebe0a995ea0a0a4260d29cb29704c4354496220bd853a06681ba0a9828279f4a070668bb6a4e8fc63f4909643d8ea2a0a47970bd951206687963f399865808a060f24b132d38e5e3a74a070a082fa0bda3ea584836e2cc978e573a38a1df87af58f87ab3c896391e5c80a1c3c2820dc461b3fba3c1142d1daa1a45030a39125126cf7a45944671968c9a13f436f0db95660438102584436f5a5972d05fcc5a24e4127281898224540e37fa849a049817e038836e18684661428c9a3a48e9a140872282c874e037450b142a01e1d3878d142c46632687221e7878e0b8874e82c8c561428ce9186c36e810861a3a4a05e05f8722804461b05fa01272f861a1e7878e0b887228178c56380aa7e33a470b2d48bd9186c79e1e382e2142cb5a2c48b19140c0de1d3a01d119dcc61d3a9e90dbc17e7ec9fc27ed874e1198501038dfea126812605f836e7ec9fb603885033739fd5038de2e7db9caa32685a2310850211880ca0389d562c680623a68dd678f9fd27f389820898a06245a2d2447861a3709fd9140c4661d59fca3109caa32685a217a86321929fba7f685561409032234850a3a4870e7f7450b72a8dd678f9fd27f38a06351446778b9f6e326a772117a78275585ea18c864a02b9fba7f68dd61559fd20898a22aac436f7fa849a049817e0db84661428c9a3158cc233a461b2888a6d168cafe1d880dd142ce92119c70a1c4a0350dbc1267fa849a05f870a80441a70b88b5a8e0417f069836e7ed870205f436f317836e05f9fc21d385a2106436f8b381a60db9fba1eb9e2e7db814a3739fd63708dd633d855e7f69fd214286222888f3640c8bde4558d750dbc702069cc5e0db81a6811436f16d8405069cc9a78ba2ce37081a6457845e11885ba16d80ca7a99f8281aa0c676382169e7a84682d861a3c095b5069cc5e1af840505fcc5e05f8e9210185b616f8ef105fc78e317817e810874a812841a1ac84060158096813853a16485b616f9e9a80ea046815836e283814633d87aa0698f6e142417f3178c9a78b8dce8b387621d5874e33aa0668279cc67dfa0aa25a8dc2375861a33d9e3e82ba0a68288f022888a0601e8c3e35e91a224541277faa03e04984661d3817e81f44673268c5e119801a106417f317817e10641277efa01a0498e9232440df42484660378b19049dfbe806a03e7fa81261d3870a81f41277ef8c9a11987960498cea3158c931c8a095126dfea2be8b163a3849a1d9aab60cd8795126ce8e2c58afa7fa849a0cd879d26cc982281891625ed0c24658d39126dfea80f9fb63508dc27fa8c923a3a03e373a0568168cf21c6a04a17a89ba813807a30f80ea3918cb637586be814a7922818f0280489b23519392461918e126914e8b4901e35e891638891ca299897a3a2959126cc5861559e9a26ca039350dfb63508dc28164d433a38c9226ea04e373a05630f807a1b28dce375853a815a05233c8a06350918e8b48916388896a9e5a05d7fac4e212fa03d26ec9baaa655ab08a8a22) (ReplayFast.packedGroup 6 0x761a1c637c8c5e31da07281ba126895c066261891a2a782ae00fa20d871e0e2805871a7619fba017a2ea81b405f14ea0e28058d2e824a0a2025896e81e8c3a017a127430917e269610f3178f2d269c46e12884d680ea0723208986333405f017853a838a01634ba092828809625ba07a30e919a26184d681c471b838a016134868714e808a8af431b3708685031c0c60c6812d038cdc226980e22c684221a1c71a1a141af0209fe206b610b1388e921e75d9b3b69d99838c556161a0b27a760cb14e840a31c8f2e83284c68244f6b4318f6a04660cb131a0a181ae06a7a99e9e1579eb9831e01680c855e80860b713783261e760ab023a555825ca0a08c960d822e08a064819a52f608b535818a597607f2838aa25ce6063818818a064986d81dc4c676c606b81aa076156a0c181ac58a158a069818d62606695157efe0b282aa0627a88552806855a8208ede14e8c6a37c9fbea0fa09681f80a68228aa2310818a064986982cc53a06e60ab14ea09206ea0a1824e09215e8562818609381d854682460a37a89eba1529e9d655d8726bf99560cfa0a25d08b522f2a3ea82a962a2968a7a7059c362cb81d6251a0ae6a48d5a2819bb6213a9caa788fea42690d23f1a3de8f18a2a28c99ee2da8d621b1837e3778cb6924822e89860af075833e06286aa0928f923e5aa328b0a93d82ac82e82a60a36bf99560bda2fa70f8b3a9259aff58a9afe6a4a44e5d098720a0882a06283723f399868285aff913974261c828220a8b3682b9afe0a29bb60d2962a8fa8d5a1af9c1604182fa74d91923eb8fba70f8b6a688a282a3da40e70d8a5a2518a262e2a49182be0ae212963a6ed60af58aa44e5d098720a0a0ae6bfa3ea70581060be8fb28b0a0b282d88de08d837182dd7428fa9c16041987282c88de1aa9a920a29bb63f29c3ea3d9c36251870e08682820bea3863eb8b6a96260b35d09c16041987276e9bb60a288a26a481ba0629d2a7c584de04e5dbb20588e2428998676e60af913974261c869e82b90a26618282828e0a20be60af61ca046238a0ab6a4880a205a60e6ed60a3041a0a1829e43e23860a38fa9c15684c84e0d39a11827c646080557f4418fe291f40fb313891a55f83f903bc0fa03b601f807a5e581fc0a69a2519f2ec82862138816467605f0418a66090605b0ba8b1955cc2d2395888e55c60572518a6628c6053397a445813c412092435303080820d4604b22890d96acc6926ac604720b868e23860430a1910180de47a38da6fa3b880a2955601f448a00f688a91d7fece5e93d47ef1fa87ed2abcbb22ab5ff70a09feb3ef83717f7c2862caa6ed696c18eaa58f926965fdb3ca90b62475fd702081327f4c02e06c43772ec82860dd5fcb20e8ee57f0e2720dc5fb72ed818ea385fb32ef8bb22a0834a3f28ea69705f830419d35588ce365885f7f8a683917dbc96a2418a6a7aca54a8325e3f298a9a976dc6a68ec5d8f0749d572248395731d1a60df5a67699a29ea375cbf0cf818e298a56972cea963f15cab368a5316acc18a0945a67218a819686c8e28aea355684c28e2b35a0f3d48a2d346cd1a27e4fa33e890a9682cc5a3a75a0776d8fcd628c87e35b8ea63c157b331ca8755a8cc32a8a51673218cfe185aaa52f9c8368b7a2a22f991655a5c86a0afa8ed58fc9e6a128a2958ecd5a281562f22aa359588e4aa0c8a8d5584e53619882e5580c286043912557ae3f29f955cf8b18d12070853104fc84204fa4f6475415705581b156bc85a2139b2d563c3ea0f9880555ce67e0e7556705a820954fdea20859d89475d53e47598e621298c9475c84621598cd0b7c2de475553f213a935544c56283754df0f883e619e52676b198d221c9ab1476d2665a894de68691da5ec83c6628833e55c8b523ac8bca2968a7e29e9a0a6819a0e5628946963a81239d82d267f54df1ad97b23c8a55e685526749997b14eecb3297a52671ad95728fa9a06041828220a82fa3eca2c20dc818e68252632518bba2cc8a820a18bb24ee82fe3848fae3ee913a8a08e469248cb63a7525f0b1978e0a0882a3eb8fb244ea2c22df8b660de525b041a241476da0a8ff96a292a8cc26849a062ca8bae24191da685a48e55c8a7a041aa1668351db8ffaa1a5a851a3468a5fe699a159468e0fa847854a838518f2ca833ea8351871338fc1457c052408a839447c94629981d696c508f2eca471422c3c61c250830eca7a1407c4be9e0432f0cb83162c64f7b0c98f793fbc5b68c44f7b02184dea134f6fa1b876242343b70b683c60ed4f372518b36432893e8f34e0320ca93935ec0860ab4c4301a96012dec4b69d54a378a1a4911eac946985430b8918dba8de428b0d68c4103dcfe23fa90ce8f78ade28d406b1ea963e2de9512205830a54fa3ea0a29dfe584a3fe588962e297806a03d4d4710f86792ded5ea084c21258f87ab2dea2fe1ea4b7b0c2828a54f42130c2953e499925e8ca9dfe91995ce58b95aea7f81e60848c9258e42138fa9612)) (q (ReplayFast.packedGroup 6 0x2b3516f2cd8842386916e4d098c62269a569b397d54d0c89e22d98aa9b39761497c6b65b0925e6a8a3ea69f86b621097d220a8bb2a8d98c22269a527e09591497e40e89e8942296925e6aaa3ea29e9a7e6a695920418d6e0768a321a7a482093525f2508a5a22788b63aca37a69498c228e834ea3c9a991efcad61ef519b29fa40d44fc69e444c1da42ec94658f4fef041a3ce1a781da7174f5355d9a2a689869ea478f2b3d488e1394c69e076963d37cc2c62cca3412dce3ce1a7a0a51b7c6b61e1827a1b7a4c22dc96c659294c21a78a7a5ae83025ad4b734a6929632446df1df827a17a88421b78ef62308ebe2dc94f28faa0365f097c6339c92233997cd2dcc6b60a0882a2dc8da355d9a2a8faa0366899a32339c1064494b7393082c62dc88e21a795868faa0362fad58289a8c412dcce56426909e42891e28b09986910837297a8f062cc8d6e246818e8fa95811b7c27a1ad87862108b721b797d6565882a1a788e24278b778b0a4520dc4b732d3a4c23ac8e5ea1f8eea92588aa20f4aef42b88e1248c28e0a097cd1eac33e1ea43a71a7830335baa2109ec27a1df878693091da0c083a61ada4c2248a3ea29e9a2655d9a2a68b8946041969662988a268797b6203834a0a08bb646449231ada4c239582c6248a3ea29e89b25ee94f25f0a22696aa3cd26cc2c63958bbe41b9a4a69089a72cc894b251925d248c8a241a491b29e9a850e9c8425a9a3ea29e96b253096b65ae894627983a622896721c6c2d2a3b43a75a98bbe5aa8ea6592834a41b9a6a2ed8ae244f43031c683024a5929a0e996c51c6d3a668e93a20e9c8a624643031ad88420e9830222ea532229892225293ae4ea8da21c6494b0d39a122b382720a0a47a5f349234d09346246dcaa1c6c83e8dc43030b186b621086de0c08fae3eca29a41fa2c21c69a5620397d6910a2391c6c84222898c60e497d50e9c2c68bf8b4e93088422b48b322ca86424f693d66a09aa62488ce629c8a8e38d9a925659a9e3a7a8ee3988e5a6318fa630883a63428ee11b7c2720a3a47a6a94643366a53109ec27a476431b2bea49509ec6b60c68f228fa9a7e19098c209e8b522f297d25648a7a6a3882a192cbb672f9a9909eea465b09a522cc82be8d59a123f99aa2661827a903464322ba44e1e4431b0c6aa461e488ae22c9aaa5b198c6695a2428fa9a8204195950c6c77a913a3fe0c8831a10dda3a5f598c6565a7c63579aa63faa8f68faa3de6a79a829609a910c6cb523ac88a620fa3723ba8c62352a3ea9f98e6a2dca866390427b29f95928f39a7d097c14a1888a22aab850d038c64a9cf405f038805e158854a157a0e234b853a097a0c682ea076820425f1b7825e7ab911276c425f3cb840e31da02506bcb1a1d9a889049cc7e333917620d86160f440e30178562152a0e214e843604980e206b825e7a8a10e823425f13191861039eb506bc06630f8cf6806a02e37589b280a40e304984360178562152a0e214e825e72ea01a7a59d8280b84de02080c627186ca09e80e204e8136032831a0b740e3337a0b6038412710d805e158854a838853a049896a26181ae097c25e103a2be0229d11097c4c609741af8069e9676084de06b44fb2d1a391049c4360178562152a0e204984fa806840e7a844fb049843613e840e017843604984fa18485ea30f856233d8d2e14ea0ca8af8fee7b0809e7449e6a01e90b620d914e0f49e9a190864a7aa916a7af461314e86c913ee0e2017856282c9e95049c05e838812601984fa18484de760461313184fb152a01a097c4d27624127017854a8388126320871a131a0e20498c8213e4127017854a838825e04986121c6e01a128a03d184c4c6838825e04984fb12ba011097c46e097805e158a0e214ea2a213e861212786df06e9e95184c1ba7a644fb017854a7ef425f30fa729049c46e049871a0178562152a0e214e825e1b7853a8069ea27de808a931412711b805e1588cf615283d6838853a13e861218581260979fbe1b7c4ca7a59f7609ec082931425f14e9d827449d42025a4c5049cc3e23a80b6269917645e917e20d8bea3ca90ba3d9a73a2a181265a8891a04681160b186de39489fe2ca827a0928f923e79a220978a2e2dd894a2bb49a730f8ccd10dc05e152855e8388d2e831a08213184351c6cc822618c3e9ca83d110dcd2e838a0c681a809614ea2bd017de9e81b8c3e1c6a0e28058d2e14ea0ca10d84d213184d6761a09281c805e8288df2269443781e8c3e25aa2be1018022027808a2fd8c5e7ee9d8681c807a42d883610d4df345e9fba0258df101ec07a4665e9f838a01630ec0a614ea33d1c6e0e28058c3a131871937cd0ba895471b30ea0e2805853a1c6918681c471b838a01614ea98a1c69d86838a01614e9db281b9fba9ae9e9ea8b90b620da2be008840a101a07a2fd84371c4a0661bd872e1d3a03a02d8c82121843530ee0e28058d2e14ea09282880968af853a838a01634ba092828809625ba07a30e871a) (ReplayFast.packedGroup 6 0x136aa55630ce660bba7fd62fc8f609c828629494a562ec33e946839162dcb962c658b3344a72162bc1d66c258ab70a90ba71358a7208a9315f4d7ca59057cf041a6b15f2d96e71089b271357c30758f928f457bba5483714b8c2be4b857b7066818a58a576319184fd30bcc2e26180795b1c4d2a0d56c30869d115afc15299ba6455aed7e65fa89065fc41b705481b6991510f2518906279a95e4438a295add0f628551830d28b32241818e0a19181368e7ca36856b33388ddd5abcd5a0844da32d08da15aae64210656a776a847e83456a347aa3dea47569738d8ee559ccfc63f39a226618a2a2b9a675592cb229b35597374a515562c33e6995587007841d560c2c6888557f071a3ad55dca62696551f43a8a1953cc2da88a54df440a4ae7ed54c3395888a92d53db07595712dfe67e3ea8b7e62b53d70a3a4612b7cbb60cf8bbe2798a62a0498aea558ade3f88efa43353cf0cf9cb290753b32cca3b94ebc8de58f53ab0639fe94e9d13a448a9094e8c1d629989460af96ae8f353479a1896d4b8cb3204193b14b7cbb6063833e9768b614a6c2c63fb529700d804208194dd17ec5faa9241232c88906297894604852630cf9189497c026a67a869489c04e00a829ea1a511b44688050bfe37e0bf4523148867d476e40288951af021a4f9447c882a8d4e873a19109444da063f250874458ff2a72507301996a13d4cb169198eb2aa0835a22aa42a3c58806365aa8e9b84a3304189460768a66093a48228c4e07829a3cd1d1c8e28ae8d5d0e6c90669142131d1839a084830e4b792e2324493302889310e6c6b6084830e0e649233e888e10e6ce068fa874624887825f097b69309622913885e3958a7a5f3976253c97ca2c882d2075a67e0e649238fa87462d382124e4a4c25f0964a04389229be8e3691e878a0288e6626a8e9d248d7c65f389224494e730b1a3cd381c2120c397d5368e6fa38d9dbe9344ce7011804e0d9a5a12ddda6a0d2881e4218fd642347471d182121e349739ab840a3bc491b04091911d1c74608493921ad830e3c897d68faa80a77fa38a5f091da5f297621a581e646b94f11d7e5662384747084830e5f444372079191084c21210d877a1df86b68fa99921d18f225b19a8256597d6041882a0a082fa2dd8fb11d1e3ea5b09a7e56497d2041882a0a082fa3eca2c241c8371192cbb2a82443724687862d486b610d8f225f4882a9138bca6309a8e5648a7a1924437084891a33990da1ad8b522f48bca0ca8322296897210d8da21d7874691999fd368d762444a466476475f20286b6216875d28ec33e44749b32ed9cbd1d7e4f639ca24e3588b522f28a5a3afa4668fa8a3a29e8d7e36f8db637191da9a3875e90588f629449732468b522f2821233990da1ad878625c89b2631885a0b4a3ea29e8f51339c91a1e1821220f89723399aaa695a44e41d98c5339c212246883e26ccb523ac8bca90c8f1525cd3a64e89a3a994a4a5246c2121e4891a25ca35a68e49731e482121ad891a25c883e26c97ba5f5884620386ce381a1bd26cc79208486b6246897220fa35a695882a21186ce86fa38e5b182827ff49737fe97d668e96c60b19a923afa3ea6a0a03689a9aa5246c97224696a65ed82823af8da1246c6b6217891a59297c63afa3ea80d97c233994f1246cb4e9308ebe8fa8a5a06ea0360a989b25ad891a6a2958669c82c62fac10649849b326c94c266596bd26cc2c60a09e820638be925cc6b620fa4c28fa8a7a06e89b2217897259294c25ad882a0639f3526cc1ba5ed9a1e912882a2149f3525ccbbe395885e26c82c65ee97c25f2880e8898b322519d0225c5223041850145bce560b4885a2038ea61b3a4093d4d5966a09a92a269a9d3cdddf28df8fc928ee35a4f393d29a09aa23ac8f16365997a3c48e7668d8e6a2c597d29f198c20d6aa8290a8806aa386f51d6c33e2b346df0f2a4a909ecbba3cd42131ad86de09e88421d687920849a365f4882a91398c23d49591084c6de1d687922d486b609e85ea45b8a3a391a44e2f288be2338a5a3c282121d1d7b662995760cfa44a69942132d4a44e084976253ca3ea77f82d23d297c25f285ff2cba67d084c5ea210882a44482d29f1833e357861a3f9869e8bd922648882121d19dfe99485ee17f860208387ce7e451132f28a5a547a3ea77f869e62c98b644498b945bcb520c58bd128ecb529ff8b521ad85ea210a44e2f488be233832a28e4f530cf869e1864a3b1ec8d623b28bca296a3ea8cea87e3718dbe3b88eea9a38e128a9880a1d798be62e98b22a998b51d7c5ea562875e5f29a2e9f19a951d7cf521eb957e1a7a26e084a3da53c475b1ad86de09e877a1d2875a1d7925e3c88a3a4a5929a5b1a3ea8cea37a5ac96ba358a34a5af8e1a2a996b528ec6b645b8b3a89ea7fe250a40e2968a3a8faa8f66a09a9e5659a924d0c69e04181da279824e9208a2928ee37a9038a3a8fa8ca225980368d2516f2cd884245b9aa622788b669398be0d38922))) (q (q (ReplayFast.packedGroup 6 0x27380ee3ef802a0138b4e630939e0f193120a8806a48292ce2d398c203b8fbe00a804600e8b5606c9476477962e88d94364e3820a4f982860769e49477c8f652791de0a09e854b3d2ce58b92a5482c3c648292564a9520b4c48b4e63093862d398c201a802a01393120a888f6011920a5068b560a181b2503a632501520b2d398c201a82c639593122ee802a011803a2d581b204c920a523a3aa51e520b0b18e562ee8a822ca988e3eb913a251925650a406b4c4923201a920a48592520b18b5689a924d4e7e2fe273538f4bc818e50c53872d594754c8c9ce23d802a011803a2d581b2492944e51192fa06393220f192b64c4813204194b674b5323492944e06388f692a94b67ab52cb071a9054afccb692452bb1a7aa2149dc1e675549cf03b943a4ae92764b2932a00a804600e89ce52481b251f8132063810674492560f252bb49d92ba4e18fbe03b943a519932a5248bb672f882e58e93d14aec0ee50e804600e83c60ed94f2082529f00a803a04c88f6013804692a82a24a793024c892162418106765529f4a78c428c794794a7c8f60a19fce79a8906063924d489e17e859856683a5207135a875273c8f600a88fa00e8b4a55c8a7e27340ef8fa80ed480c1d61d74b6323d802a013a6a103bd2022d88fbe4ae80ee4ca92061e88eb24fb8ce6473928e48994754a1d32a481cf224ce5113241836903bc0ee4818a5e25187a23ac93ee339a38a68f9226444920a394929d481c7a23ac93ee33992be8e2922644440ef4e780ee52092862ed834a20588f62b19cbe3f490f63c89fb64e391de2948b3a09c88e68d192cd239c10646440ef00a804606c834a20589462ee88f6239803a481949249d94ba2798a5e2ed818e2b19cbe3a98fc64e19a266889096a2583c628a8a862a29c9e7268d6a35981324b281ca30f80ee715539f0d2881634b939e29694a652492762798bb6a4354a75208d2e0d2881651c96ad520cf22527539f34b834a2058d5a2f282122f58b520f294724e7949151cc9e62978bb6a4e819a94252873c892854e7cf226bf52bb4808b623ef947e4ae8f2252052bb4c0924e20594722ed9cbe4d8a44e4ae93028e2922652952a32a488fa2d1a541480cb623ef88f600a8c0a2fe803a51992024e7924a4a89a1e511813633a8cc6042a3c678c90e224f88f652da4aa29483c609c82fa4ad5a1f4a8920223d802a23e803a2d28a7e42289cf04b89cd4a8d35e480939e4928fbe4be944e55d810a4a85203480924962fca5225da0d94fbceb29138ce5480cfbe4fb946e4be834a3a9957251189464be92022ee88f6239802a011944e06c89e6298818e2ed98be29482729078fc6688a8964258a2a35a8d662a18a8a7269a1307281ce242a94962fd44e2ed89e62ee945e52d8a8295c9fb555cc8f623e95714fbc7a24fb55732d28a7e9aa53ef513a3ea51188fe3ac8a922ea8fbe00a804600e92fa3398156063a44e68f92b604c93ee08281060769d0952ac1daa76545719c8209505c2124dce7de9af52c323d94a92d8cb623ef92c24929372684935d4dce7d24ff87a22ee88f60e2834e075aa723fca6fa4be8ce65178ea22a08bb22e389e651352c32d892c14b1ce563c152c3513931251792b64be924a46092a38fa94452d8c8f65159a1e62f834e2d893724a8a6fa4b092c60ada3222038fe28b0908e4a353732d89a1e62f8fbe23d802a013804600ea7d29bea31a50692322058bb272f940d2d8cfbe68798be0d387a223d802a013804600e8b629be8ce63ac92520758b569c1949e51c8b2255c4b630d387a22d893723a88ce54dccb56279834e2ee8fe23faa7e2505a3de4dca5822058bb631088f629482728ac9215687d4563ef9a126875a272ee89e62ed8ac606381b23f19c724255a1f2d593124a3920a4af92ba4b188160d28ac62418fd243d9fb5684c3c68bf58bf3ef88f62d5936a4d8921e4b58bb606388160d2837e3f490f67ed890652ae6fa4dd4fef2998fed515cfbe52a945552ce2c2a5854ab0bd93122d398c22d5947644494a751e8f36501511352982c644454a75069232460940d444c34a205802a013804600e9112310a7062b194878dfa3cd51dc02a013804600ea31a4c892164c293020b18b2a8f381062418fba8a0a95d2d5ca7e2d554570bd9069505cbba23d94729be89e69f894794dcc8f600a804e011803a9be93214c4c8f600a804e0a78a514b0ce6666552573af9a113efd31251593724b088fe2a498be8fa947650594aa3c894b23ac8baa0ce948649581063efa41d505e3ea51d93724b088f600a804600ea6fa529948606c925604c818e241810674b537351588f668794b268993724c48f2252aa7d29be94169f194a5689da1e52c8b520b6a7fe689941639994aa3c89455689da1e0f18b520b6872e8bfa885687cb528d188fa2a48b5295094164c4945623d937268794a6294827220aa2b22ed9485687d45623e8a922d4a54250593129f19371684c35a96859ff3ac8ce5665cb4e9ff58c7) (ReplayFast.packedGroup 6 0x13f475b0a89cae503872273e42a304780860a8467312b976113fcc82333411f71680620fb88d2736848a50c90024018f66454943613f9cee30d86724ff811e72884ee1d692c29cd9cf51d6c13e14e83ee71f85da36da71a73d467304f83ee501941a176411f71688d213f9cee30d9cda50d8062122943240191524008f664ff9ca2047867271f822e55646733338c8231f9cd64b09cf5047c8d27369c5a122806250c90023d993fe72884fe2c08af2275a69a0189cda12294324008f668b6813e14e83ee2a39c7e176822e2ac81160478c4272b800e0a1819d19bc67273d44ff736943613f8222728943e018848a50c8ffa4108ff620d813e14e943a1d69cd6739866e2db44ff736943613f943f36f9cf513fc06212294323fe90423fd883604f853a50e9cd612f8c9a1ae85ea18284fe728543b180a96d50dcaf22f248d32349c59506ca8e25a898650648d3018943673b849250c9006234943673b942a73c813e14e8af22f28dc634f9cf550dcaf23758bc950cc13e14ea2063128c3673e940e73b54072a3940535eca8e2a68d79507ea6a730541ba409ce904fc13e5068e122e5942a3b8541b73e941e3b79ce2084857e506542b2bca5b9507c21273c8586506c1ba71f540f2a58a8e3158e92390413f736940e5069cfa3b7813e73c541b736821215a9c7e1c88a6e72b540f7388566084540725a89869529ce94ffc0b208881152a4c5da0844a6f024aa750a8c2a273049170208a922a68152a5142a32a38a9a0c782a11fdc9161fd8a6d4fde98e35d53ef28893e79cc90163e381ed4f7c5427d153d34f493de7ba855e7c453df162856285653d37c9a16e156a1a94f1d3c615a857a151a0f14f1c56e7b7853e7c1456f152856e7b153a78ba97b28e4539f31f8062124898a4dae612881534f4da9bf1420d08229e934d4e3cb2290153874889bb14ddc9828254a432c08a422ea536b6559c414d8cf22709534f0ec87b14cfcf22655533b22fa8b2232530b88f88bd4c0ccfe185a7468bc85051f9c7e69f640e312c80e14bcdf2e7c652eb24ba55a68252d700e92cf29ea4c14b0c15228f80d651552a70c79fd293a45a32c585a14a7cecaa6d5293188aab1499d1d6499525318295a9493c0669c25233016a751048cb3697a40fb2eb812101fc07e03e4c4f2caa0412e4cb3a14246d315886d1247cc4e2474aaf2ca8aad271c4ea271407b31180792dbc4be9e742f33b38b6d04ac2f204a4a472e48a4548ac08a5b1521716ea7d505cc172a394d2705c8d2547be14200e4fbf1a786921ad4f4f00e998139bcb329364e0f2cd8acd33dcbbaa254c3f298a811306cb469664bfb2eba4b11b4ccf61b44b6f39b8e0d112ce7a8cc412b04a84492d5c86a9dd491f01f891d28ee3e281549cf0ca84ed25ee2aa2b147bf20ba9311eae6ea17982111d6c8da3d3473b135a83516bc5ae06e40e303280e119cc6721ce413f15b821103bcc3e25e891d01ac66a892405f20786ce21c834e0b4aa361d68b6e1ef404f07988620e540472c98a822ee89464e9403b04f80ee00e8fbe4be963a084a3ea273924a51381d62798bb64b3aa9672f8f9243aa97a8f4403b03b8ebe04f838a01a8e823ef88f630680462fe803a1eaa3ea0ce804e08187b2296963a084882e482925249389e6a5894722518fc634ba29a6888eea3b88d5e2898a2a1f5923235881e6390922a294a9064f1805d273c18a77347b32f58bca2d483c9013e3ea4c293024858a5e25187aa0ce802a013804600e81d6960a81244582d23fca31a0e5a32a21a933903bc13e0e2806a03b94263c899fe50f413f03b89ce50987b203b89ce01a813e28e92f24a988fe2a493123ac91ce50d8baa4fd8bb20a1833a77ca46e3ec8e128b0a49a8dc4a3b3c8943d273d25604f47b3913813d0e3ce4e0b1913904fc0ee4d3806a3a088f604f838ea748a520c8931104fc7aa0ce92d62f4936a2ce8b52487813e4dd9fde4a4438f1ea833a4b58ebe23da0da3b99376202a41104fc8f6384a0da386937501ac06a04f89ce4b5936a2d5802a01181b20e392920f2929d0e3cb564da921e063802a01181b21e1921e4d888f600a803a4cf81360429d2e24192c104fc9ce3ef813e47b838e51b8e5e7fe87b266588423588b560ad92fa5118a3a49252cf2988a5e493438f04f89ce2d38bca29692ce51791ee01a8fbe49281d61ea906a0cea7d24ff82d20e3944d4b3e7ca273438f2798bba0e38fe23faa7e28f78efa98d51ef04f80ee509413f273813e01aa7d241a47ab23f8a92995413f273806a03b8fbe47b93f62d5940e5018a5e4b3941e397813e1eca4666658d624f782b61ea92e94b3d40e2d5940648c886a075a5824458ff24ba923b0cf839547bc9ce03b8fbe0b4885a47b8b5650c942aa26923947bc9ce3ef91ee3578fe28b0833e4b39252a58932358e82114b3e4c258e8a5a084920b20ba0ad47bc85a2738fbe23f8a923af8baa485833a8f08fea8f78b564c2a5824c051df2238e5647ba21901ad322)) (q (ReplayFast.packedGroup 6 0x1424f0b4898f0a15396c53c2d7b28454e7f3c28dfa39f507b157907a0845997354a6fa4e580a28c5a55525be83e25b8ef1660c0b6320a63d65cdde61539dd5631caf62be8cb1630e16a7c8855a86957bb8679f1a156a161412c54615ca1812f8cf8e4124bdf2f78be235d57b3489854283f56c785f853e86856a323e88fe2928039468c212157d1a25a8855e150857683c455f841855e83756a3468a5fe160a805152c54a08455ab0569e3a561ea5e3ba55730568531544e70e3678d26293538f2eb938d53ccb36a5c54bb3ad8e2e3b9425f33f825d52dc8327149c3e5d5819a50754a7367803a9ed549f384a6cd524c9e60d28ea642554836f198322ab97054f7cbbaa2b53d32e7a6f63e9454b4f4854a52085464f75483152a18615c9f05152c57615e854a7bc547f2a38ba951ecc0639ea289017c2820175477009804a0ab546f5a88f050e0c2922ec83828f654670a482825c054572d1934543ed3c643e53478d7934514ac2920a09755149c52a1498bf256153474d1a39150fc28646450fb43e943750d858654454377b285567ba543397d8ce93cbcc723cb541f0a08b365ee4f1f1a2823a0889e61144c5120844ec33b08dfa3c7541b32aa75d503e4aa0ab497b25ea219501c18a76d50fb4f1a10685b85527c94fd70638fd643e9f5a2b152c32ed9cc5499c82a2039831493d5ae63f8846646452f14b8d2614a83622ea51970cfa41121ed1d6499887a21b8886641487b21e98e9158d196493a0e61589ed1493c5861559ef5465df5284b85528655187885a20d45fd9f25ea99de51c99e9431c2ee22ba539430e0da8a3a8d542dc82a407c292402d08e400e2669794fc32cc8aaa661a4dd3dfc66a0308a3e3bbc1660824ec7044900a9d14e3b30d84928814e230cf875d383cec23b1a3669924d7b3f18ada7df491b0a0891916dc5b67704c2f0a482825c64c2b007a4e5309c2e217e87752e6ccaa1dd4b430a08aa30419fe9245cb422454a77254832d245c91638e8e9d29bc3221c549d70a39845245cc5a315a391234c34a2ed8cf63f1a4251dac02204d475b1a299711c1c3c665945b716da1490eec2da0f183b91c0c28238346fb174866f9808211172e6ea08445c75e38ad656045bf1a288e116dc49283445ab196aa79103c32a04e42ab26ba4c90a8c21a04fc60a1ae411f16a8211027c0c206a40570479cca01598c60479cca015808a04f9cda2a58a8e2a69cee16d9cea0279c7e48a9cfa35e84d272b876a2a89cf228399e612087127359cde1d386f506ac08a134aa65027c11e732805602784d21034057027813e736811e7328a8e71680560bd81aa73b85be12582aa1729c7e73c822e0a8a52673a42a3283924d06ac11e732809e716813e7368a8e317940e13582a273e840e3f086b2a1d801a71f85ca73a9cae73c8a0e2a899e611f87127359cde1d3901d015c11e732809e716813e7368a8e1718c5e50384d60a89cfa1038fc21aca8760159c7e14e85ca73a9cae08b9cf2283a07e38890c60a08f7e06a45c70479cca0279c5a04f9cda73b84960aa9c7e16f853a1729cf230a85b673a8986a8b8a0e430919645f9dca33345bf73b82aa0479cca0279c5a2c08af28d79cea27589861718edea1c9cfa16f9cad171dcea71f813e7369cf215ea78916fdc5a0479cca8d79cea261813e73684962a38aa230b99da69e90b612888366f69cd61a383d10aac13e7369c5a125811e732809e02585c6501840e29b841e25ba35e1289cae3099cfa73a9cd630b8c82a6e8ccd027ca9a2a58b962e6809e16f88010a8c4d6a94409f7388a962a686fa737811e7328a8e1c087060a89cae73e809e0aa878697c45b70479cca102ca8e949413f0479cca131811e732813e16d8b9a2e58a962a6840a1be85bf1bd874a1ff440b0479cca04f85b67389cde0a8c11e73287021c19cae5ec9cf904fc11e732813e102811e1319cc904fc11e7329cfa04f84c6047a98a732413f0479cca04f918673b413f72b811e73284c676c9cea2a8813e7168b022bc8cb626189d60a8a6ba71f42a32a39a7a703819a616413f0479cca8c4811e732808a132a8362e585b616f8eed047c11e0a89cad047dcc201d875a73b8c36047832a04f84de04e896a19b9cd611e8c82984943119bc11e0ca84de04e875a2c08af29ec808e29f89c904fc11e0ca866e728872273e80761d69cee04f83ee7369002123808250c8ff620d88d273584ba9ec48d3320aa4d19bc72273e80761d69cee047813e0fb866e730832a2349cda123943240191524008082245a5020f8896a13f9cd5234c11e0ca813e030875a73b853a2bc84de9b4813a8b9896a71f88d2194864673d9cd611ea719234ca76082466f047872273e80c201d8a8e023a54625a941e1d69cee30d811e736848e50c90062349152735a73612e866d400c5d23b785d92acc08e9ee48d31d69cee320847a047808e40191523fd883604f83ee2a39cdaa939ca2234893a25a84fd234cbfe319891617644ff30d847a) (ReplayFast.packedGroup 6 0x2b591d920bd1a642342bf0af833e0a18bb268183791c3c80e469a4251c0c04e4f78fe110dd0b65b9431b2ec96de6c78906313423f0c6975222484366c3823e65988622c7431b08f889210d831a5a196d20cf8f225d59dfe3aca3ea5d1a4965cb81e62be948d0c6cb36224823e10d870e1c0831a8ca8ace58e8212811909a428a29a661986a496431b1c09dfe68a882e3aca3ea0c6a8b235880ee2ed88aa4268fc68118212a28880a9084acf215886263e48ab8a69a2261a995aa47993d20bc84a21899151c0d8da0cfa4962bea35221087011c3da1e1c38f2265a963a61a886248082111c3da2a2b38f221c0996908fc89210d91f21c397526c3823e71488aa77fa24e4d89c4508fd63a8fa8c426a88fbe708882e0628b320418fb608f9b791c3d1f222484361c396d23c8975622a9dfe89397464d8cd6231092ba03b470f47c889210d85fe58ea3ea310821220b818a1aa9a1e3c89c2604193626df823f8eb81c61c3823d4d8c856811a43e98651f3224843647c97526f19b0e310a3ea70881061a7884a76e51f310d889247c92e38e28791093c106299824d47cda4a687a3ea310869e4d8810603b8bb60638a6a9b28f968b0837e3c89bc92b3c84a2199bc9224c4367009ade4b8992e47c88925c6833e2cda32a6d088862758acd224d71a64b82be6b79c06224a61e3f99986275a67547cd92e0cf9ade6e391f27018eb264b9dfe8fa831a6fd9bda39d81e6523c9469638a5e03b51f35c6992e3f78ff247c8e4a6289bf60f2a5e1507e32a1e452e34b884366b79c025c69dfe6fda38a8fa9b426f68c420e3c1da2ee8b369868a662518fae688a67a0e352e310d9ade700971a4b8a3ea58e9bda31081065078f9a66189d60be541f1ad9ab229a80ed4b8dc066b79b8e6828c422078e4a8fa9bda5c681063a9834a03b8ac60638a6a3f18fd241f91e23e787c23c185f6094443710da80a9199a3e0c6443710d92e250797526599c5221a8b1f9258b1ea5c541f10d9a4a4b88436507996a5239bca58e94b6084548f65a833e2138701507cf2210d52e310d85ea5079752714a3ea7088c422cc81064b89bc6523882e06286aa3ed9b7a9c09c46299973b0a08a413edc2c62178fb54b8cc425d4a3ea4b89c21507c4365079a495b1cfa2092541f10d8c428fa85ea3c89c26041941e5ce882e06286aa5b1870f3e5a2c21c356c708f82520718a5a29996c6712541f8fa84363c89c263109bca4b8c34a20580ee0a08bb623944375c69c0210da466a0292e20c6c31aa3f52e3a029b4222e93be8db8ba62be8b168fa83c22f29bda31081c603b8a5a041a61a063a85110ddc025c69c06392843664b92e26e3963a1ad8832507819a03b52e364ba3ea6f68ea65ef88823f88ff28b091f23c18d6203b8ae608486be3568de63778a5a29e8cb66fd92e231044378fa9bda5c68c421e484369c0a3ae0a29bf607186b606289d620c9fc281744378fa9bda5c68c420419b8e0d280ee2ed89d610d5a57076a0550dfc34a205837d694c82e0845a4f0f28cc1692cf225d54def37b90e1690e20a1755a37960a4f290e5a332989fa9547c18e2ed89e6aa5951d1fec7fa292511f207911d68bca6233d5a2b0cf834a64547fb2e78ba21fe5a272e78ee52b9c34aa664a3b0758946299a58d1edd8a235b81da28e43bf0dca27209442e70b9a5360ef47371b3a23a8f587b61cd8b823ab8ae61268a29629c34a6295a1f3c89b11682c84a21f9c05679da6a5d54f533d4a4fd653c85e2199ab961ac2be21883915cedb120a29aa5523db0e0a29aa1496d78e63e4fef062837117fceca35040ef3fb9c3e4969c3a6fa80ee6d88e5617f973a61aa4c22efa3ea29e9c0e2699c2d496cfee70f8f226fa45ff91385fd3fbcfee17fd94e17f9be93fbe44e5ce8eb24739b620b19bea68f9dfe8fa8c426bd9c2e3fb9c0d17fc5fe4969c3a2d3948b0e2a49517fd25a70e986a31085fe70f80ee6d88d5e3fa8f9e930a3ea2968a7a7039c2e075a59e1e199e5496cf2270f85ff17f9dfe6d8a32a70b8c4261aa80a6eb81d60cf9af621388161d7c69e1d745ff310885a0b4986a0e4925a70e8e4e77fa3ea70b85fe703525b523948a32452038aea04503bcc4203b994e68286ae1aa99e6084a3ea1df920258e9c0e70e973a4969bad03be44e5ce8f2270e8e662d3a4c261a82a629682828fa877e29e9c0e4ba99e604e836e70b86ae7589d6e2908dc6374807275f9d7a35980ed682da0a3c89c39682c86a9308a5a8fa877e29e9c0e6799c2e04281d6a78a8c9480e44e653886a61a833e3108f2270ea4c220a877e29e99e670b86ae48047e71f99a0a846858a7b65a0b16085867d047e77d9a13615fa1ed1dcc1721f9476f1db877217e59ff1d9876217e47d71f687d6559c1722ea53a79a193a6a0da9954e4cb520f182da0cd4a430419c6209440db0368b022ea8a4255945d398085d24e459db025aa5130bc3ea0f78715275cc2e27596555ece2e23bc56c72288d9e99752272d18326))))) (q (q (ReplayFast.packedGroup 6 0x928f968b082923fb431b822972653596920a486aa04283bd0c3c2128229a520c686d21b987be0c396e51efc29232246e72ec8a9e5cda4a25d382922c894dd1b4cbb253494da2c889060a4a25e92b91010c6d7425ba94d60c3c29240d40bf9308a7a2968b4e8fa864a2a782861b980be39982ee1df92ea0a9813a1658e122ab91363f68fca0c3831a0638b1d0c6d5de58095510c3c2860c38319165c03a6638e9e3368dca3b88b963e980363d3430f6e699b6041882a1ab830e75b9d660ef9d62356859675e86d2757431b58395e28e6955d02fc64a1ef82869308a7a8fa88da224818e02f831a44d8fda2c7431b0a1831a9799fb22799b4d02fc82a02f489323b8f3622495dd23bcb2a2ec95c244495b9236c2869308a7a2968b4e8fa8bb223688ee6c89b4a0d2881623948ef0b18f366e68bea6ea48db5718f3657847bf8fa87be1df88da31192225a09ba51efc2868fa87be23b818e2448fce2c7c82a0dc49130a189111efdbb63cd9b691b9c2869308a7a296a3ea2a78ebe58e835a69481ba08482a61b987be226a3ae1df813a9fc8b1e0669c6e7a0a1023c09e912c7cb1ea70818a0ef810604099d52c7d60e55783f20439d591efc21206e9a523af82862ec87be02f8b1e0dc9c6e3f38fd22ea912a43d89e2252caae94a8a191efcb2a0a187be59f818a1aa83be0419b491efcbbe571960e587877739589491b9ca9e0a9963a08481ba694835a3af82869308a7a00ea3ea2d387be5ed8e660bb889a1df9c6e1d092eaa5f813a9fc85fa1b280aa1dd86e64314df729a810a9b248db2369bb5322d0020dc4c47586960255b4b1f066a449244d98644a9df29799b5923bd5d622496191efc2862ec88ee5ed83723f3998644a9df21ef8c4d23bda3a6a088926a448eb2059a6d0c3c83e0c389720fc9fe5236d9ee8e69c151d0de762369e8102fcb2a0a18bbe2ec8a8291b82c677c8e5621788922c78fae3ec893e43288ea311891290091e28b0873ea9087420dea44237d80be32283460d08f06005914a35988ed5b2ce923bc40db8eb80da2c6567f3afa46e59f8e127f25687a56809259ec03e06c503720a82123fb86aa8b0909e29cc85e23847bf6da89066d6458f084a44e9308bb229c87be0a48fee3f3905e1638e125a18729163e44e3b88d2e084818a3fb8fd240d96ca1634a7329699020cfa0ae6dd8a7259e56cb8ac96870fc8786627568374d81027e7567f0a19df28df8fed20bc81620b567b6da90b66d655af084959352c8fe155ad5d69f19545547c33e42d54b79db8f993fbda523fb82114f7d5d63579545496c86621796c9426c33e2ca882a42648930b1a269192c89249692661928b523ac9dfe2f2a44e29693de0cfa7c64238fc652d8e76664a87e2108ee23848acd52dd5ae574a9e26dc53df4f79541496c82a19291fe2249dfe919a32a523a7c6496548f20a954263f995e6379952215869e07688e23e8a3d1522c9462979a2292254836ef89b26ec53df2ec991a6549dfe8fa834a0638ac665799423f489e624196b51efc33e357a2aa1ef53d72c8a94147fc3c647f525b6dc95d226c9b652c4cb126cb88566b2519f467869e1ab99a5467d5b21a595693c6cf1a1a786aa6854f1b56c868e564464b224864a3ac925a5c1834a3c691ce693973242d973d426d3d68df908d192cb2a3c688922eca32a426a3ea664919e210864a646994244499514d8e056920824d467cf1aa0288922a7880a205a3726468e12467a302520525b8ca8f19467d19e61a9ac946ae26e979509b3ac91ce3c6c8921e445d345885d12c7cbb2623a30a31346f788b86f52c4c84a2119abd2a4cf1a3c58b16aa8489339788921e1a44e3aca52e4268782a3e8a922c4a4c237191a92a4c02601083e60f78eb294b8b1e2a45203298951d47cc0827f881b12a4cdc22a451db06c85d946ac3e60f7802601091aa3568ede06fa6020c351ab0f9913220e8ad544cc3e60f7a0ce43e830d426c8923aca52e365803a3628b5e397909a44c91a71e0803a2d78e5e3378e928daa0522a58c521bb509b2248eb294b8d9600e87862d78e5e42691338d88e9d426ceb294ba35a365803a3368e9236c8dc281487ca1f78d7a10191a135ec5d667685dd314c0320b5a5852b5c5d6a2385dd2a4c1b243e8a91224cb4e5228b4e35e8c522b5882a3aca52e362a35a2a782a677f8b4e397a9e6925878a3848e9222491320a4909944cddfe00e883e324a3ea1b1803600981329a3509b72d9fc60eb83b22c69f72426896629fa00608a82267fb84de759509b006802e03381b2759821679f48932ec94c622494c92b5ceb294b8d6277f8e5e93f8ad60f29a752b5d67a5a08ad659f4c532d38c5235ecd3a9254c533148eb294b8d9a3589dfe2d3a9e63848aae91b91363f68fca6c99aae56e92ba6c84c532d38e5e93fa4952c7cdca9304adb0d290b5224c29222446a31a888e12b5c2928074acf0cf908e35e91a922acc5238c8ee120bc34a211882d224c6ce88791324158ada) (ReplayFast.packedGroup 6 0x9308a7a8fa88aa20a87c62148ea60df8fc641f89a667996ed269c34a88e97ce6d447c72ef97026ca9b9e1f19bb922adb7e5d59bca70982c6521837d0a2e236310a4c2296a44e2d3835a3af88a20a2958e08486aa06289ea39982ee9c0877e22aa3ea16581ba14a836e04e8e2626994a63c09d3d27acc420a2821206286aa2288ebe0d6a2369308a5a913a3ea29e81ba14a89a621796ee5ce9b51269dc967c58baa1b08dd205ca7f2158452b5d59c2614a8a410dac69e0da49978fa93122d38e5e34e89163aca9e64978e2a8d3470f5d59bca1c399f923cdf4a3c09f351f1ce5626947033e7882a1c043430f1a4a9061c28204193aa2cc8106526949670d89460be91923eb8fb23ee8b860d18342688a2c28a091460dc899226581ce0618c327f647bf0638aa1036c35a03647439be88f691e8e368ed99965ac470f0d28919036ce6603645c7a6785c51c0d0a623846a375c8805192c19a2dd45c791e8e362a3835a3af8ee234299950edc846171436b212870d095ca4e00e414f3348de902fcebe80d4017053801602f864a1ec8a5a29e820e0da8436232825624486a21c0818e0edaa06699a8b66c188de26c43b702f8016053864a1ec8a7a083836a232825610d86a21c083b6637470324499526be9c32a81869e35b9f9a3719fad1a8d54256c95ee58996323a98701095c64a02f96424d3818e095436b05380be1ec8a7a296801658e82123c6a06209589120da86a20cf86e7a81a8b51a8c0be58e814e1ec8212818836a0958a7a005858f63799520edc3a6657436b8fa80be0539542585951e5894257053864a02f87b2296801665b96425629b15053c14e095a44e02fa3ea0da97065cc8ada5cf436b02f82860da858e04183b620591266ec458f0a180be0058cda2ec9ba26bb869e23a43b70a180be04186d274d9bb10dacb2a02f8bb258595ee4449625095e44e02f864a59080166c5869e0539bce21288169f09759053e44e053801602f963a8fa9a520848f1a06ea06209597321ef973d095d63a6948ebe2ec8a9e0a183723f3a2c244a909e2ab8c4e38489023b882a64bc8dba2c79e91053c01602f864a5909b164d3869e053975a0f1908a0ed8cc22968a7a07198a9053c0be19296424d3818e0a1963a8fa9a523229c29005c0be163814e10d8bb22a080168fa87b229e82560da88163a986a22b18fc62fa90b670646a3005836a205825605387b229e8a5a02f858e1b984366549c32a788fc6423436b095814e1ec8a7a296a3ea16380be6469ba26ec9bbe52081d625193ad095c14e1ec8a7a8fa801602f858e10d961649a927257b963258995423a98255005c0be163814e0058b521929bce65b96424d3881626c9c4e29e8bc9053e44e005c6a216380be8fa801653897065cc973e063834a964401720a829216385ea02f8bb22ca87420d28ea62148fca8d09fb20daa6ce74d88ea3f18aea0b082ba23c8e1e385806641f91e21f187c23c18d02053914a3d0801635a902e27a850642d86aa585474357b93866e846a316380be1929bce5d696424d3918231142572058bb22a08bea0958fc62b9458f02f8f960a4882a1d08b528128ebe58ea3ea2f282122968a7a818858e0dc833e21aa7c63f1a2c22b3a29a4278e120e586a23b881c634b8db6374917ea2995d24829b711d0c29202f8a9e0a9963a08487420f281ba8189e691d0d63a0848a9e0a9829202f88a206ea0621d090031b0879d163d94216399513e5c0be1928f96812996e0cf934e590818e20aa59226c9c2a8969c4d3e5c0be192975a0a1909a65b96424d3818e3e5828a6944f973228c453d3cb22297910d3cdc6aa4c84e5b356a51e1b1a691336c8662149ac9311e3ea70a4beb2eea54d2ddc3728b0909e8114b1f3c088e12aec85e21a98fd244c86621a98dd1b9c85221a991910dc33e0d2991902fc0be1b98b5e10d89120cf886a0a4882a9f18ace4238e123f18782663a29a68883920ada3ea9308a7a00e85963968aba2c790b65709e3e6d34b1f6c895c690e9b5d2aee3ea3af963a3b882122afa6c25008c8a50249131e0a3ea20a8292244963a2ae834a2dd98f242d98ed2aed52a64386d2642491320a829208488ee40d8aba63c8c8a63b48ef54d9532163c19a32244371b980be19287821638bb2982878655a843623ba7c666b82921ab88e910dd91e640843662748ef9f19b31236db326ed92de57c458f3af87821e1963a55a9a52a70858d224cdca37587a920bce623968d4d1b9d06a02fe44e02f46d30638c890efc3be6cc884a6b044371ab882d0efc8562119acd0c6c5867a9430f1b1821102fc64a2ec8a822d3a3ea9308a7a02f830e0c68e660bb882a1658e120ef843606386e62ef82920dc8c8a3f196fa524972910dd4ca2b694d10efd6fe59297250c6e4c229ea3ea0c683be063882a1b984360a48b7632296f910dd6de0d284350efd4e65318b76532431b5d096fe2dd96e90c3e4c229e8a5a8fa963a6948212822830e8eb877e071831a1b486aa)) (q (ReplayFast.packedGroup 3 0x9138c420a2852a036a3ea1df80ee0db8bb606388aa0df8fd23e7a6ca1a786ae66840db14a82ee0a28c422d38ebe036963a1df80ee06e86caa70818e720452b0a28c42913a4c214a8a7a1f180ee00ea5323248d6252892ba4fc452b0a28c429308a5a913962e58ea3ea29e80ee084818e1aa852a16b96d20c0974516bd94e0849a52310828240d864a6ae428b310a4c2296a44e2d3a2360a2a3ea29e80ee2ed818e1f18e660bb877e22b882a165836e04ea97e38c8e26529870e22a885274a9e0271981ba16b85c217e867522ad7026e799ba51986ae29047c731080ee0638bb6) (ReplayFast.packedGroup 1 0xdbe6fa38da4c239982ee89e891626690c10a2e47a913931217140db9308a5a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14315832778760),(4,7499696068109),(5,16128442909),(14,105667),(17,1118157802722487996950),(19,10068167992557082),(21,55399466),(23,4061839243801),(26,32126883471),(30,22280832846357),(31,2960444330364965),(39,22188203657),(47,33476153531),(49,22588232324),(54,8775498541859357),(55,4439649310553493671),(56,32124522121),(57,6977933679333511),(59,55617612),(61,1356446416869584292819982),(62,4088545417140809),(71,31854512684),(72,19257708261908),(73,1025689331325168799241),(74,13837221043335),(78,26887663753),(79,5480285985354817551),(83,17143154188464),(85,40704644),(88,11978838711942),(92,54105771),(95,16040144767620),(97,314935443284410915259438871057),(105,15902437633689),(106,22188200582),(107,3898512425235590278),(109,14179611254413),(110,88205),(112,17208107947659),(128,11979644804746),(131,27694546063),(132,88108),(143,17070924277789),(147,4902700982944932366),(149,14320815146638),(151,2002452160196910598),(153,32529540757),(155,12252775786643),(158,1118156606040701152273),(162,33476146847),(168,5480285985354817037),(169,55652501),(170,28509047433),(172,19246962976785),(175,5849216727577),(183,8670227166728839),(185,1792763079285815454852),(186,6836922120737924),(188,32670840503),(190,37587527688),(191,10033596720490504),(192,2290613473953724945),(193,572496795310984970644500),(194,17555327115938),(195,46486060),(198,3392346054689053221),(203,16933228987033),(208,55918233),(212,917783998326738939353737),(215,12875144177811),(218,1659615707823092241),(219,33476144799),(220,19524392069132),(221,9998206727893516),(223,9998692604721676),(224,4263158238950412),(225,5118802502559740948),(227,2182526808958448145),(228,19662099986966),(229,19662099985422),(230,850138490570293909512),(231,10066995192540174),(233,2290613476235426321),(237,5594319636823554585),(238,25543128217),(239,4582214044948660799),(244,20217631100425),(254,20075359784997),(257,30646816933),(258,55413413),(259,26887668361),(260,221969),(261,15691170269828),(262,30645766788),(263,30646815364),(265,16309915047562),(266,3500820990655270020),(267,16861283309733),(268,10351220965264902),(269,8738527338576411),(270,6556823552086183),(272,4185544952321740935),(274,8140465103265430),(277,8139638313653380),(278,12530342776454),(279,15829952975015),(280,15828877659782),(281,16034633436815),(282,156453),(294,1913118077396995599),(318,32805062809),(319,24753123380773),(320,5851509436936),(321,10492233332577802),(322,14872047855753),(323,10492234943714826),(324,25144677932),(328,300158026447919965649783047310),(329,12805221734053),(331,8812201611188395),(332,16105367230090),(333,16105367754378),(338,8316454742086796),(343,8316454741559341),(344,4258094783294110765),(347,3068227619003849228),(355,600601621741813265121950225),(357,4494257380993113238),(359,31856088719),(360,15833709498007),(362,12804953034383),(364,31855302285),(365,2143214871364120891942),(367,22014006164540),(370,8316454742083724),(372,1097326194495734506657928),(380,1007260601101019797544),(382,4439156316495236758),(383,66942623),(388,23802236973),(390,1173121464749014554),(395,5444222691562503697),(400,66974383),(402,711372768301492222484),(411,6626779710703756),(412,30916562575),(417,22591902253),(424,2310263234754228335762),(428,51728549),(429,45121580),(436,1533938094539286545),(438,28505897092),(439,55917720),(440,8670227165945479),(441,307508029980471535750332555788),(443,25012299410),(444,32529542323),(445,8527699220709006),(446,12942928595084),(448,18769157578781),(449,4475041001636931614),(450,54608025),(453,16792832002196),(454,1425851497599221265),(460,13147877744262),(461,55597364285749763201317513675496509469),(462,32944507524),(464,8777292520182434),(465,1173121464749014557),(470,32004692529),(471,600638189399456621070),(474,13766482530950),(475,3898512979292679847),(476,14458789131947),(477,600609128347568780884505),(485,3091958432413905595406),(490,16243075664012),(491,1425428596998037023),(492,106654),(493,2291985805262741009),(494,32935873173),(495,1389681271460079633),(500,4168341099096118404),(501,14458788607659),(505,4259573763872444461),(507,14458251208363),(508,13081982624938),(509,923799119578130554884),(510,2198916836458438424242),(523,8777914221419170),(525,199463),(542,12806295993407),(548,16039738951820),(564,1127235792521281681945),(566,1201199916905979315764765),(569,849867391540517939217),(570,1659615915597117972),(571,945932122693784139212816),(572,4294124814039021580),(580,4473703785849455167),(581,33484819157),(582,1659438546595361297),(583,22276404709925),(584,18769157584944),(585,28641145477),(587,30657319109),(588,28506688149),(589,30654171780),(590,15696547383940),(591,221977),(594,421703521542958395964062446092),(598,8671258779164310),(599,2198916836179791387780),(601,15833181032070),(603,25278106244),(604,25278107813),(605,32928516757),(606,1172757472211851555857),(613,17556942700184),(615,8671395410446998),(618,31327619716),(620,2784864855931409),(622,8741766837915785),(625,61190793),(627,4185544539602240153),(628,15970888681608),(629,28494037013),(631,6836922121784452),(638,31461054090),(640,3848347209169083053069),(641,61961901),(649,11759150178276422),(650,11757088458443790),(651,11759150178276366),(652,1984368424414622225),(653,572496795663035803669000),(654,2356472129819516875793),(656,1443723641816621580),(657,62756495),(660,55937172),(667,8597929985131161),(668,11267735181880880),(669,8671257971475097),(676,17555460275854),(681,2183831177381321289),(682,215881),(683,23380213643801),(684,31865277065),(686,4473985260826165823),(687,16661983364258),(688,29046966420),(689,9997661133616145),(690,32805062804),(693,4421844089565435048),(695,2290613471667301393),(697,19526681647645),(699,29764273862704),(707,8706511870202504),(708,4474127653890196031),(720,2572586229965324),(725,12806283623967),(728,29046965912),(731,31322889383),(732,674479280154067872785),(734,16035440316038),(735,1018473647945519507741355025),(738,31721578089),(739,7786519121491432474),(740,28640880777),(742,2273118461402975921302),(755,54366880),(759,25166253169710),(760,156431),(761,13689750181400079),(762,7444245411029359130),(766,1948551218563944980),(774,17212674248857),(777,1163698193431330440438937),(778,39922315),(779,32798492308),(782,51726893),(783,1425851493430864913),(784,55617552),(787,11969020128410137),(788,2273100447006618366611),(802,1533938094539286540),(804,34290893986),(810,15903245291158),(816,103072),(818,567737355584182770225186),(825,33605645470),(829,3811454284453059009050),(835,31863707274),(837,8812545216951434),(838,32132142730),(841,27291900075),(847,25028816327212),(848,34291152543),(849,4293877703509627534),(851,8530935482505890),(855,19662508932637),(862,4259608949863830696),(872,33476147362),(873,14538715573272081),(891,22620525571080),(892,3241986687253017),(893,4902630614204955153),(896,19526677969434),(897,674479280154202090513),(898,4512130076983253666),(899,4602518591441034914),(904,1173121463805032974),(910,10281058110280196),(916,739295614446381840913),(918,6627467174695588),(923,3030318835227676652040),(924,19251265810961),(927,4476278238667701942),(929,3092013497195602152516),(944,17556413734078),(945,524607676662008246438916),(948,8847113526539938),(955,14179610992262),(961,13449173917031486),(962,3753621669412905005),(966,8737704583922225),(967,7328126363509257),(970,23029765142576),(971,32928516749),(972,7081983121665035268),(973,25115779601),(974,7154040715702963204),(975,16177315796634),(976,7298155903778819076),(977,11980181675654),(978,19661164658193),(979,2996110820121608),(980,34274629791),(981,12944407090330),(984,203529),(985,207625),(986,5857215542374697988),(987,14871638397095),(988,201485),(989,5279768801946375172),(990,23795670665),(991,16452051345033),(992,199439),(995,207631),(999,217873),(1000,164625),(1001,17279518606498),(1002,7588219999861902358),(1005,1172955806864139891208),(1007,23098318353),(1008,14818128023269896),(1013,3958486748523880528401),(1014,221981),(1015,19661701529113),(1019,10004190154991633),(1020,221983),(1022,201509),(1023,203557),(1024,33332485784),(1026,1533938094539289620),(1028,203559),(1031,2995972840897050),(1032,6838640511356036),(1033,64326293),(1038,217903),(1042,4185966812435077645),(1044,23130348164),(1046,213813),(1047,215861),(1048,2092911319219188756),(1049,2092772303349762068),(1050,65354904),(1051,8735306824214),(1052,22279223282185),(1053,16255839775),(1054,16243075667108),(1055,211771),(1056,25682068111),(1057,23029764341262),(1058,54607513),(1059,19527755643418),(1060,26757124263),(1061,7444245549811274778),(1067,222017),(1068,11084387859484),(1070,739295614650253845006),(1071,16933632445590),(1072,32809003720),(1074,7786378383466204182),(1075,7516303143849202714),(1078,25550470809),(1079,44164196360),(1081,213837),(1083,215929),(1085,217933),(1086,8315629300946989),(1094,4511882411451966618),(1095,4474745374128665),(1097,2995972831717384),(1098,215893),(1100,8315629570442781),(1102,7444104811786046486),(1103,739295614652540271121),(1104,295536007888346133676176406),(1105,11757088458445326),(1106,276136600307031751799606276),(1107,199535),(1108,208745),(1109,208751),(1110,201581),(1111,605380804738976608546262148),(1112,8174891275718697),(1113,5378642594998538279),(1114,12885122301066798),(1115,8736113192479),(1116,32528492167),(1120,1533938094405071377),(1121,17208100072077),(1122,4087236378506265),(1123,5849485163033),(1124,1659437721558722568),(1125,8326480936477),(1126,109257),(1127,8737704047051313),(1128,8316454742086820),(1129,2356453668418702886041),(1130,28667450528276),(1131,26883467913),(1132,3697732239499279),(1133,7568867561991580686),(1134,17075374246100),(1136,8949360850973326),(1137,1016519721563463126084),(1139,34291150495),(1140,6626366312178221),(1141,6556823548625471),(1142,4257602409054934148),(1143,4476813809827357),(1144,211839),(1145,31328407749),(1147,66953411),(1148,26887658121),(1151,34274623129),(1152,3805351367162385),(1153,31332584085),(1154,1443935918967503377),(1157,31319214733),(1160,5851509436945),(1161,28640883337),(1162,64309897),(1164,9291426235685385),(1166,19662099986958),(1171,4474127651742712383),(1172,7259952758678031),(1173,51213983),(1174,3284753071892364824),(1175,28640888472),(1176,4087236379032089),(1177,17067426218557),(1181,10071468406488602),(1185,17488084238876),(1188,2002345645007969798),(1189,8388060437628574),(1190,739295473363953922577),(1191,8987709010697890),(1192,17552106155673),(1193,7047958288994948),(1198,1984368701574232593),(1199,5916926727878906376),(1200,711372768301622244364),(1201,13449173914909751),(1202,8386755707097615),(1203,127695),(1205,127683),(1207,1389399799974607377),(1208,34290613912),(1216,2001149307240846345),(1218,16999395187870),(1220,55936664),(1224,95788),(1230,8812473942105246),(1231,34123061313),(1232,378519354702446636839441),(1233,29046954149),(1235,34156379212),(1240,1984368424408850958),(1242,970295055908645915140),(1244,8316453934667821),(1245,13754785077769),(1251,23380213668425),(1252,21380802696),(1253,8777913827689634),(1255,2003299476452690441),(1256,5438644695569),(1257,14872047866021),(1260,9856644067895313),(1261,2183901960995908116),(1262,19251265810964),(1263,34291146399),(1264,12885122300280366),(1265,8315216172442157),(1266,8178677569393288),(1267,1443936741721647121),(1268,8846973406643362),(1269,1533938090377750545),(1270,1172956300338697876497),(1271,2642466474192200284688),(1273,524902932689793821971462),(1275,524930602805904386298886),(1277,10387031881980974),(1279,4758337853920645636),(1281,4902736166918568465),(1283,21513970820),(1285,8316454204688524),(1286,3898510775968148617),(1287,34290628248),(1290,62236337),(1292,2291601656901175169174),(1293,3176526769737195565),(1294,20218437193225),(1295,1660319461567640072),(1301,28633549465),(1307,1173570164624385675838),(1308,997550031683802380826),(1309,55658133),(1310,4168023892815326354),(1311,33610372250),(1312,1173050257295642472495633),(1314,28391767314958),(1315,1173050187144747366497309),(1319,16848105272861),(1321,16662251265698),(1322,4902736579503858184),(1324,14677183296715290),(1325,4921596025857937928),(1326,63810236),(1328,2292126543291641391),(1340,8323386325529),(1348,8423386415454379),(1359,3176173276195987983),(1362,13245351814817880),(1369,17208108996250),(1372,16105367230093),(1373,2784860963086856),(1374,1876493624525753369),(1375,25146768911),(1376,10915272582786585),(1377,8316456084264586),(1380,10103214925167130),(1381,28100884145),(1386,12944271300237),(1387,10109744891312666),(1395,8812407772764331),(1402,8988125892796066),(1412,1792492722570684866180),(1416,65383065),(1422,95917),(1423,739295614444095414798),(1436,2630843592911802869774),(1438,38607492),(1441,28494080653),(1442,31998186126),(1445,33619815100),(1448,62496963),(1449,1736990112672209195556),(1450,6556824222386820),(1451,121388),(1452,17143155482793),(1453,7659361836674353164),(1454,7472854150175772),(1455,27694538381),(1456,2887238926039522824),(1457,11299687445568524),(1458,33482199740),(1486,1443723642354803212),(1496,15829280312975),(1507,19253279078937),(1516,4493904851952564386),(1517,17471670336013),(1518,1811173830293925683245),(1520,7424717049151896081),(1522,1201772199447928387942929),(1523,1659897249102574097),(1524,2347211327046735132701),(1577,9998691795745297),(1579,2346453594199646020111),(1580,16309646347919),(1581,17281662946454),(1582,1389292250501490705),(1583,28639844517),(1584,2143215223620707049517),(1585,16386434642598),(1621,17471690283073),(1628,1737170467761924885000),(1629,261619953289292855430646852),(1630,66944175),(1631,34291184318),(1632,970258039749507813892),(1633,215833),(1634,33482721968),(1635,33484295896),(1636,66944183),(1639,151333),(1654,31316855437),(1663,7614283162676903),(1664,9997661133613073),(1667,11301753341121550),(1668,72387552851818996855695739462159),(1670,1173121465285885465),(1672,211791),(1673,64067260),(1675,3811454284452924240913),(1676,1921889121002621248014),(1677,2290613477312314897),(1679,66936479),(1680,4258024828081085060),(1681,850138279326084241416),(1683,52771992),(1684,23102519837),(1685,11759150042471953),(1687,17213218728124),(1688,19661701529105),(1689,1443442098927313420),(1690,21594976841245),(1693,65376928),(1721,4581787969412429343),(1776,8951011707747871),(1833,4439754863674731657),(1868,30654171789),(1876,16104159270543),(1877,10071464107324430),(1884,32931145362),(1891,10071464107324433),(1894,8634627664190084),(1895,61962395),(1901,4902736166918562316),(1903,60132028),(1908,5065711213933793800),(1912,24754742676520),(1919,130767),(1931,31319215759),(1933,20493313791503),(1936,7614145051569800),(1937,14820738287300118),(1939,3176173414194881038),(1944,1921636923615767436297),(1954,605380804738976745985215620),(1983,3753621256284446765),(2011,1959107502054228369932),(2029,11686650724760081),(2036,37031556),(2037,26883463817),(2040,26887657097),(2045,4127067478024),(2051,28395928590921),(2055,3876132708717076),(2065,11263474168257053),(2066,25144671897),(2067,15240337119517708),(2068,4602449325162325154),(2070,1163698193149439382459524),(2071,4902700979855825932),(2072,33317476877),(2082,20412903437),(2086,12943195455636),(2087,12185803234954),(2090,31862131337),(2091,739295191544033458705),(2092,72237),(2102,64072388),(2114,32944513688),(2140,4258096022131628091),(2177,10280714513697284),(2178,44898948),(2179,23124581002),(2180,16172475043465),(2181,33609554571),(2182,19670830431773),(2188,6597182546201040399),(2193,17556680574114),(2195,34288008379),(2196,16383207117454),(2198,106185),(2199,5984022775561750540),(2201,174877),(2203,213845),(2205,17271987721866),(2206,33073499286),(2207,5316783586016496644),(2208,217929),(2211,30654171797),(2212,17075369240229),(2213,33614573781),(2214,211743),(2217,8988883288425634),(2218,147229),(2219,11759150178277958),(2221,8988883019990178),(2224,213789),(2226,32932193938),(2227,23801450149),(2228,203589),(2229,2310065781364269589642),(2231,199467),(2232,8777776389260450),(2234,52529829),(2235,2001325298223685642),(2237,215863),(2238,8326482247197),(2239,127648),(2241,10106032023692310),(2243,7983829627414),(2246,3283766948358286364),(2248,19662509981206),(2249,31192879752),(2250,66942647),(2251,7982875949593),(2253,739258985998369956360),(2254,66972879),(2256,3243017472586262),(2257,56704665),(2262,66974398),(2263,51730597),(2268,66971836),(2269,12803062398519),(2270,66972910),(2272,8142461598002838),(2273,9998692604721684),(2274,66940575),(2276,32805857988),(2277,12599194104974),(2279,32805857940),(2280,34289608370),(2281,5066204208534424598),(2283,25146769038),(2285,125163),(2287,2162420404225456293018),(2288,19662106279450),(2289,11548799724179985),(2291,19251257945105),(2292,4902701257823887886),(2294,45665790493),(2295,217935),(2297,106697),(2298,201),(2299,32805040788),(2300,8989020060222626),(2301,7444104398663094806),(2302,4602483407068946082),(2303,82073),(2304,211767),(2307,109264),(2309,4511919250467030178),(2310,1968078747563299769476),(2311,9997656972077073),(2313,19528694905369),(2314,13081841052814),(2315,4294124475286114958),(2317,17557085597884),(2323,81561),(2325,12942929381004),(2326,27777595396652),(2327,66968766),(2329,66942639),(2330,14820737883589654),(2331,7982882241049),(2333,10281058111080964),(2334,65383060),(2336,171793),(2337,7982875423254),(2340,5912387943879447048),(2341,56704152),(2343,32935873156),(2346,109216),(2349,1173570162493812407343),(2350,19657938711054),(2351,106695),(2352,127696),(2353,23123008132),(2354,28506688137),(2355,19253279076872),(2357,5911824443227778568),(2360,5280543270716836868),(2363,31595798214),(2364,171807),(2368,13764333998724),(2369,2254342664064041237004),(2371,5987717959399545356),(2372,29046901269),(2375,65632429),(2376,3085761198471752987665),(2377,55675557),(2379,34291184366),(2380,66974446),(2383,11759150178277961),(2384,8986886527348377),(2386,28506688141),(2388,11689678545656332),(2389,31862131332),(2390,32939020485),(2392,15833181032079),(2395,1425851704161353233),(2397,3536461239548154380),(2398,1071499419523797518348),(2399,14177456166021),(2400,11757019470249489),(2404,2995972832769036),(2405,13237654558650423),(2407,4902736169602916878),(2409,15973575925449),(2410,159513),(2411,16103756617357),(2413,31192866991),(2415,23128775306),(2417,13764332950150),(2418,4474264337791513),(2419,28398203977245),(2420,31736291439),(2421,2092913248061106184),(2423,8735306824217),(2424,106144),(2425,23376050819604),(2426,19253279076884),(2427,62212749),(2429,16042699105430),(2430,11970669802986004),(2432,6626779440683053),(2433,12942929381516),(2434,8949636802314815),(2439,19662099986969),(2440,17479206497820),(2442,13081982624922),(2443,13081846046381),(2445,11759150178277902),(2446,185097),(2449,14179603651206),(2451,29046938245),(2452,17552105896098),(2454,13975596903566),(2455,8388202041261710),(2456,44911245),(2457,4902630611648519176),(2458,1755616222758085615121),(2460,16796599267474),(2461,19257700396052),(2463,2649236575264828042257),(2464,17552105897122),(2465,29046950533),(2469,37558916),(2470,51715725),(2471,1568795786521443794425865),(2473,65653461),(2477,4087445900523037),(2480,12514204334605),(2481,1921854294323869284397),(2482,4902736442195976712),(2483,7983292773917),(2485,8949346196026908),(2486,4185967232828887085),(2487,4185967233640484909),(2489,66967740),(2490,8316454739974189),(2492,31328406153),(2493,31058927306),(2494,65383108),(2495,37558921),(2499,32123213455),(2500,28103232137),(2501,10280714513697293),(2503,10280714513697289),(2504,16103487917711),(2505,14177456166025),(2507,10351839440555526),(2508,20218434833935),(2509,12674015933009960),(2512,4582212389222514231),(2513,10351839440555529),(2514,8986678219333282),(2515,17133067337782),(2517,16035036089990),(2518,12530342776457),(2519,15828877659785),(2520,7259946441260559),(2521,4582205921134403103),(2522,12530342776463),(2526,4582212389222776336),(2527,8385998717784711),(2529,8212343651896452),(2531,15691170269833),(2532,31317904009),(2534,16036111405223),(2537,16034767653517),(2538,12805221734029),(2539,33615607985),(2540,11567326368388),(2541,8531072653024930),(2542,31865277060),(2543,15973977514151),(2547,2180937797416389270180),(2553,66972847),(2554,3898583485611839620),(2555,7083486392946823),(2557,11547631627283976),(2558,17074032578728),(2560,17479206497856),(2562,66940591),(2563,10103422970268686),(2565,14658763566213),(2567,13766487773828),(2568,13767695733380),(2569,17549554179746),(2571,28388538203665),(2572,10844766127542804),(2573,32927468164),(2576,16311526185131),(2577,34288008375),(2579,11565310743172),(2581,6019629290723229201),(2582,16311525660298),(2583,27295046827),(2584,8036908886493833),(2585,14872047855748),(2586,28640880772),(2587,7614279934628007),(2588,31854774933),(2589,30645766805),(2590,28506688188),(2591,17557085608657),(2592,11978432910473),(2594,3898511325723962502),(2596,9857681307480598),(2599,4151348357353265826),(2600,66943149),(2602,30792592020),(2604,34291178679),(2605,738988346639628114956),(2606,17557083483823),(2607,28640880781),(2608,55872021),(2609,1984404021099373068),(2610,14501465305652232),(2611,4902630614198654984),(2612,27835861128),(2613,64072340),(2614,11757019469455886),(2616,5984022706571452940),(2618,2309561130816163886218),(2619,1425851497592925201),(2621,109263),(2622,8989227818249374),(2623,17556532980894),(2624,31865278661),(2625,8386755707097742),(2628,6133634352569372),(2629,34291150511),(2630,2356471999337510821526),(2631,22967089928777),(2632,29046938250),(2633,6415521649802780),(2634,3718015485207669788),(2635,3826314219851389468),(2638,9997661137811994),(2643,131468738035029541409318769670),(2647,5911824375046506504),(2648,9997661808900634),(2649,25550747299),(2650,8951415958417941),(2653,62225082),(2655,16930540701334),(2656,19662508932622),(2657,8949346196012572),(2659,188199),(2660,4294124475286114831),(2661,32805046932),(2664,7260772958763549),(2665,19661164658205),(2667,2356471851229557571088),(2668,23380884757065),(2671,4295567516517883534),(2672,11842315641361),(2673,16386419937901),(2674,19662509981198),(2675,17075373451475),(2677,4902735617156455436),(2679,8953906156134070),(2680,14536653850295825),(2683,4474619265758016009),(2684,29763594102796),(2685,34291184303),(2686,3284747084705054224),(2688,4473986359383850527),(2689,4474830784305046031),(2692,4309706535677499977),(2695,3391923838998821388),(2696,1984368699292531217),(2697,31854512772),(2701,3241230900935193),(2702,2236315609435543001762),(2703,17273598859435),(2707,10351221367918095),(2710,66974415),(2711,17273598334602),(2712,8326480935436),(2714,12184992418948),(2715,9293627406424585),(2721,16105367754383),(2722,12803069782666),(2724,32935873165),(2725,7442766773364734481),(2730,3746602165178009931815)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32342,get4 s32342 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32342 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9db2e6d99b561b9834a2ed83c65f396f11d1e40ea3d81fa296a4aa036962657b8bb68fa80da585807e57487460f18df25384747036807e574a3ea55087be0b48d5e45b95b23f9964222aa7e50e9c3a60d280da01f81fa2c4a40e2968b3a1d1858e2b1869e3f39aee5b5998639c474770c9c125cf929a6be43a7036807e07e8b129038a5a2ce9bb26b2869e163425322e87c507ee40e296a4aa2ce807e03681fa0e982520f1a8f6244963a5f282122ae86aa16380da654920a70c46e76d998fe26c9b710e9c1fa9038a5a92a80da1b995b2590a3eaa3d96261ef83c60e946e7036807e094a04a574954258e833e35795ae58941fb244a40e296807e03681fa919843e47fa8f658e82123c6818a1d1833ea8086e51d1e40e2968b3a01f80da6379952269858f2ed818e31188e110fceca92a8d420f241fb01f80da07e825247f95d21d1963a3c64253036807e1e441fb229a24e36a803a49ba74907cc106299825101fc016036807e163a80a71481f20e2833e21a8c4203b87b20638a5a29e9c4626c81d6237a8b507cc016036807e08f8b521c18bd101fc58e10f88ae0bb8b3a2a389968fa807e0d6a3ae07c81fa3af8baa05c89fa2018c02170c9661d48b1901fcb3a2f28a5a8fa80da163843e0d088ae265a80a0bb891201f973e6ec9c425899c32704834a21481060a091920be8b6a3eb8fb26619a228b090a2451837208688e101fc9962448b3a2f28a5a8fa80da0058bb6351807e5d6818670a407f0638bb64978912296899600e8b3a2a380da2ef807e5c197325d2834a3a988520df89e69418fc638f8e2e41f9a22425a7b61f085ae7249d0213c81c69939d9a170867d01fc18e26580da01f833a0d283c22b99bbd01fc18e2ed89122ce80da0058ac63f38fd241790f6336a5068978e122408ac209c8c2aa48891a464872a041807e6e899de1aa88521b09f15336c0da33688e67064d472ed80da57b964258c94e2585834a3a9a4262cc8fc68d08d3b2b88be92b9dba207185ae2b6e482817499707f8d9e29ea65d10fc58ea02843e22589962b689122ce8bca29e8a5a03697ca21a963a06e82124d1a0621aaa0ae7b49f160fc86c267c4adb0cf858e2258b3a2f28a7a00ea80a036962649b964258c8bb621a891258e8ebe0bc81ba084a6a6818a93a9ed9c923f19f563be8be9265c43e2ce8bca29e803a8faa4aa0f28a5a16380da654937e550882a6508996657818e9418e2e38f963a3cda7b606e82124d1963e071a906626810a0fc832a745443f2ce8bca29ea3ea163a80a92a83ca29680da10d89122a88d022138ada5f2843e7049c32075a9e23e4877a96799e910fcea6213858e03689b22b19c1a3f18fd28a6907e4788f9ea72a3221f081c62ba84f23c18d6210f8df667c86c2351443f1a286ae19e843e67c4adb2ce8bca29e803a8fa858ea0282e22a380da589926e59096322ed8ea62b68fc62b9837a08482723568d0ba35a8aa38b877a50caa39340d9524de9382550996e650995e2ed8ac62ef8ea62798fc63f49a2e4259a2243d8d6a3598a862a285ae6849fb5311d09e42aa2c23f5a5120dc435f0a5835d2a8cc4657b47bf036954258596320cf8946079804e279a80d163c0da005858e08f9b0e8fa8b522f28bd27088a5a29e870603b8c42711aa061a790b9163c58e1b787be036a38a20a9c4203687be8e29b16163975a2cea38a0a080da8fa8bca70a9642296869e2a847bf16383a7036a3eaa3d87be3368d020e982825384d030a096d5336c2825d247bf244a8f68fa80da1ef962658c95b25858bb635ba91e441a2c20dca386066932257b491303689111efcb3a2f28a5aa3da3ea0368cda5b59afa1ef9aed336c0da1a783a65d29c1a70c8aa3041a3350e9c69e03683a635b81da5cf9362704458f163882a0368cda9138a5223d8b3a8faa8f6a1980262a897d1163c0da1638913499963a694458f036a44e2448ef68faa8f6163963256c877a55081e64678e21336cb3a0c88bd1163c0da5f28912163833ea81923a3f88fea8b0a3de2b19afa7048b7670c458f036858d311d4826464b7735b9a552c7c272a194adb8a68bea2b8a321256ce7a256485b993a68617647470369542216874516bc9e616b4acf3588de52a8ce768de8d8a35f8eb28caa65227ae976905430b0c28dd247b49a7215886263f499b20e8211216d5d22169541265d95e251994122ace4679147c7383a3f91c0c8ba9d240db00580da41a962241a87821c0470f3e9a51d1c0c70e1c0882a310833e03b897a26c92ce6db47031c3906a63e87021e198951c0c85e31080ee1aba3ea64f870237d470f31080ee20a870e65a87c677f8eb294b98da6568d624ae47c719099691c3d2de26c9b7e77f9b6d197ced24468c21186c85a18645c72ed80ed148d4a614845af29791450dbc842a8d40db0058b4e930a44e0368e3691ea6fa26580a20a2836ea3da3ea663a3b626a90c28baa5562ff9dbe20f878a30a91ae1b1874206c84ee176852b1978dad) (ReplayFast.packedGroup 6 0x50c8cc626399764388d2e42b85be377404f01381e61c08fe90d0c01665582e6061882a26c81fa03f8b3aa3d8bca6f08a5a16386ae1de99f50b9c016061882a07ea8f6236995641d9b7626c95d5061e3ea0b9801620a81fa03f80da0619546487921aa3d8eb210da68254e8c1a22fa8fe38486490b9e3eaa3d801620a81fa03f8b3a0d08bca29682e610d991e658938a6559946148834a2ed818e2798b2e2b1a5063f18fce3f48e2e38f9a222aa90f652985ae8f19fb628681c6627890234b86c22b0a42e37782722108cb623a822292444373ac8435148c01665587be65142e703f834200e801620a81fa0b98522658991263d936e652993a3aca8fe0d28e4e994a2462cba6a63068e6a2b1883e3848fcea8e86a343b9549148c0fe0d0803a005882a07e8b3a2a380da2f28a5a1488eb2a3f8c1a384864a010804a305a2d5192ce6a3918eb29a98d9a2ce8bca296a6528fca24620f851634a86bea8e89e227d885a32da7faa48a86a17682720fb84aa1ca867a415905a0719a2246f8a2a2b48e89148c01620a81fa2cea60a640991e65599460d2818e2b1858e2cba5063f18fce1ab86aa384a40241f9a2243b8736a478c7e96542e700e801620a81fa2ce88be4758bca29682e61a7858e65593669a042e71d498e1092c8ae0b941fb0058f222ce8bca2968ebe8a580fe06180168faa8f658e8c1a0849a524d181ba3848e2e07ea32a65597b62ed824a586954658d833ea588fc63f38fd28a69a2241790f6013a91e16ba25e56d8d620718902a418ac255b8272a0c424b29686aa148833e4829a66a5894ae7079b0a3f494a63e79db609292ca67d45231aa803a29680164e2994665889461638912394884207198e21488dd61b0989e33183f27b641fb58e9a5208481861a8864a0cf881691988e69b081fa56695c61a392c1239c33e1868d5e1a38fe252c95a5205d62a56493dd192d63a6948212a3d803a061921a54d954654ea6822ed819a9198842548a046192909e09c90e61c1e50e29446a358e9a52084a8f61aa818a1a8833e4829a661869b769199ab51a8d63a6948212a3d81862ce86a2919870663298f663b913e63c47071aa803a1c1858e21088561d4d34a9a0470706286aa635994a215a04607696c51a8c016061821206286aa3849a523af8b3a2a399566409946658858e21087063fba96209c833aa1a8baa00881721a847072cb8bb63f38fd243b8f9e43da5969a7a6c90dac68e1eb41870d080ff1b78d028e28b3a2f28a5aa3da3ea4c4801649781861c18d1620a8bb60da8b361d4834a0e9927a4a0961a58d89e60a0a4268d091923f18fce3f496722b88aea0ae82c203f9a2241790ee43d8beaa478ea23aa8cfa9a990c2384872a3a28c3632e8986452814289747530058f2257c47472cea392430a2ea31684ed0dac3a653941871b78d028e28b3a2f28a5aa3da3ea4c48a9e00580da49787061e78d421d4818e2ed836a22b86c206188160d283a60df8fce2399c1e279a5060a08e2e38f8daa59c41872ed80163c8882a0619ba50dacb3a8fa8bca29686de340a38a4c4925e1c18d421d48bb60638746205834a0e9837e3f388e60da9af1239cb3a2f28a5a04188e6351e8c23f047470058f221d1973a6e94d430368b3a8fa86dea3d8bca340a38a4c4925e1c1879e296882a1d4818e2ed8d4235186c236283a60df97365d38fc6251a5066888e2e38fa8da36ad4a6a644d8b1b78d028e280163c89709351c3a65cd974e44f96d9350c84222b858e1a783a65b6475300583a665547070bba8f62cea3ea2a3835a3afa3ae22682f22eaa6a605a870627e8c021d4a5622c64d170e99629340c0da1e44b9346b8b91336c106042969d313cb3a99381b230aa8bd311ca624f34c3f02092a52e6c33e30f495f5a8895d2c2cc9e39f456f50d857a15b45a32c285a12c4ca62aa54ae70188e392aecbb2313473303587312a8e2fa00549ab02689a9036ce8203649a794c8d7e362aa5a00ea2e1265ca9e7db4967a599e89049c4860494913298963d237c62288c48ab0f99611201de4e54f82225b047c72ce85e6175815aa4847bf44f98e11dde216a48474757c869e6b34523529a9be14847071978e7a2e647038f785ad1b9c79616b44374669dfe2ce8a8e8caa542a2c8d8a259801a00ba86aaa28d150edd8e66c989b26c843a73c8801507ee9fa549407f8d798bd005c01603681fa08f8b522f4807e2059a5258e9bc501fc1fa00580da01f80ee6de823e1c192de31041fb1d1a8f600e89128fa81fa92a807e03686e610d83c649783a61c087760d280da1ef8ac63f18fce900907e6619a6a0ed97591efdc42977973d1ddc0da5c19bce6e89bbe2cc8bbe1dd4437036807e92a81fa8faa8f624487461b984362a887be340916e5f247bf2cea3ea1b78eb23068e1201f81faa3f8e468a580daa3da40e2448aa2493843692a87461b9803a29686ce1ef937e654948e994a2468fc8bb6163883e14590621a2885a09ca8691efc2d28c18d5d)) (q (ReplayFast.packedGroup 6 0x23fddda1549da923ec08a10640cf03389c9095c8fa23f825537ccd1237c513300ba5c5446c0221bb51139c9868115adcd273f856a7224e7f39f9de67c482328684e533948cb1443e2468de51038469f42154a1813e5e11285d85527cd4e233e58e2284f50c712a89c2022a81d42ec4aa67641a702280ca39c81a604d4e9700594ed177ce963bc43a717783a542dc60e420a1d542acdc687a50a71318fd5427d082830509b568801653d4e9b27180c697d4e8f022a8350b7ce8e3a680c672982dd3e5ce223e5a0f933cc6be06e40d70358eed0dfccf23c080ba0df5063035a6453fbcfee877898a7814fef25f898278345b73fb85b5417dfa279785867e150371619f353c5e24ea8f8f153fbcfee11e848676a4fef8469e0e11da1493f5c5e25054fcb87aa1161619f3d3efcb3a4e94f9711d9de50e9c3a67c44f770968f393cfd66e0419861070c1721dc81c11a5cf3ea44869e1a594ed3b4ca7e47c4e7f3b48e7d3cfd7e25e5869a5404f375468f225404f1ba708fbe1a999990bac2ea0f04daf3278dad01ee2d201e4ed308e822e7cf4eab3238c5e33a452b3478ca614a4e73022a7b10dfcc860df46e30818e721b848b322ca845080c1660804e87542983e1ab979d39fdd2608d8009177ce7e749821a752454b177854939fc22208b9e5d0b7c13604e8b5e0b74e730348205394caf63a74e3b8b79165037cc9a3a680dd38ae0b21ea41af032808206b4e235a9848a11c9dc1387c6029cb4b6f0caa0c1195c6562db45ab16aa722080835a3cf4e1725a893526fc98626f42031968201383cc864fda74511ac46a04f4df708886b937ce8423af852d36ac63e3478da936fc0b208981ed049c98a0494dab166a5ad362c4e632686329d744c3130846535cc0c204d4d5f0188f762b944ff30d8c8213f917645e88363fe8432000a20526fc06630c93fe98ea735268c7662c641af031813626889be06b4d43020a78517bc5ee3208cce454aaa904fc22204f4d2ba9ba63a3334c673199d31348d4f65438d6e5464d1753b96460419799037ce8e0374a93542979e042985122ec8ba3668a91340c082a134cfb33ea6d660d885e5ff4cfb607984e21d980121bc1da610484721b8cfa5f788465f6486f60797e221b980124cc932212cd02212886660d4d035f788525fe4cfb21288565ff4ce7348aa8532ed4ce5c3810a5a34c17305a76207481e657f4c1754b992a07698d12c2cad254381e653d4ad307481d65fb4aa70a38b2a97e4aa361c890661849f7344a85e070c1c214d49e354689cf064987124cd7e2607887e613491354081d661048ef214952923ac9e623945c70418b322aa998617148e72f090ce3f8910694848db005952e063992520aea5e4dc431b830831a808481726c9bf51efc016062819a57e473f8489f4a154a1891c4c7121cf47772a387751d4c1d262b473726c9bf91c0c34a40246a3192955604395f5192c10604099bd171e4d64ec42db14585e1061c2daa05818516fc1da16b458f06399c1148d1ce1e4443712a8de10ede41aa1943a777982167e5437f10ca98e35c43432a98e86a4742e72ec85c5092ca7a1ec41fb26c80ed03fe62e08440db93289324e4401703f8016036882a07e833e2a8823e2d48c422f280ee2968a7a06392de26c9a666db9b02a028f2271241fb0e981fa20a80fe00582e60928c422c98e1a9ad9529092e44e09242e70928b5207e882a03fa44e3108bca0a48a7e58e88ee084424b092801603f80da08f8e1a2c981fa9b3952a4b895f1092c01603f80da08f882aa98941e0059956066932107ec0163c8882a00581fa09282e62c98e1aa98a6ce063a44e64342e72d480fe00580ee2ed818e8faa44e2f2993e645996a2968a7a2cb837e3ac995a3f18fce3f489462799a2243b8aaa43d8e52286a91e8f198da34b8d62625a80a3b886c263e8e123778cb6965424b07e882a005824aa98818a4c8424b2d480fe03ba3ea9138bca64f996a2968a7a919995a44f98d907ec01620a80fe036823e2c98292386a3daa98a6ce44d818e24f8fda6558fee58e96fe643978e8e29b21061c2da09240ff0058f228fa80fe061838a0b984360ed80fe3ac8c1a38481fa0e28ce62ce8bca2f4801620a80daa3da8fe0d0930a1489076572922e1924523a3d923619295e50edc0fe0e2843603f8eb23068e122ce8bca29681fa0e28ce62f480160cf882a036a8f6a3f8e460d088422c283b641d85226d39b5e5048b2e2b1858e8ad8fce1a286a2377452300583b641d81fa0e2a8fe2ce80fe2f48bca3ac8ce60d0930a3068e1220a80da26c940a19243b707e838aa3f8b3a03f80162f48bca3ac8ce60d0930aa3d8c1a384882a03683b64b7942e1929ba90d0ceb29a08f160f880420f783e636d8dbe37189cea4885da44c42e700580fe061833e20a81fa2ce80da0b999562ed834258695f22f4a8f6213963601395b60c8961aa3d963625199562798b3a2f28a5a2cb927e0b88a8e8e78a52a2a8e2e240877a529956e) (ReplayFast.packedGroup 6 0x1f098ea72484f21db8679072c80aa3d992a073818e2f28a5a9418ede8fa992220e934607241cf0638fc643a8372a309fb5072c6b664a894627993524d6818e2a3880a6888a2a8ab81ce0728c163c08efa35a8d660fd833a1f690fa15886c2225878d0fdcbb62fa94722a18a8a71d8d360fd91492d0c27a1b58a162c78b522f28a5a91399260cfa3eaa3d9bd26f98b2e36993da4349b3a8f1877a6704b1f2d48bca2968bd242c8b1ea3d98422448da62df90d2600a3c61de9795285c27a2d48bca2968bd291386d62028a1628d818e29089b20cf8ac63f3912a8f6824a6fd4a43a9892a528dc0ee4659925285d83e61190b22c78e1a4e3824a4488da6610491b0cf89791b5c27a00586d6903a4aa0f18f22655978a29f98622859836a3d8919285c016903a4aa0f1978a29f98626558a5a20e97d61aa8192a3d987e96081d681391151b5c01609ea3ea3c8995662198622a8a44e5e286d660d824a246e56e61f46d729a8b2620e97d60648e1a95e824a61f427b1b5827a7028a426e48ea62ef971e6fb880a6128bb6063834a2b18fc63f38fda246917e6f7918204191be2e48c4e0a09c561718b8e24089fe8368ede74e491b612891a46691bd246cbb62a08bea8969bf909ec6d6290827a5c896565bd8ea60d297128fa970e29a96560638bb64aa92b22028ac63f18fd268890f624691bea3d97168978cf616b81ce0728bea3598d6a242a94d246d656202aa6109ec27a1b58a422028b6614e8a360638b6a46fa40e296a3ea2e2834a2b18fd243d8f9e0638bb6a3d8b422e08ea63aba5522859be26ff890a2468106999890e07685f12d0cac63f399863f1818e2d08bb66f5828234ea6752e2cb426e04b6b063aa6128dcb3661392fa4bd981e2c78e4a356810629a850246fa8f661087b643797e23848e3e38baa3a32d8a352d9ca4220f4b1f8fa9839289c34a2fa427b1b58a42202983e4d39b860d28e4a8fa9bd20418b1e903a8f62969be625187b620f9ad635686be0a091920be8b662da8fae3ee827a688a2829fd8b8a2894b1f46f82e650f490f041a8cd1b5c6d60058a42202983259a932a4c9988a61b88523a9a3ea6178b320418a6a20f8d5a48898822cea8f661e90de38f8e2e3b6890e1a286ae1a797aa5fdaa3a32d8cd6924a416438851624f885a2c782f9243ca6a0418b3200593264ca8e062388aea428a4b62aa97f61c9e49232daa391b5c6d600592dd1b5c016290880a2cd933e20f853a351a40e2ce8b62296a3ea4ba81063c893364cb9836356a8f661f90de3848e3e38b9126240890a29482720be8fae3ec8fba688905a8a085ae243872a1c9919e07381ca88186d693851274cc81062cd8fc2a57910a438a28216b893e47281da8f397fa2ba954aa8e50df836a8d62408272437a95d351c0168fa92ea4889311290ca42351971e6fb984a2028f3e8fa9bdd3cfc18e2d04d47290880a35197125c89656063a3ea3af883a5c386b606eaa6246f8a8e2cea2964d1a8f61b78b9243097160d68ede1f6917a43e93c604283025a386c25b34d47290880a20e86b6351819206e8ebe8fa8f3ea9891be2a38b3a8a59346a3d86de2e490c20d68ede1f6917a43e93c604186a21b09bd66b483026f84f3f8fa983a0418f3e610a8f646f89d64494f3f60e810620e86b606481ba3af8b3628793a20e6977246f835a2a38b3a8a593462e487da4308ede45e4d4760f87be7fd81068fa9bd1290ca420058d4659a987a29ea40e4c2801661ba3ea488985d351ca420058f22655966e61fa25aa3d98624889885290c0164878a6620e82121aa8f3e59a986e818810648881f229098823518f993cfc6aa299896a0058f22655966e3cf936206492223e68a4235198854d8c6aa005995659b819207c424f3e7a3ae071824d487c0168fa921d49dcb7693c927546dc34e6074b7f2518b2e2f082d23938b7e46d534b2ec80160af98ea38682c68c353133c898854c2c23e62052f30d38a392d5e60a2d54da73698f02a7852bf0d28b229b3908e3848fce3a78aaa4af521f487985d1edce4a1ed52eb005921d4b7cf2259b52cb32d8dd90bfc2c60bf50fb2a3807e1f690f94b0c1920e642ff2ca82860bf83714aed44a00593054a9d92e00597814a0c0165db527f576801653f527b54b801653a527364880165dd526f57d8016541526b0cf9905499c88221f98d1497e0867aa822e7644b572d5a7426d1524f486960948dd6063868c41486d21a54b4b572d5a37663a522f005886a217976923bc86a23b47db1f69565487cf22618439b2eb8399486c882576520b08a823674251ff08c9e5947bccaa5d851d721a976546fc23e611519f61fa3c6618517f5819bde29a9bed45edd1674e855674651776109502298983d459d166040810a5cc5167585810e538513fa7b96993fbccda678425f02c825d272d55a5a2956105ac646083a09e05a8a49268cfee27247631d889a1154df8e1549f8523fc8fe74946ef005955509ac26a1bb49cb8799e0a261a1d9))) (q (q (ReplayFast.packedGroup 6 0x6f642bb00598ea0ae9b350fdc0164a98c4203b891a6d0439b2ab92620a19136236a9f10e4cb220e6430709ca47aa5a424f09ca47a27540bf072a4c202f8a7a0c1951a613987e0e4966e913824e5e24393072a4c229e830661fa3ea618951a02f81062cc92220fd98850c1c1ca9308a7a8fa8a5a02f880a2ef83060e4950252f926e543a44e58889e6251927a3108a822eb89062c8878253e916e39582d249f90ca3ea883a42b90f20848a72897857a28443930c181ca9308a7a8faa2fe02f839259590b260e9842588a5826119106442878289ba2f6600938e9798e5622382d21c443930c181ca9308a7a29680be2028392140a44e588852a5df886a165821220e982a45b8782603459706486aa2489db6158452b2028726084883a14a978268d982d14ac52a1e0859648b822e0858f2a16b472706485965e0886a1b5c1d6a788f920d145972eb89062c8839aa38810a43a8da61e1975d158c7865e8452b3d381d65db885214a45030e4a4c229ea3ea8bf880a0f29662140965220f88523a98d5a1589646042852a5998e36430878a3998915158c77e33886c65938dde3958d6251b452b2c889060e68f4ea57821a2bb90e1140c3929308a7a5988a5a202883a0a28212599a08a1aa8bae2418b220e6a25e04290fe59190ae1df8a7259343939308a7a8fa8a5a596985691396222799776616886a0758a822eba9e23e48346084883a6088ea60d388e50d1c192a754307072a4c229ea3ea296a2fe02f82f60f28306540926e0d18c4238da47a0a290c209c927e24588523918e6653e958296a93b90d1d50e25189e6140828e55e810e8078bfa32d94ee358a9c63484307072a2fe0bd83ca9308a7a8fa8a5a02f8e820c18f2660e984247e8b32041915a0d1883e14e83920fdce36437439325189e60bd9846275957a8078d3e2fe434720e828a08492c26114307072a2fe0bd83ca9308a7a8fa80be20283060d18b32041883e0e48e3691e90c209c89160be90de3918e663eb982a6038cfa90095810e4c1062cc839233e922260b9812395958296aa4cd0e4cd5a0418b329308a7a00e8a5a2d38e660bb877e1658e3238992224c6987660b97a62148ea61ab8e062388aea428a4b62aa87265fc434707280be8bf82f60f283069308a7a8fa92fe608883e3568346616a6fa38d8b92313a2ea4308916399878a1b187461d0837b14a85d90d1c8528fa8b2a2eb828e0d19806395a5ea96a95810d1cb2a9308a7a8fa8b4e39982ee1df85960778e1297543079308a7a202883a0a2835a06e821206486aa0c18b32041890e3ed8f92688834648898750d1c39a16b957e60443070bd82a63af8a7a8fa880a6168b2a0a39e7671b8dd21f68ee27a39e723848556419424f29881d60938b4e69d8a7e33787820ca981aa6189da0b48942a3b424f618a5824458ff2104a982967824e60642c329a8a62615427b2cc8deea57424f1df97ad077c2f60408d1502fc1ca02fa4c2296983e5429872597a44e5dea3ea29e985261981d63698f9296787865e740bf0bd81ca9308a5a8bf880a60f950a61c83ca8fa8a7a61498662cc810602f883e6098d5a2148ea607782fa09c828e91e80ed077d83e3eb8fba66191e28a090a292488e232d868a3a18dde1df8d624b1980902fd8520418b32202883a02f97c603b86aa0a38fb60be980a0938fb9072c1de09e801607296050aec33e40241e32a7801627541df09e8016072880a582924648f924257e924a3928bb68fa926e0ae8c422cea8f657f82c2913927a0cf81de1ad883a49f921a3a9907692d95be56881e209c837a3f1a29a2fa8ae20e441e30b88d5a2ce8a8e8fa8d09077c33e14e819aa4e947206e93463f18d32688a91e16b8efa35a81e207783f50b0c0169038a5a57e8bb6392880a53382820b087be1ad883a49f834a3a9a4263f18fce2fa99862b8a6750b0c2822cb8bb60dc9ff69418fce3f48e1243b90f69a78e890aece4a2ef880a0aea44e46592790aec01657ea3ea49b8a9e2cb8bb648f924620294ce0a192364ed83064198cbe33182c20ae918a32283461ef8196938a715142ca5e2fa90ea897438724182862aea2660e1427b072827a54544f325191c509ecf36072c80a09e81ca13c9bee612a44e64c89b20929bf913cc1ca09e8016622850a620a44e5e1886a2d48bca296986e8faa8f6617987a25181d6a78a8ee3e482d296784f1142c016913978621a986e5e1a3ea092985e61e8946075a8ee3d382d204284f3605877a5ea41cb09e880a1b581ca6fc984e91399360e5c9b20929bfd072c6d609e8b522028e4a9138a162c78b428fa81ca26c833e2b1897a3f18fd28a6907e4788f9e763856220f8a8ea3d9b8a6f09b3e6b68ea61f083963c186be13c81c6358867a1db867d0c7c31e142456320e86b62d48bca296a8f66f59b3e501877a67141cb2028bca8fa818e2ed8a8e2969922a3d992a279a5062518eda1dd81ce41f9a2228aa2ae0718c163588f023be81ca20f99061af834a69a8bea) (ReplayFast.packedGroup 6 0x8d686422108c160cf908e8aa92390dbddfe005993264a927a94c86421e18d6263498921a6aa210dac24e0289dfe00e82ba00592ba0e3424f0afa44e0288b520ae80160bf86b63ac9dfe00e880a0dc836e0fba4aa466831e1dd81ce0938c1a0da89b2490927e8a9a9ad0dac03a6e2945241da2a6a2c9b3d093ddfe005a32a9198c1609395fe57d95be5688b2e25185ae0b48e4e0da424f0cf801626c8ac66cf9adaa0b8fc5073d19a3ac9dfe005992a236927a49c81ce0939a2235885aea2c8f0e30598ea39aa4661af86f264186ce74882227c3436f3ac9dfe0059be657e99260db81d60cfa40e4668a5a6f48a3a2df8e766ce43730afa44e0ae880a0a4a3da44d8fda46588da0dc436f0058a350afc2ba00580a220283822ed83960e686de0af930a5c692a60dba3590afc2ba0e68396202906a00599320af971d0e6c0a23ac91ce1e482ba00582fe1ad80a23ac84a90e5c2ba00580a23ac8e820e591be14886dd0e5c2ba202919602882ba0058e824b8880a59d8e1a0e643830289dfe00e82ba00592ba0e0838f3249bed0e0c2ba00597120289dfe6f98eb20e080ee46686de6f491ce4ef95fa6ce838e6b543830ae80163a080a23ac880a0af992647382f61e442ff0ae80a23ac853a77f803a005883e8caa46617f839e06682fe2d38e5e8d6a4c294c8c929258786a1f87ce06e8dc60f792423c6856e7c942ff0ae80a214e883e8caa46617f839e0669dfe20284f20fd82ba20280a214e883e8caa46617f839e06684f20cfa3ea3ac9dfe005843e0e082fe2d481ba0e58c160838a8e30693463b79e5279985561f59e5510fe32a0bd843e4d2823d13ce32a91985fe0e7a3ea77f801664a99326488c1649e85ae2909a22073439f8fa9dfe00e80164ae9be66ce9ad66f4992632482d207988860cf9bee0e78e4e2cba67e57e43f7005873658143ef4a9839700585290bfc43e5c642c32fb91b90aec0a23ac82fe0ae899a08482c28fa850215e84f20fb84aa61781d66129832421a5810b0c57a084a38a9138eb277fa3ea1409a3e0e583ee0b084aa0fd984912acd5a3b8a52e93089a6371804200983de0f991d90fdd7f659a929a61743ef77f803a4c183f50e5d802602a92a1b442ff02883960bf950a53f950277fa3ea543926e1bd94ea0d3907601394faa0294f50bfc39620f80a22028e823ac9dfe8fa86c61bd83ee5dc981e610983a0d382fe39d8a390fbc6c61bd87b28fa9dfe0b087021c989e60fb887a08388be9178dc612a869e99a44ab5d997de41d97d90fbc7263aca8fa39a8b062c58afa3568ee2384803a3a0997a36686be21092963778c5657a943239085161dd885a176a8660fb84aa09c867a07187111c9d77e60a907660347131ca9056688a9e245192711c0c2c23ac8e76a029992a2c884235887025df982a5fb834e2b4875d1c0c9e61c0869e0769a0e23847035d997de4bc97e51bdce8291392e11b4d80659397da25193411b1e3ea77f8eb2609986661486c65de834e41d8a3a39d98091b1e3ea614983e913a38a68f965e60297ea21182c62dc439726682bb14e883e028a4668ca82ba77f803a0e585fe1ec8a5a13c850215e86c661292f632446c7a4986d515eddfe00e920e3249515140ddfe00e987a4c38c9113cddfe00e92d232497850aec53a20f80a2919a32a0ae9dfe0e5950261098025f8a3ea0b089e639381da17f983a45197722cb89460b4836b22187950aec0a277f839614e880a20fa3ea8caa46617f87b229682ba53a909a543836a53e42bb1aa82ba49c977e5da976625189e621581da3ca8a290aec6aaa498b0a0ae43f7324986d0e5d50a60f80a277f986614e880a1aa883e8caa46617f980a5fa87ae5de437b2139a190d0c9062c889460d043472418bae13c42ff244984a540980260e98420b08b7d0aec8e23e883450a2d48a43a424f80381cd072d12e2e196b502fc1de345810a59640a302f801602881ca64d9bf2202839658241cb02f80160289bf2072a4c2296880a9139722582824e15e8fce2aa99868fa9be204186d239b9c05028c0a2072a2fe0f2962207280be028a3ea0a2880a0ae927a310926e0cf901d0aec1ca02f80a28fa828a8bf83ca20287820fd829206380160dc86d20ae8fc697399210a2e2fe0f280162029926588833e03b908e3f1a29a1e0a21a6ce40a307280be913a3ea0bf8e360a28b9231390c220f8916399878a38d90c291ea6fa028a5568baa4c229e86c6662837a1d142ff91382fe91382e69308a5a2028a7a14081e21c486f649f870249b46f70788a82005818e1b486f60dc9bd66e08ea22898fc51c4c0162028ebe20e86f61ef86b51bdc0160788c8a0dc970e6f58fce3f489e644a90f625242ff0a9801657e97126f4810609380ee9308a5a2d3880a29e9be60bf883a6e1a5de4af8e666ce42ff00595fa5c49bd204181ba1ad87be0bf9d0e1df81390bfc01657e971203b9bd26ce81060bf45978eb86f515ec016680960914ac8163104503005971a3108f3e)) (q (ReplayFast.packedGroup 6 0x1a286aa1a7821109bcc1e2ff826e1e08e410b8c52e30783de2ff83ea02892424bd85d617084fa4d58a6e1ec85d250882e24fea74e09b8e410b8c81e0cf88728f090763f894628b082e24239459174c33e028a32aa5993fa210a3c23faa3de17445d702883de01280260fa829e82685c20f245d38fa8a7a51294429609451172cdd23f5452f172852e4d585c3012802613e83c60a792f602883c649092ae0a083de00980420fa92ba06c818e79b9e7a1bf9e7d14bc5ca4bd852e0288c1e0f780262ff83ea174946253c92ae2d4a3fe29b85c22f28e422948a7e24d45c302881be0f983de009804251d85c290345d3172852e02883de01280260fa85d21758c2e29b940d175c5ca14b85d29d382d24bd8e36516829249098ba51245d34bd804a009829e4ab918e91e9459172c57a17281bd0dec80e0de45cb0058f224c98b4e2f280a20f983de0098042170cdd206c8fd513ee4aa02883de01280260fa82ae13e871514bc52e15ed46a005933114bc3e60fa80a221087f206f852e508887621f88824fe93ea4d582eea5f8e66913900114bc3e60fa80a221087f200588524bb41bf028851a00980421a781bd146c3e60f7a45619b44fb3078bfe8bf8e4110ac03a0f98429114cebea8f425715fa0ed00ec8f600e8b3a92a8a520c88b6100ed2d600e9dfe29ea3ea2f28b5213e825646f924a49584524be944e5119182509425700e8a7a09581c611492fa513945e511935e92e828614644fb4b580164a143770dd8fe1114d2b6005928d0edc97e78843670a382f90d8db8e6e089066e1435f0d798ce6b3886a6b1435f0d788629d9435f647886664142e33ac969509bd2a239d82e23ac826e2ff8c1ea5fa91a22788b63ac804a010836651f82be8ce8d190b6c016619426f4a8802a3aca38a8caa9160afa65235f89e9099db92005983105dd39a00592d900ac2e22d18a8e8e08b46301802a05d826609b80a205d877a1bc8e7a3038c0a00a82e22d18a8e3af835e0b687de35685e22c6a2161f442db3af8e7a302857a2588b1909bc1762d18c0600a826e099c266a19426f3038c062fb82da1de86ca52984520288e7a302802a3af835e2258966258a7ae32c41772d18a8e0b8895a39e8c260b6817606ecdd2903417705d836206e41770b6877a0d886ca1938636225883e39e8c0e302802a0b88b463ba9d9e2e798b609b81761f4436302882da1af8e7a3038c0a00a82e22d18a8ea288b1a258836240889de232436300a82e22a38b4639e8b1a258a8a23038c0a09b80520d8a44e232431f20c881a209981d0bfd892005975d0b6c0a20b642f366680165e442db0b88b462a38caa0bc94560b685ca0b682f251582fe3af95aa46842ff0b6802a0bc8a8e2d182e239e8b1a25894563038c0a300a216014835e14c91a10b6c02a2a38b460b8a38239e8b1a25882fe3038c0a3b582da319a2169068ac10b6c02a0bc877a2a38b460b8a38297d82fe3b594560b6922617442ff2fba3ee8a384f90bcc02a2a38b460b8a38239e8b1a2588d5a3038c0a0bc85e6175815a0ed42f31de86f10b6cb462a382e2256817239e8c0e302a3822c68baaa19896205ba41900ac2f2028829a8fb8e2e0bf802a00986f62a38b460b8802600aa64e9a1829a0bf877a8fb8e2e02882f20b680220078d5a9818c021788a0651e863614d42db3db8caa3088d4e0b642f3028829a8fb8e2e0b88b469a1a64e00a8026007821290382f214b831e374882a3ba452f3af8eea2a38abe3528dd2112852e1be42f3028829a8fb8b469a1a64e00880261d2a2ca0bc9d9e1fa8dd298042f3249801e0068b462b088f6a2a82f23af82e22a3947e1d08c2219789ee1704743300895a27e47371cd9e521629f891cdc58215f9e651cac72a160857e7ae472b7a5858a80c4727156a15d1c4c166349a2762ea455f9ba9052157470f3fb956d146d1aa3f843630d8851a3d5437789ba2c20dd8a022ae47032e5a5f63e946f73e98e091bccb461aca686a0d84f91b5e68699385e509bc29609b45232e58fa6328a059100cbf210085211b4ea125e846c744696a91adc81e0a49d651a7c04200981b291545ff2d2a7e9117c1d62df445b117845a3019171176c94e1fe457ba59915d00cc0321da438f2d789a6397aa5a0e38e9d15bda42179455702581b114ac60a0904523355a7cd0d0ca5e0d0450329886d513fc8ee48641af12e81ad13cc47a13f40df12f80dd0dcd63a0dc42aba1882a90d1ca5e0d1425f089825d12ac53a3c6443f00588490fdc49626f42ff38f82fd035c65a03543ef19190610e7c4a639c439b028a51d0e5c0a28dc438f33491a50e0c0a21c343730288e590dbca9a314436b12199810c7e602a16a6e90bfc92a2b242bf3ac933a91742bb35b8a31093cb36a2441cf5e2801664d41c32149265028c2ba0288eb20bf9dfe005880a1ad82be2d4a44e093836a0db83ee2a3a40e92a919a0c7877607383f6397a35a94c86421e1a87e35f8dc63ef81c2176436f77f80160db83f6) (ReplayFast.packedGroup 6 0x2dd8a320ae4563251801661b98162178792913871a5e143671dd81dd09ec77661741df3c880fa005827a614985e4bf985a28aa4c23848a7a28081de596a44e1e0922e49c9806140916e4c89821077cbae0058aa68c391360b1893e60183661df81dd09ecf2203e8016028827a61b80ee930a2fe2a08b2229e9866251856259783ca0a981060a383661f08fae6029a221df8b7604e97ea75988ae2359d69158c0163c8986e9308a7a6198a5a03ea44e1e1977a5e78a9236981d61aba8c909ecf2203e801609e9882158966a214a44e5e1824a61e9a361409322099456348880f90aed7f65ab85e509ec0fa29a8f2200580a22d385624c68bcaa1e8a2a29e8e2638c9876285894631e89429259666041827a24289921df97a604e86ae0ae96ba36488ae2908a6f2358f027854a437809dea20986bd264c0165998b3261d89464c5931e2ef98121e28e560b1a4ce11b8fae3ee9a2244ea2822908a869248d663324943005a44e1e092a6604922e1c6427b005987629a82f609e8fc20b190a244298122908b761df8f025fc97a604e8a321af86ae77b456300d80fa00592222c889062d38a6a0288bcaa1ea2fe28a8a7a3848e2638c938e285912e398a282158a95e2649662250832a71a832d158c10a14f8562598453f44b90f64489a222418baea38821616b40fb0058a36542920e29b8a5a29e8a7e543926e27989461dd8a2a3108e123898e322eb89064e380fa448912e44d8cb668890f642ba2ae2848d623c08d6e34b909a37785e61a2853d29be4c228d4a4303b9876616a92e94f4a3b36789bd28dcf22005951528cc6aa14f4a2b2d380a20108ef26638a273ad86c9285c6ca21ac52e3ba48673d3821a0e44853005886a21488665e1826681297f5281dbd60419715280dbd6005985527ed972769486f21b97e1266c47a77140bf1a8801602f487b152887a41e495f6f78016617495b326a7bd1a8c6a232e49176fc8a6a6f840338948032257400b245800a26689591b5c6d6092495b2569d4527ac01627a91d65fe49ef29e89bd27ac86221981cd1b5c9de29e8bca9788af22bda4ee1b58a4e2e7883a0e646d70e886d64c8aa85277ca7a252cd9e21589bd245c91625249db66f8a6a670485707f8249047c85604749bf92f8a5526cc0b689f9439266c99a3c78009266cf1e482497b7bf86367d3497782f9eb215fa02909ac2ee09a49731e28ce21e447f725f807230c8a0a1fd496f31095f624195f9259c016357495b08a821e74749170898915252de6208e91fd24dd5da582887e568435f070835d116c74e1164927249867d17ecdfa17e40ab0a680a919dcc8e326867503dcbba03d492b08b9e81249c75619e42970a58051248c01659b43473588345245cf1e79882167c7489b0d68ede3d587fe2269d71244c35a228a62923dccb20de476b8669f36151a1750dacc32261836914ec53a1da471314e9571114c53a11446d714e8711084c6d608447471d18211157c53a1574403100821115bc56e08448ef14e8f15238c53a37c48db14ea78d16ac53a16a407f14e807d0e0c38208447c71f182110dcc372084472b1ca8211109c53a10948bf35e821122acad6084489f14e896d225c53a544488f14e9185220c53a3cb487b14ea5bd21dc53a4d1485b14e95cd215c53aa1641b714e81b5212c53a62c484714e8971210c53a3d4483f14eaa5d179c5e6084483b14e8d250e6c39a084482f14ea87120ac53a414481b14ea791205c53a9e9480b14ea70d1fec53a93147df14e89751f6e60608447d714e9d511f4c53a883442f14e842d0fac3ea08445cf17382110ffc3fe084441f14e841d169c5a608445bb16e8211164c592084459b1668211145c516084440714e8405105c53a10546bf1af821114cc53a14c47cf35582111f0cbbe39582c68e993b11ebc2ee8e047970289dbe38fa0d91ddc0a238da6fa76f90c115dcb1248089b20758f9215da3d114fc826238452714ea15a9eaa842149a6e9015c0561dd854214f9cd11dddcfe1539ccd1dbc76e7c385427bb476f15c855a855476ba1695851d7d16644f46cf53e86ce53f470320d8e3900ec03a1c0474700ea89d148c03a148474300e910d0bac03a0ba418700e8185094c03a094438300e83811cac03a20b471700e97b11bfc03a4f446f700e93951b2c03a2af469f00ea65119bc03a22a465f00ea051186c03a4a7435300e8351179c03aa8e45e300ea3bd175c03aa0945c300e902114bc03a3e944fb00ea3f10fac03a353437b00e8c21014c03a01441bf3f281be160858a7b5431b1509da10b8d9260059779070c1c26b9993509be0f615f9f0906fe13215f9f5d012c72a0c640430288ee500dc042012803600982e200583ea8c6826e4a2852e8e2a32a4b492ee0de868a06f43eb09b80a214b8eb21cb87923978b4e90d426f0b88016028852e3ac84fa0f192d217883de0fa8a6e09b92e648385c217545e30f983ea0ce834e20092ed175c2e214b861a20985d3a288211170c0a2)))) (q (q (q (ReplayFast.packedGroup 6 0x56f458b0bd81961cb8791160cc4206083963848aae448a29a91b95bea02a32a8e295a25768fde54b45472ed818e3118b1209c90ea1c14543151854104be77e04b454f1ef879909bc0be1a8818249b80160438d15040c70e09b961a0409735049c12602886be1b0884514ec0961fe44ff13fa77a493438737f838617b43f30d58ee90e1c02a39043573af883d09bc70e336810e060412733c8125064dbd22989bd5049c26e91387b209ba44e0498386277819200580a21af8dd21cd81de61f951a07581cd09bc6be0288192277838609b83560f2804a37489750d5c6be028854e04986360fc82ee8e5a42a0d5853909bc01609b454f064801604980a21af8fd60e18dba3749efe26f826f077987e5468a6261c419304980a21af81921ef854e3f5885e36e8dd209b9efe26f8a2257f9be629aa3ea280454f0e1854e18d863e1af81921ef80a221d88f218f854e21d86361af81921ef80a21f9858a3c088661609ee11f9c54e1af83f22968636049942a1ec82ee8e5a42a2e98859153c63218d863e1af81921ef80a21b0882e20c9ece7cd9ee67cf9f4a3748dd63c087e611e99d1064c12602886be540983e064854e18f86362779176214882e613485302886be214858a3c088ea219485302886be3749f623c08979153cfd636e8dd27bf89be45d41271af81261ef854e1e6c852540454f1af81261ef8386095c1de278412718e86be0288fd63749efe3738256194826e19386461b0854e3c088b200588d67a99ece7b99ef230d847a04997ae23f8196a02832a1e648b30e188775829bf22458a628969bfd214c19260f482f22c83f1033c08a04e812e29f8b4a03343f30fc80a21b08bee2fd8bfe1b28bf21c5878d0fcc6c20fc878d1e2cb522f2473f1cfa15211d9e211cfc49226646430658875179c82e84a43f31af86c2101878a179864221483f202886be82c873e25b950260f81927b39ed6565831d25bc8321ef9ecd1cfc6be82c86420288016209873e7b381de27348531b08852246c01621dc1de5eb48531af86c267499aa55597966708832246a44e0bf482f835848676b473f005864203e9519179ca5a930458b21485e616285827b445e740da111165c9da555457f60095be913824a6ce98ea15d9b3d15acd2e4b2450b064818a60f43c300e96090e1c6c20e1438f00e960a00595190e1cd9a3aca8baa7d878d09ac3c216582690d0c73e15a857215f9ccd0b3c0a29b942cb30580162c241972d380360e34183533801652f403b03e95fa48f924200e8e820288972930a3ea28a8da23c98a5a29e95f63848c4225b91f647e95fe2c8938e95e8a823e0912244b9a228a085aea47a95e02c81423bf8d6e0168f3207a82ca8fd403b0288a368fa803a533924258195fa913950249e87b2092833e29695fe060879652e8a1600a95be0b4a21a41b8fe2576a2c23809321060d5fa27995f6251833e2ed8b2e392923e2ef8972310896e2a083423be9142433909614282ca0b390d643a819a06081963d0898e9168a1100ec2f602881de49095028fa95fa2ed83860e693225ab8ea23ad927e2078282447a5de54b95be0bb882e9038796a3d8b3a296803a57f85e62348d6e426482f25ba87a0a9a0010e1d5020e1883235495021efa3ea49ba0b20bd80a20a09e7e0a9a28e20b91ae9039f3a2249d2637489869b6438754087be82c95fa2eda3ea49b80a23ba8ea23af927e208834a7218386310a40ea3d8b3a21d95fe22487e614289867fd49933478ddd25cd2460059211250cb963ba48db13488d91e9d71a00596651cfc73e15a45475ee854615ca1791dbc7a61db47272508725150d7ba1509ef91f2df021f29f41256c76a2509f15153cf967bd854e7b4473f720856671e455b868857e83f426f1cf826e156854e7b8431b27e85660c69da5250c5721509ef523adee21609f49214e12e7d4857e875406726190720198f69154c552217425744082561568851219df6a87c857e84e47531d4996207698e1217de56794854e79748531539ed91a3c0a21a348133319df5172c5ca1be47cb1509f21095c2567c047371cd905d1f1c426007aa251a3c4523ba465f1798cd63ef414f053868e3348d92256865d053ce2638c8a16529814d1f0cd961d043770cf8376987452730085251ddd4a6377474b05984251a3cee62898ef1149cc1228544f71a3881213d85251abd6ae0c396b1197ce6239444030c38401117ca66117436b019836917bc03614b438f3ac997e269865e94b8e5e3a78db23bc87ca1d2838e25c45ab29888e9158c16616a444f12085ed0d9c0a21f1433b13a8e99069c44e06942df13a82dd0a2ca62241886608b82220a2a25d0aeca7a07f8a3909ec33a8e541df8fa8f2203e801602881de2a38b3a903a4aa29e827a0d9932661e94ba1e58a16158802a39e966a0f28b9204182ee97da27a3288a6e03e81061e580a252e80169038a7a61e932629686ae0be827229489023f090a244282b91abc0164c98fae6619a2242882bb) (ReplayFast.packedGroup 6 0x260a1e2316809a9038939021c0a28479fa202180ba86a860a02b9e12122814a87a8a2282c813e411903e3ff914e2f7a71d052c0a27e880ba86a80ae7848222847848a01880b2021814a0bd831e044a14e3d78ffa09780dd052c0a27e880ba86a80ae7848222847808641e815a060814a05b87d2028a00a0a38a52310425f02880ba86a9fa202b9e12021907a05ba1e20fda1ee32684be2118c563a4883d052c0a286a848a11a80df0288ae60fea1ee26aa1e102bc0a202ea1aa021a11e037814a02b80ca8538472387900e3fe825e0fea1e283089aeaa48c3e87d871e802425f028808220a9079052c0de02180ba3588dde13a8d41037cace02ec0a202180ba78480de052825e87a427706ba14d097c30e3b4414b02880de7e88086166a18678d9032455862233f80ba7848a22237a1ee0498d761f18c8685340df02880ba1999e1102ec0a20219fa2847a0b2028859a861814a1889e3640a902e3ff8f8e2b9a1ee02e83fa87889aa87a8a2236f40bb028859a8619e3640a8ffe2b9a1ee0288476853846e8619d0602e87561d3a1720978dd687a40bb037878d021c0a27e8a11e1ea8fd60218dd602e41ef02896c902ec0a23f587aa8479d0687b80ba11b849211e9e1209da14d02ec0a202ea1e287b8c7e8478c367d181ee784898634a41ef0288fd61ea9d0607b84b209dc6329d68a7e29e99fe0cc813907bc0a2847a1ee7d1806e1eaa14e9cc900e3fe866691d40bb028a1ee1ea80ba78489ae05fc4de103a0c102ec0a284787aa12480ba3d68f5e20d8ffa9cc8ae685384ae18440bb0289f460858972847849202c806e05087aa045923225a82f605fa00a07ba14e12b861202e41ef01b81420f3a73240382763cc417f028a11e1249f4608580b201b811625a87ba21140bb25986a1021c0a20f99fa27d18d6287a821e288817e784808687b87f602ea1e1068c03255840bb028808e74184de0318032558847a049a14e50689b6a074087028817e7849fa27d1a1ea087897228883e601b81420f38d621398d8a85380ba18a81ee3e28f868b48f3a3dc82ae8788a0a587891e068803209f808680242af903a6f105fc0a27e8a1ea2889f460878142358844a87b836e05f896a0ab436f0289fa27d1a1ea087a1e24dd8a0a894961d05fc0a287a9d060db846e11da14e18c8c9a9e6a7561688766006a40e267817d0dbc0a27e88a22358836e85384b6272444b30d8c7e124898a34a444302e862a4f9436f02e862a4fb42ff0bfa1e10dac816169414f05386b90c7c47e02d86023b143130288496122a1ee205a11d0bfe2ea949831e42f42af90391e5098c0a2830420712ea14d053c0a287b836a30ea1e1034c0a211f8496853846687b40ab028a6e63ac80420158016153a0b2a874093028a6c6028855a15985727b5405702890261f780561be8c620d088e23b5885a147809200680868fa89de34387722ea835a1ec820636d868204780d202aa3fe2d48e420c485f9034c6de0a9409302887de01586fa3448c620d088e21468ed6216861a0248d92147a3ea2778d0e1dc8baa1fa8262170835a11589621a080d203087b211288926318cb211091629258e620bf891a66f99c615f83c211799cd024c37a1da8dfa0ab82a68fa89de2d4836d015c0363528c62024837a37f87de22380a22a580560f98d120de409302887de3188c0e02487e601587be05385b11f9ced622340933b580921f78c6236d8dca22380a23038c022c18a9a01587e6056845616c45df02885dd21ac016a68404b0288049219c6ea1e448470288ef11f8c96a927401318580111f1c0ca2de46e313488f90cbd83e612a9b2611431f2be8b0d05bc09a20a411f028a4c282c811e1728b4e00d8a2a21184c61e1889e008801e1f78da2065887a219a4963b5889a0c7411f82c80360288a2a38c8e262858cd22d38e629308a7a2f4817221a8dd23b58db604783422388baa216816e0d687e20f286e21e087860cb90921a0411f2d3803628a8e2638c80a22858cd221a889e21187c600780221e1877e047a49675c891121ac72e1a34867028886600581de278966ea5a9e7d219c54e2759e7d217c9921524853131861120fca7e33a43f302883f120bc0a221a47fb75a892a7fc47cb0c8832649743b70ed9e1e87e898688043b70ed9e1a262a1fd0edc9820ed476b38b8e3e0de47271f2904a63047231da8726256471f1c7872284743bf1d7925a0ef47e72c08a9623d466713786110bac6660ba47bf2a3a9cd0a6c29a0d292690a6d1b65dc42970a682951e6d8820059c01163c58e55547776fb801661b454729885451d7d6ce5bd887e5c8473f0288882152402b38f8e2e00a83791cbc1261dd46130498611040c6a21d78f2204041cb0638bb64f5a5e624181c91c3cb3204194b607c470762281de61246c38639dde261a1911afc3de0f99079179e8ea2ea458b1cf85e5156c55a7c744fb8938f1234184f9160c3c216295029138581162cb3a00e960a162a346060458b162a38a)) (q (ReplayFast.packedGroup 6 0x10d954d01cc0a20019f4600ea1ea00c80623589fa20508a220878442853807278480b24a4a186164a1aa1828df62f88dbd01cc3de02284a60684007028806216e803a35880067848de201884da0354007028806216ea1aa169a18617d803a87a803208ea2ee1ae8006003904640f8f621c08116853898a42ea1ed00ec0a201c9e1200ea1aa01d822e7d182227e88152155806101dc0a201c9e1200ea1aa00c806201d84d6128a14e180943a20d903e053407700c811901cc06213480a2021a14e01d80c200ea1aa01ca18633f854a018808a35c8d4225a89ae87ba1e230c853a1134087028803a01c854a74181ad01dc0a200e80721529d0609d80a27e8a1aa86185f633f80320188d621088c8619e849a134808501cc0a200ea1aa00c806202785a67d180768538c8613480c67e8aa4e08681424038f7201c40c702880af03080f101dc0a201885a67d1808a00ea1aa00c9d0612980ca0e7a81e4318b5a25a89ae87ba1e230ca736454904e0a89fa210a82d601d409f00e8062206a5d1021c4aa553403b018803a214859100ec0a2018a186131803901cc0a200c8062555801601c403b028826200c8bc60279e12021803a9b9956d027c0a201882621848cfe00c80ae8538c86126809e7e840af018808a29fa821021c0a2018826218485ba7d19d0601e82168539fa219191ee29e83aa083407b028803201885ba4c081467d1407306780729c4a1e100cc0a2018803211b807a02e9f460219fa209880ae087a1ea11b8a7e10340af028846e00c86120219fa2018859202ba18501ec0a200c806201e80c6164a185031c0a2018803211b80867e880ba7849f4608580af1888126426407b11b861100cc0a211b806286a80ae00c9e12125831287b85a622f4033028806202b809686a80867e8846e0f78d6201e839e04ea14e120a1ee0da89c204ba1ea00c925101ec06202ba662028833211b806202b8096031a1aa0218d62741a18601ea1ee120a14e032941a249a88901ec0a20c9a00a0cc846e01880ae02580c6a0da1f60219fa27418c5e205833a0b79e3626e943240aa1e225a807902bc0a201880ae78486e202880620219fa286a9f4608680ae78480d2317a1ee46ca14e03280f306aa0c1034c46e1a140af02880867e8a1aa7d1821a152860a11b806202c849611f805a87ba14e3178c9a195920610180a2802846e0219fa27d1814201883de358909a14485160de80ae1d386c502bc0a2875897287083da0968f323e181ea0e284fe3b0a3a1021c0a211b80620219e1204480ae86a80d215240af02880620219e120449f4611b80ae03c9e2e8538612164a18633f8146185850640c915604d93c28754137028909d03cc0a20219e1201881127d1805a11ba1ee121a14e191a2ce5d88732116a1862fba1d687087f285c83d633f8146a1d861e567850e4f8a00a03c8f7640a4113028846e04480ba86a4113028846e12599da87b40d7676806102ec61216e4087018846e022816ea1340771969419018c0a28478086018807602e9e1203080d61ea8fd6059863a29e8209035c0a211b9d06350a1ee11e827502ec0a2124848a11d80b901dc0a202180761ea80d6037e6fe78440d702880d6853807603780a238a40d70288076021907a0188a7a03540df02880761eaa1aa018a11e50e999e0374077028a0c202880767848086018813604f8fd602b8112052a14e02d87d633b9082875862610c901a455889245aa1ed052c0a220e9d0615840af0288c8631f80ad044c0a201881120288076784a11e2b990064548c36021813e3f5816604d806229e8a7e333820a2619de2006a1e2927a1f504fc0a204d80767848062021a11e04f80de1668ff686187028538a7a0fb413f29e81b504dc0a217a80767848086191a14e9d1806218e901a455a18633f864e875916a044cdd687b4077028a11e0218f7a80280761998062044896a270a1ee30d8c7e4da4113028817d018c0a2021a11e358a1ea0189e12030813e0528f7a1378112199a00a87b807630d8c7e91d90064548cce25a897e04d808e878414b02880860189e121ea814a08180a20218062784a1aa1ea815a847a1ee020860205ba50225a855e13c416f0288b6d052c0a2052415b02884ea052cb6e340413f028a11e04fa1aa41e848e11ca1ee130a14d04fc0a211ba11e7418f7a044a1ee11ea14e0f886465d8a76a8848cae1d5874e1d883520cc8fd604e80d6176aa85044c0a203089c60448fd6020aa6a2f64113030816618e8eeea20a25a422813902ee1aa02be1ee78ba14d018c0a284780ba01880a287aa1ee30d939d018c0a202e80ae86aa1ea021a11e78ba14e11d806204fa185018c0a211d80621c081123fd82f69c78c4a842a1f504fc0a2138a1ea1669f4608c811b3a5955502ec0a202ba1aa02e84e21844113185a7464058f6633f80b604681122998e0d02ecd6237640af358868a37880a2021868a41e80ae85386d603540af028868a1eaa11e122a1ea08e806226c896a) (ReplayFast.packedGroup 6 0x2a41935108201037c1926f6944203782026f841930e2983a0929bd2280829231140df01781d260e833e0e29d8e3faa3de1ec824a2969bd20a18a01017dad209d9ad206481266f8805e91382ba0379b82228835a4c882f23afa0b2010808614781720d4947e8a48341017d83a0649bd22ed9be26b492720cf805e2d48bca57d824a2968a022b785762798ae20e68ea223941936b4944206583d2a0283960b3895e6e09b36318825241d9271037cea62ef983a0d2970e01799226f482ba2ed95f62808192279a426977881e2348fc66cd8f0242588ae03743e73a98bbe0d28822629a0b23f18162425405f0179b823af983a5c3838a0108e128cb83e50f4c8a60b3839631883d1017d83a5c3805e0e2970e60e9be297283e71b79bd9017ceb2a45805e6cd43370c283350f8dbee64c96068fa824a2579a366fe431b00d82050a1cd6e98d41770c680160a199c60f8a3ea66f82f6555864a05d99c2163839267282061e742870c680168fa859666f95560f8a8f667099ca072c28607243e30c6801655583e25a38b52670a3ea66f8bca9138a7a62499c615d9a364c899b10f8c31a00599d23ac81760b382020e6830a02a99c90c6d7960c686425ea431b5e5891a5e7a3ea5e681760e582ce08087421f08e121b497a5088c0ce02c89820504083020808a07a41830888182262831a02843db07a871204542770f6812609d8dde00d83e109dc3da047812600d8ce2334827614582590f8cd9236182590f6c11e5ab40b71ca83ba1bd406777ea1ca8739f32851a1d228380b601943d786d9dea261a1ad0f4ceca13e40a302889a10f3c0a217243bb028885d0e9c0a2250439f02887250e3c0a21af436f02885b50c6c0a20c6434302883410dac0a21b6435f02885410d4c0a2179434702888910cec0a21cd433702884f50ccc0a214943270288a150c7c0a2227431302887210bfc0a21f642f302889110b7c0a217441bf02881bd084c0a208442d702887450afc0a21ad42af02884010a8c0a2689428f0288e7d09fc0a20e9427702888bd098c0a222a425f02894b9096c0a21c5422b0288549088c0a23c2421b0289d9d081c0a23684203028869d07ac0a21ea41b70289a5d06bc0a2a5941ab02885d5069c0a2a1e41a30289dbd067c0a29b64183028a6dd05fc0a27bf416f02891d105ac0a21be41630289c85056c0a27b941530289c89053c0a2723414b0289f35051c0a27ce4143028a19d04fc0a23ba41370289f4904bc0a23f5411b0289da9045c0a241e4113028a00103ec0a273f40f30289d65038c0a280140df0289d01035c0a21ff40d3028a1a5033c0a286840cb0289f3d031c0a274940c30289e0902ec0a27c440b30289de502bc0a2797409f0288801025c0a21fc4087028835a22887fd01ec0a223f822615440772d4833501cc43e0d74067121806501bd4620059325018c7420af81264a5403b0e39dfe8fa82ce49b8062005858200e8db61ec40630288d2e542920e543869e1d08346310403b0f092421d082cd00cc0a238840076f995fa6499bd24e89711000c0a2001800287c803a0f09dfe366803100ec0a2001801603ea6e654640330288006160820e3059fa1001c0a200c800686a800287c803a784822208b9fa27d18a3e016c0a205481b25af809619a907900ec0a200e808200c800629fa0b247c84d215b403b0288032001a1aa000a1f27d1854a0868f7e7e84033028800686aa1ea08d9f4608a9fa208e80dd001c0a2000a1f200e9e12370800687b400f02890a5001c0a20169fa203080068538c82003800287c865201880327d1a0c2420816287580728478fd601b8c3691d8f4640191521378cce25a83ba04e40730288592132a18618382f1003c0a2000a1f200c9f46001a14e11b800e8478dc6370a1ea90382329499e12830832a033405b02880327d18002016a1f1018c0a200c9f46000a1f2184803a78484ca3f5880a7e8805b08790a900ec0a200c9f46000a1f208c90a900cc0a2000a1f237080a200c9e1200ea11e098800287c8daa8618006853a1ee82c80a21218ae63fd88362f983d242d9fa100ec4c602e403309880827f4aa69003c0a2000a1f211e8dc287b400700180a20008dc687c4007028800287c80e27848ca687a822619c9fa1000c03a2b3800218484c60184003028803a87a80620019f4601c800208c80ae784400302880720189d060169e1202280028538076129839ea07a1aa5d88b5a19181a6a1b400302880620169e1200c80021328119000c0a20169e120019f4600c806286a86021ae904641090123dc8e1e000800e13486ee067405b02880067d1803a87a803201880ea0168086853807a86a89b225a89828baa1e101ec0a2018859201ea185021c0a201c80067d1803a00c8062358807686a85921279e2e1919762861954e9da8cae187816a87582ee02188b635b956d021c0a200ea1ea87b80621fd82fd01dc0a201c800600e80320188d621a2854a080865a01d860687583b28304077))) (q (q (ReplayFast.packedGroup 6 0x2d483a22928b9e035893210f823e1d780966e188225ab406f29e87b201b8a7a2f5807201d83b200ea5ee002406f29e80768c9a40ea408dea2f28af65ab889601b407329e8dea3638d0601da326903a90201783b601c8bca9308af62d480de06b83ea0de889631a806d037c0ea29e80768c9805e9039dfe24c843e08f875e24d809651286c901cca7a37a8bd62f28af62bf8072037a65a29340df2a58c1e2fd8d8e29183a214b8ba9025ca6a072407329e8bca2d4a4c201da326903a90201783b603a9dfe01c80de219809503ac12696d409f02780d61ba88cd022d16213b817501dc08a01da0b21f3408b5ab808a03a8dba36780f305a834202d40eb29e866637a408b022831e5ab40df2a580b723896ad01dca7a01d832a1c2407729ea40e9699fd5019c30e47c401301d96ae2118e3600482a68fa9322069813a09b806627580f27439d6e75e8362283881e60f40678fa81a60a9819600581de019966e0c198862a8811101dd6ae2118e3600482a638c8e12065827600d8ce21ab830e02d83ba07a825a32885de1df922a0e98b1a0ada2fe4c8803a92583ae0ea827e01989d61fe8cfa0ef881e9219b8d019c016077880e60d4013019a3ea00440675ab87862118e8e04ba3ea5ab884638c827600d9fe2008d3220cc8535004c05e1e18b5e0bd96ae2118e32065827607b878203780ea1ac841a0e980223db9d724c880161a5817610f88c20ed83d60198dc601d86ce1b0810a78a9e2674a9e1a0049dc503ad6ae1e0878609d812e4c8843a5ab878207b8786065827605d80de4c8843e2308589037c78605d819609d83c28bfa3ea913824a4c8805e2328c160838072042832a75340bf0f3817d021c06a34782ea14d4077184859101bc182274805d016d82a0059b89015cb9e04f404f01b8016013805a77f8075013c05601b80165fd808621880be0378a7e01787765458946013a8ee0d382d203a40df01b801601d40bf01b801601d80de02f8d62015806e00597f602181e61dda6364458ff25459a623d280eb099a32a60540df01b80161dd8a6254540bf015806e00597f602181e61dda40e279879a2eba3ea017894629785ae2418b22441910a4398aaa284856a263408701b80165e180de01d406f581984a01b808664c406f01b83c65c7a3ea612877606380566b8805e45f81ca1e6a40e29e805a02ac1da2b685bd01bd84a92a879a01b805a2f38776017818e29e899501bc776612a4aa1e68bb20159ae2330805e001828a0c09c09015c05601b81a9015c7061dd803a277805a279a3ea0178126015826601b80162ed818e70283e2913971e46083e61e696ae1e5825e0d9865e0e0405b61e80166fe405701680aa612868a6fb8bb602f993222890da0ae971e5819bfa063a3ea017828a2cc81061e69a462ce89022b0a3923af9322015813d02fc0aa612838a58180871ec9bee2ed8a7a29f9bfa01785460809c01016c0be005a4660f080be0059bee049805a9199c0a063808627b9bfa03f9932228867e144a0b27ca8f027c5408702f80166fb818e0498086016a46670281c603a99320cf80fea2d9bfa3c08a7a86e40eb07180be0059bee04980869199c0a22890da07f971e6fe80ea2799a224518a2e0178f0229fa1b103ac18e3e490ea07ca3d29b29fb601781c603a89022d28a7e790a42903fcb125f0408702f80168fa917d016c0be0059bee016a46602199323679bfa15d83c103be3ea017408702f80166fb858203b8a6202140ef016a0b202f80166fb819a0499f1e36d8ebe04f40873679bf9016c0be0059bee3679bfa36481261448d6201b96060638a62a3199320d688a202180fe3b383ea08a805a09a40bf61280ab005a46601dc1de622400702f9dfe06480de01780060f2825201d803a0b9819602a879a03b845e55d9b4204281d102ac03a08092ba02a400706480de00182534d580aa64b400777f8192001807751480aa6fd40070178946064803a0b980de4e8800655d8b9a311820203a82b609c80761e9400777fa3fe00142030638b1224190eaa384193037819201741d31de8175064d83e77f98422798a5e2519772065984a540a85611791166008ff28caa80a6079a625f840df8e2a44e065879102fc03608040630428175017c06249c805e00580de60892fe02f8eb268f97e60e683360b34063037805e0059822017803a02f9dfe28081d6a728fea40e884e0e280de3ac82ce018839a3588d9a140862e6ba40bf02f805e0059861037d32202f805e00598626149dfe9198a0221097e649c8862140950502fc1de017d26e60e805e6f69bd206380be2578b26386aa629b3883207440bf037992202fa44e5c340bf0179bda60e811e0bd82a60649b361df80be04e82be074d3226e0419360e805e6f6944291b8e1228a405f2ce8a8e0649be20379922017983a51081d20bb8796097a8f60c99bd22808e7a97d830289e868a1a48ca25ab8ddd074c0de648a44e51082061e4419360e94420649bda02ac2ce0b7830a) (ReplayFast.packedGroup 6 0x6d18bb62798d6e02980f6755405317a88ce076809e0b8805268c400703b80aa001800a015400725a801600140ab00e80163bd800a6f98a6a063806a25a85ea02a83c647096be92a9bf6036a57502ac0160029be60639b3e2228e5602985ea30580720cfa9a60b491dea2d8fe6180a46901ac016023800a01a80aa6ff9b3e6f980a6395888a8fa805e2cc80ae6fda40e296803a0638a065e38fae3ee91e23e78f0614a890d02bc0160029be6025803902ac08e00580aa6ce9bf2395888a0298d6e3c191ea8f7808902ac06a03b803a06380a901ac08e00280165b8972201a971602994c203b40a73a880930038399023c01601b408b8fa80ba00e40532228886073402f949831a00b87929498c768ba8b3e10283de01087ae693404300382d500be5261bc84c600b83de0298c76102a5268ba86f2010a996019808a01482ce08a8e2e1dea47a0248d1ea77808d024c0a69498042a6580661ce8ddd023ca761da40539a583161bc84a2a65873a01983de9fb967a2cf8052055815e51f85ee25498b63278ddd022e4aa949406700396ad010c322949902602986f28ba802e019878612884c602ba69a010878602b877a0038eb23af80d6339866e1988b561f28039019e5261bc90260f7802e003829613180661738845019c00e02d8166035402f023836a00b8c6e2ad82aa903402f211a0aa26ba40e2ac400f00b800e019884604f8eba3af922a0f6402f003808a0248d1214c801e00b80be8fa813102fc00e0228092344853202f832a2f440bf2d28b5244c409382c806605a8c6a236800d022c00e02f806682c808a82c806605a80f2147809206783420038db609da3ea002804e01781721dc8cc61fb81760bc84ba4444093372a0b2019800e206808b0328091003c066003808a04f88463ae8ebe1c4873e0f6408b003806608a868e003806608a81ea0e3813e2118eb60d58c720c9801e105807f335872d003c07e3528d52003803a019803620c88268fa800a047805e82c80f203790c21daa40e372808a11180d101fc00e20988328fa800a047807e037c05e00e984260f832e153984614f8391034c17601386a6042881102fcc6a236406718484c604980ca02f8452019813d02fe0b202f40cfa00801698840cb032805e00e8a6629a800a0b69be5032ca5a8f940c32ce810629889e632d80b24428f9a43ca91e286890e358875902ecb7601740b36618fc294482f902bc95604a80e61e440a325186e5027d76a00598e901edb1a00597fd003e0b2003404b5fb80166b6401b29f805d003c04a003812e02881261a3400f00380a23748019012c852028401b373809d003c0a20068002184a0b200380c616184c6046400f82c80a2184801a003804a82c80a2184846e00680021a385ea18c863618f863a056814a04d837e02b404b82c80a2184803a006821601e84c60ce804a18e908220288ee037407b006a0b2028800e184401b02881263748dce01e81baa40a7ba0068b4a4f284ae11840a382c803a09f80a208a81660fc40a300e827e02e80a205a884a0d18089028c03a02c80a203e822e05440a300e80c202c80ba372839e29f805e8ba80a2261822e05140c300e8c6a09f8d12059874a0d58532198800a0d4835a95f841d02cc0b203186aa14240a302c80a203440bb03080ca033823202e40cb08e822e03240c302c80c208d80c501ec07a027836e903a52501ec176027812601ea40e0da801a007800a082407b027830e00e8126903a0b2949807a03a81be0ce822608780c503ae7ba007842501ec07a02f40df00e818a095854d035d6ae08a40b72018039028c986050409f27480a2017407757e81065c4407364a80165df406f8fa800501ad65e0059711019d42a02d405761f80166ff400b002a25a017400b25a86d6015800a01b811604ba0b201940571b58a7a903800a01b812e29e8056952809a25385fd018c03a018805d015e8d2017800a01b8116049812e77f8a7a93080562f2a5e204f804e2bd8b523af8a4e292968682c908237083720ed810205d8932331823e0789d75002c00a0f7806e29e88460e68c721bf400b29e806e002806a14e8852378880a08a406b29e806e2f28af60158a4d002ca7a930a3ea01a807227c803a01d84da133855600240773178cea3aa8c96295407329ea4be293406b29e80722f28b522f58dc23638d82317806e29183de0f281f60e885e201a855608a40731b580728fa8c5e29ea4c201b822a1338cea015a6f501cca7a01b9216379406f29e806e36c89be2158a7a01b8db22f589be01c83b29039dfe23292ce5ab8ebe2f2874a2bd8a4a2e8809e06d407329e806e2f289c629e894a01b8db229e8bca2bd8a4a2e88b9e2bc807202d80d501cca7a01b8bca2bc8db22bd8a4a2e789f6896805e903a902373803a01c82225aba0b20a3816d01ce9025ab82a282c835e05a8312235836210b876d01bddfe29e80768c9805e903a90202880ea01b8dba26f859e2f5908200e83b62f2a4c21ec8af6)) (q (ReplayFast.packedGroup 5 0xe8126025818e9649add01dc17a02980b601daa620134083027802901dc03a005800609d9ad6002807627582a60208a6200680e102dc006005823e09d9add029c00a00e80b691380a502dc78a0068b2202780aa5278029029c0164a981fa6fd40970058126016408b8ca8029021c10e2cc8cc6774824d020c00600596ce6b780966b5407b38480a901dc276012c006012405b6b5800660f40533728346020a20900ac08600a8052081804d014c06e01481de01d8086903801a2cc803a04182f61b7800a016808a298981e0018bb606380ba691890229482720298f923eb8fc6090812290781c609e8079029c08601d803a903801a0418b32022981e2ed800a016818e69189022948272001806e0149a22a478d6603081062cc9a462428a62279a49202d90d643890e624f800e28682b217c4087022803a01b805201d80be077981e02580ed01dc07601b805101dc076006878a0214077021800a0168946022a44e029807a3bd803a01d8b561c640a702181de00280a6022805a03180be2a0a44e6078bb600e80760a685a9031c086607800602e802a00e854664183c606140bf60b80166e340bb5f780166b140b7299870d02bc00e0bf4013003801102ac066211409f0039321023c96a24b408b6e1801660940875bd801659440774a0990501cd716005966101adbf20059871018c9225c8405f6d1801660640536e5801660d402b50880164bb400701d8062014808e002807200594526f9806a1e885ea23281c2001800e8fa839a5ab805e3ae88460b2820e00aa55a6fd89067e9407701a8052023800a0158ea601880722f080166f985ea07097160dd86de6fd406b014800e00293220164063002a3ea014a44e00e8016281805e5c59be606380966fd8b9231380c621a88324c8405301a8176014a3ea00e81da063869a018406b003806a00185ea4c8a3ea5ab839a0c382ae0dc821a211838e3ad852e0ff8cd60e18e42313a86a37786de08a8c2a021406f00382dd01ac052001803a076818e1df81761a6a3ea018c03a2988062017824692085ad014c03a00180160239bf2014800e4c8a3ea022a44e6e1805e44580761ed8a6610494aa013877e05d4053005808e6fc82e20cf927603b4007005806e01a8b528d185ea0018a1e00e820e02a809e07382e201480a629f94c201740ab17a8006287820e233803a00580aa2218f4a3faa3de02b9bf235b80a647740af0768a6216f801a7ea40ab001803a0cf81da0059b3a) (ReplayFast.packedGroup 4 0xe81960158026018802a075a44e073402b00b8196077806a002805615e85ae00a807b441a26e01e938d00bc1960778026018806a00e800a0158a6200682764228782083875227a88ce7ea402703b81de065857a009802b0818059009c03a07781964888069008e46600a401f00b806602581a20498e16023801e0098b3a00880a5025c1ea045809a882407f0148a6201c4003000886d01dc00242c4073000984101bc002600405b0009885014c00260f404b00097f9010c002611403f000965500cc002613401700097e1004c0025dc400738f807e010400301d8016000805a0048b3a0038036025806602a8bca1e5825e010872e0848cd63268176a0d82620148031000c0062ed80122ce800a03b806602780922f2802a3a8803a296834a207818e2b180023f18fce00f814e05890962fa89fe01c8282171403f0048b3a03ba64e06c803e02b400700480360818b3a003800a2f4806e019809e02480aa00e83c61e5825e20b802a0e1818e001881e2318b56049872e05282128828675001c006005804a15198d102bc0122cea6720a787e229440a79a1a64e04b401300480772078081004c036001801601d80aa00480ee019809e0b0802a20b834a31c80ae))))) (q (q (ReplayFast.packedGroup 3 0x1808605d402703b800e009803e006801200c800a01c805200e9a36020401b002800e01c80520e28076422a4aa006804201e85ad009c0ee007c00a0038072014803a01f85ae041910a01e80422ce80b1003c00a00e81de009804e003806602480aa03b82ce0208eb63ae857a01a805600a85ae442911601e8aaa3fc805a8f1a4aa2ce87961da81760078cd60c38006a728a52377832208481ce30a8dae148402b009804e03b803a07780660b3806a29a800a015857a02a8e120248eb608681c607581da073804a913a396018805e03382c60118086016800605d4027077800a) (ReplayFast.packedGroup 2 0x38052002807200e8022a02806e393802600fa44e00481d60b488720284027001800a003807200e93a2007801207188b9001c00e002803a009800209d80ee0038026071800a01c803a0758012913803e000803200d805201f804e392806602480aa0868eb6384a39601b82c60118042)) (ReplayFast.packedGroup 1 0x3b8006065804e002800e01c805200e8022000801616b801e445803e3fc801a004845e698808a01b402300181960138b2e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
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
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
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
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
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
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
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
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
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
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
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
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1848:=zu 35 0 [33,39,43] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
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
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2644:=zu 51 0 [49,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  intro h16 h26 h64 h72 h78 h90 h92 h96 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u112 (R u109 (zu 45 1 [44,47,61] (by decide)) 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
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
  have good : Claims4 f s32342 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 4 (by decide)),(zp false [9,29,33] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z922,(zp true [26,35] [16] 1 0 (by decide)),Z922,Z922⟩,⟨Z1517,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1517,Z1517⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z158,(zb 38 0 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z158⟩,⟨Z1064,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u72 72) u78 78) u96 96),Z1064,Z1064⟩,⟨Z1731,(zp true [14,26,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.2.2.1,(zp false [29,30] [40] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z347 u72 72),(R (zp true [31] [16,32] 0 1 (by decide)) u96 96),(zp false [30,39,51] [] 0 0 (by decide)),(R Z347 u72 72)⟩,⟨Z1155,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u72 72) u96 96),Z1155,Z1155⟩,⟨Z1950,(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),Z1950,Z1950⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u26 Z1313 26),(zp true [11,28,41] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨bk107.1.2.2.1.2.1,(zp true [22,38,41] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3220 64),(zp false [5,20,51] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 1 (by decide)),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.1⟩,⟨Z968,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z968,Z968⟩,⟨Z1572,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1572,Z1572⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 42 3 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1097,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z1097,Z1097⟩,⟨Z1784,(zp true [14,35,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R Z2757 u56 56),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [7,31] [16] 1 0 (by decide)) u72 72) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1179,(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),Z1179,Z1179⟩,⟨Z2035,(zp true [21,28,35] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R Z2996 u90 90),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [14,21] [16] 1 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R Z1384 u28 28),(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3325,(zp false [5,29,51] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 28 1 (by decide)),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.2⟩,⟨Z996,(zp true [35,62] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1588,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1588,Z1588⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,23] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z256,(zb 51 5 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z256⟩,⟨Z1113,(R (zp true [7,21,35] [] 0 0 (by decide)) u72 72),Z1113,Z1113⟩,⟨Z1850,(zp true [19,21,35] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2816 120),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u26 Z471 26),(R (zp true [7,62] [32] 0 0 (by decide)) u72 72),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1199,(zp true [11,14,38] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [21,35,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3052,(zp false [5,9,30] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z696,(zp true [14,59] [32] 0 0 (by decide)),Z696,Z696⟩,⟨(R u92 Z1449 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3382,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 4 (by decide)),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.2⟩,⟨Z1025,(R (zp true [7,11,21] [] 0 0 (by decide)) u72 72),Z1025,Z1025⟩,⟨(R Z1620 u96 96),(zp true [14,21,59] [] 0 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨Z2644,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2644,Z2644⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(zb 59 2 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1135,(R (zp true [7,26,35] [] 0 0 (by decide)) u72 72),Z1135,Z1135⟩,⟨Z1882,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1882,Z1882⟩,⟨(R u120 Z2873 120),(zp false [3,18,29] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u120 Z1234 120),(zp true [11,21,59] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2203 u110 110),(zp true [22,26,62] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z776 u111 111),(R (zp true [21,37] [16] 0 0 (by decide)) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1490,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [28,38,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3439,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 18 2 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.1⟩,⟨(R Z931 u90 90),(zp true [26,38] [16] 1 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1521,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1521,Z1521⟩,⟨bk113.1.2.1.1.1,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z162,(zb 38 4 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),Z162⟩,⟨Z1070,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u72 72) u78 78),Z1070,Z1070⟩,⟨Z1749,(zp true [14,28,38] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z351 u72 72),(R (R (zp true [7,13] [32] 0 0 (by decide)) u72 72) u78 78),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1160,(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),Z1160,Z1160⟩,⟨Z1964,(zp true [21,22,41] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2946,(zp false [3,29,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z592,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z592,Z592⟩,⟨(R u26 Z1317 26),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk107.1.2.1.2.2.1,(zp true [22,41,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z3260 u111 111) u128 128),(zp false [5,23,29] [] 0 0 (by decide)),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 24 1 (by decide)),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R u65 Z34 65)⟩,⟨Z980,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z980,Z980⟩,⟨Z1576,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1576,Z1576⟩,⟨bk113.1.2.2.1.1,(zp true [41,59,62] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 44 2 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1101,(R (zp true [7,19,28] [] 0 0 (by decide)) u72 72),Z1101,Z1101⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u126 (R u120 Z2771 120) 126),(zp false [3,6,39] [] 0 0 (by decide)),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [7,37] [32] 0 1 (by decide)) u72 72) u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1184,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1184,Z1184⟩,⟨(R Z2046 u111 111),(zp true [21,28,59] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk43.2.2.1.2.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [14,31] [16] 0 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1390 92),(zp true [11,41,59] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp true [26,35,41] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨Z3337,(zp false [5,30,53] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 29 1 (by decide)),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.1⟩,⟨Z1005,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z1005,Z1005⟩,⟨Z1592,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1592,Z1592⟩,⟨bk113.2.1.2.2.1,(zp false [5,30] [40] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z263,(zb 53 3 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),Z263⟩,⟨Z1122,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),Z1122,Z1122⟩,⟨Z1859,(zp true [19,21,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u120 Z2820 120),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u26 Z478 26),(zp true [11,14] [32] 0 1 (by decide)),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1204,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z1204,Z1204⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u92 Z3093 92),(zp false [5,9,54] [] 0 0 (by decide)),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [19,21] [16] 1 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3392,(zp false [6,20,54] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 0 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u92 Z1029 92),(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1627,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1627,Z1627⟩,⟨(R u120 Z2659 120),(zp false [17,29] [40] 1 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z308,(zb 59 5 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z308⟩,⟨Z1142,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),Z1142,Z1142⟩,⟨Z1886,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1886,Z1886⟩,⟨(R u120 Z2882 120),(zp false [3,18,54] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1258 26),(zp true [11,22,41] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [21,59] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1497,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1497,Z1497⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,⟨Z3455,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 0 (by decide)),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨Z936,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z936,Z936⟩,⟨Z1527,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1527,Z1527⟩,⟨(R u113 Z2521 113),(zp true [35,41,59] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z167,(zb 41 0 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),Z167⟩,⟨Z1083,(R (zp true [7,14,22] [] 0 0 (by decide)) u72 72),Z1083,Z1083⟩,⟨Z1771,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1771,Z1771⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,5,24] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z359,(R (zp true [7,21] [16] 1 0 (by decide)) u72 72),Z359,Z359⟩,⟨Z1164,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u72 72) u102 102),Z1164,Z1164⟩,⟨Z2006,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z2006,Z2006⟩,⟨(R Z2967 u62 62),(zp false [3,30,51] [] 0 0 (by decide)),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u92 Z603 92),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u26 Z1327 26),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3271 64),(zp false [5,23,51] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 25 4 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.2⟩,⟨Z985,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z985,Z985⟩,⟨Z1580,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1580,Z1580⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,23] [46] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 10 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1105,(R (zp true [7,19,38] [] 0 0 (by decide)) u72 72),Z1105,Z1105⟩,⟨bk107.1.2.1.1.1,(zp true [14,38,62] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2787,(zp false [3,9,23] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,41] [32] 0 0 (by decide)) u72 72),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1188,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨Z2053,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z2053,Z2053⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1394 92),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3353,(zp false [5,39,54] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 31 2 (by decide)),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),bk65.1.2.2.2.1.1⟩,⟨(R u92 Z1017 92),(zp true [38,41] [16] 1 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1612,(zp true [14,21,22] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.2.1.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z269,(zb 54 1 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),Z269⟩,⟨Z1126,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u72 72) u96 96),Z1126,Z1126⟩,⟨Z1870,(zp true [19,22,41] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2828,(zp false [3,17,20] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,26] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1212,(zp true [11,21,22] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2175,(zp true [21,41,59] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3105,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨Z752,(zp true [21,26] [16] 1 0 (by decide)),Z752,Z752⟩,⟨Z1466,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨bk109.1.2.1.1.2,(zp true [28,35,59] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3397,(zp false [6,29,53] [] 0 0 (by decide)),Z3397,Z3397⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 35 5 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u92 Z1033 92),(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R (R Z1646 u16 16) u28 28),(zp true [14,22,62] [] 0 0 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u120 Z2672 120),(zp false [20,29] [40] 1 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z318,(zb 62 0 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z318⟩,⟨Z1146,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u72 72) u102 102),Z1146,Z1146⟩,⟨Z1890,(zp true [19,35,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2889 120),(zp false [3,20,39] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1280,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1280,Z1280⟩,⟨bk43.1.2.2.1.1,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(zp false [5,17,54] [] 0 0 (by decide)),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [22,28] [32] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1506,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1506,Z1506⟩,⟨bk49.1.1.1.2.1,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3462,(zp false [9,17,24] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 5 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨Z959,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z959,Z959⟩,⟨(R u26 Z1536 26),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 41 4 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),(R Z189 u72 72)⟩,⟨Z1093,(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),Z1093,Z1093⟩,⟨(R Z1779 u102 102),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2744,(zp false [3,5,39] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z366,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),Z366,Z366⟩,⟨Z1175,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z1175,Z1175⟩,⟨Z2021,(zp true [21,26,41] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u126 Z2983 126),(zp false [3,33,51] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1371,(zp true [11,35,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.1.2.2.1,(zp true [26,28,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3319,(zp false [5,24,30] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 26 2 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.1⟩,⟨Z990,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z990,Z990⟩,⟨Z1584,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1584,Z1584⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 48 5 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1109,(R (zp true [7,21,22] [] 0 0 (by decide)) u72 72),Z1109,Z1109⟩,⟨Z1841,(zp true [19,21,22] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R Z2809 u56 56),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,(R (zp true [7,59] [32] 0 0 (by decide)) u72 72),Z459,Z459⟩,⟨Z1193,(zp true [11,14,21] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u112 Z2080 112),(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z692 u16 16),(zp true [14,38] [32] 0 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1404,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1404,Z1404⟩,⟨bk45.1.2.2.1.2.2,(zp true [26,38,59] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3373,(zp false [6,9,29] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 11 (by decide)),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.2.2⟩,⟨Z1021,(zp true [38,62] [32] 0 1 (by decide)),Z1021,Z1021⟩,⟨Z1616,(zp true [14,21,35] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨Z2626,(zp false [9,29] [40] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(zb 57 0 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1131,(R (zp true [7,22,59] [] 0 0 (by decide)) u72 72),Z1131,Z1131⟩,⟨Z1877,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1877,Z1877⟩,⟨(R u120 Z2867 120),(zp false [3,17,39] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1222,(zp true [11,21,35] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z2179,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z2179,Z2179⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z758,(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),Z758,Z758⟩,⟨Z1477,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨bk45.2.1.2.1.2.2,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3433,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z147,(zb 37 2 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z147⟩,⟨Z1042,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u72 72) u78 78),Z1042,Z1042⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z340,(zb 62 5 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z340⟩,⟨Z1150,(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),Z1150,Z1150⟩,⟨bk109.1.1.2.2.2.1,(zp true [19,38,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2893,(zp false [3,23,39] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1302 u90 90),(zp true [11,26,59] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk107.1.2.2.2.2.1,(zp true [22,35,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(zp false [5,20,29] [] 0 0 (by decide)),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u26 Z894 26),(zp true [22,41] [16] 1 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1513,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1513,Z1513⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u102 102),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3467,(zp false [9,23,30] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 5 (by decide)),(zp false [9,29,39] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z925,(zp true [26,35] [32] 0 1 (by decide)),Z925,Z925⟩,⟨Z1518,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1518,Z1518⟩,⟨bk113.1.1.2.2.1,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z159,(zb 38 1 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),Z159⟩,⟨Z1065,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u72 72) u78 78),Z1065,Z1065⟩,⟨Z1742,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨bk113.2.2.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z348 u72 72),(zp true [59] [16,32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1157,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u72 72) u96 96),Z1157,Z1157⟩,⟨Z1955,(zp true [21,22,35] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,29,33] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u26 Z1314 26),(zp true [11,28,59] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk107.1.2.2.1.2.2,(zp true [22,38,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3237,(zp false [5,20,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 2 (by decide)),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.2⟩,⟨Z969,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z969,Z969⟩,⟨Z1573,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1573,Z1573⟩,⟨bk49.1.2.2.2.2.2,(zp true [38,41,59] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 42 5 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1098,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),Z1098,Z1098⟩,⟨bk43.1.1.2.1.2.2,(zp true [14,35,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2759 u62 62),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z376,(R (R (zp true [7,31] [32] 0 0 (by decide)) u72 72) u96 96),Z376,Z376⟩,⟨Z1180,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1180,Z1180⟩,⟨Z2038,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z2038,Z2038⟩,⟨Z2999,(zp false [3,51,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [14,21] [32] 0 1 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R Z1385 u28 28),(zp true [11,38,41] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.2.1.2.1.1,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3326,(zp false [5,29,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 28 4 (by decide)),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.1⟩,⟨Z999,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z999,Z999⟩,⟨Z1589,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1589,Z1589⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,29] [40] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z258,(zb 53 0 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),Z258⟩,⟨Z1114,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u72 72) u102 102),Z1114,Z1114⟩,⟨Z1853,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2817 120),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z472,(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),Z472,Z472⟩,⟨Z1200,(zp true [11,14,41] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u64 Z3063 64),(zp false [5,9,33] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z697 u16 16),(zp true [14,59] [32] 0 1 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1459 92),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨bk45.1.2.1.2.1,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u96 96) u102 102),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3384,(zp false [6,17,29] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 33 5 (by decide)),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.2⟩,⟨(R u92 Z1026 92),(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1621 u96 96),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2648,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨Z300,(m.conC 8 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z300⟩,⟨Z1138,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u72 72) u102 102),Z1138,Z1138⟩,⟨Z1883,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1883,Z1883⟩,⟨(R u120 Z2876 120),(zp false [3,18,30] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u120 Z1240 120),(zp true [11,21,62] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2204 u110 110),(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u112 Z810 112),(R (zp true [21,37] [16] 1 0 (by decide)) u102 102),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1492,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z1492,Z1492⟩,⟨(R u112 Z2479 112),(zp true [28,41,59] [] 0 0 (by decide)),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3451,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 4 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u1 Z18 1)⟩,⟨Z932,(zp true [26,38] [32] 0 1 (by decide)),Z932,Z932⟩,⟨Z1522,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1522,Z1522⟩,⟨bk113.1.1.2.2.2.1,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z164,(zb 38 5 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),Z164⟩,⟨Z1072,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u72 72) u78 78),Z1072,Z1072⟩,⟨Z1754,(zp true [14,28,41] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.2.2.1.1,(zp false [3,5,17] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z354,(R (R (zp true [7,13] [32] 0 1 (by decide)) u72 72) u78 78),Z354,Z354⟩,⟨Z1161,(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),Z1161,Z1161⟩,⟨Z1965,(zp true [21,22,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u26 Z2956 26),(zp false [3,29,54] [] 0 0 (by decide)),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u92 Z597 92),(R (zp true [13,41] [16] 0 0 (by decide)) u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u26 Z1324 26),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk107.2.1.1.2.1.2,(zp true [22,59,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R Z3261 u111 111) u128 128),(zp false [5,23,30] [] 0 0 (by decide)),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨Z35,(zb 25 0 (by decide)),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z35⟩,⟨Z981,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z981,Z981⟩,⟨Z1577,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1577,Z1577⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,5] [40] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 44 4 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1102,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u72 72) u96 96),Z1102,Z1102⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2773 120),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [7,38] [32] 0 1 (by decide)) u72 72),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1185,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z1185,Z1185⟩,⟨(R Z2047 u111 111),(zp true [21,28,62] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1391 92),(zp true [11,41,62] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.2.1.1.2.2.2,(zp true [26,35,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3339,(zp false [5,30,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 5 (by decide)),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.2⟩,⟨Z1008,(R (zp true [37,62] [16] 0 0 (by decide)) u102 102),Z1008,Z1008⟩,⟨Z1609,(zp true [14,19,41] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,30] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z265,(zb 53 4 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z265⟩,⟨Z1123,(R (zp true [7,21,62] [] 0 0 (by decide)) u72 72),Z1123,Z1123⟩,⟨Z1862,(zp true [19,21,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2821 120),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z489,(zp true [11,21] [16] 1 0 (by decide)),Z489,Z489⟩,⟨Z1206,(zp true [11,19,41] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [21,38,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u92 Z3094 92),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [19,21] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 (R Z1463 u90 90) 92),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨bk109.1.2.2.1.1,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3393,(zp false [6,23,29] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 1 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u92 Z1030 92),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u72 72) u102 102),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u64 Z1629 64),(R (zp true [14,22,37] [] 0 0 (by decide)) u102 102),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2661 120),(zp false [18,20] [40] 1 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z309,(m.conC 0 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z309⟩,⟨Z1143,(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),Z1143,Z1143⟩,⟨Z1887,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1887,Z1887⟩,⟨(R u120 Z2885 120),(zp false [3,20,23] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1260 26),(zp true [11,22,59] [] 0 0 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u96 96) u102 102),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u126 Z3189 126),(zp false [5,17,39] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [21,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1500,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1500,Z1500⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,⟨Z3456,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 1 (by decide)),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨Z941,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z941,Z941⟩,⟨(R u26 Z1530 26),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2522,(zp true [35,41,62] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z176,(zb 41 1 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),Z176⟩,⟨Z1089,(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),Z1089,Z1089⟩,⟨Z1772,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1772,Z1772⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z360,(R (zp true [7,21] [32] 0 1 (by decide)) u72 72),Z360,Z360⟩,⟨Z1166,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u72 72) u102 102),Z1166,Z1166⟩,⟨Z2017,(zp true [21,26,35] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u126 Z2973 126),(zp false [3,30,53] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R u26 Z1330 26) u28 28),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨bk43.2.1.2.2.1.1,(zp true [26,28,38] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),(zp false [5,23,53] [] 0 0 (by decide)),(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 25 5 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.1⟩,⟨Z986,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z986,Z986⟩,⟨Z1581,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1581,Z1581⟩,⟨bk113.1.2.2.2.1,(zp false [3,30] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 48 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1106,(R (zp true [7,19,41] [] 0 0 (by decide)) u72 72),Z1106,Z1106⟩,⟨Z1833,(zp true [14,41,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2801,(zp false [3,9,29] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,41] [32] 0 1 (by decide)) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1189,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z2056,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z2056,Z2056⟩,⟨bk107.2.2.2.1.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [14,37] [16] 1 0 (by decide)) u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1395 92),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk45.1.2.2.2.2.1,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3357,(zp false [5,51,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 31 3 (by decide)),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.1⟩,⟨Z1018,(zp true [38,41] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1613,(zp true [14,21,26] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,23] [40] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z272,(m.conC 3 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z272⟩,⟨Z1127,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u72 72) u102 102),Z1127,Z1127⟩,⟨Z1873,(zp true [19,22,59] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2831,(zp false [3,17,23] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [11,28] [32] 0 1 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1213,(zp true [11,21,26] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2176,(zp true [21,41,62] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z753,(zp true [21,26] [32] 0 1 (by decide)),Z753,Z753⟩,⟨Z1467,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨bk109.2.1.2.1.1,(zp true [28,35,62] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3399,(zp false [6,30,33] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,(zb 36 5 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),Z139⟩,⟨Z1034,(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),Z1034,Z1034⟩,⟨Z1678,(zp true [14,26,28] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨Z2674,(zp false [20,30] [40] 1 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z320,(m.conC 6 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z320⟩,⟨Z1147,(R (zp true [7,28,38] [] 0 0 (by decide)) u72 72),Z1147,Z1147⟩,⟨bk45.1.1.2.2.1,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [3,23,29] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1292,(zp true [11,26,35] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(zp false [5,18,29] [] 0 0 (by decide)),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [22,28] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1507,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1507,Z1507⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3463,(zp false [9,17,29] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 21 3 (by decide)),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.2⟩,⟨Z960,(zp true [28,41] [32] 0 1 (by decide)),Z960,Z960⟩,⟨(R Z1543 u62 62),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨bk49.1.2.1.2.1,(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z190 u72 72),(zb 41 5 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),(R Z190 u72 72)⟩,⟨Z1094,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u72 72) u102 102),Z1094,Z1094⟩,⟨(R Z1780 u102 102),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2753,(zp false [3,5,51] [] 0 0 (by decide)),Z2753,Z2753⟩⟩,⟨⟨Z369,(R (zp true [7,28] [16] 1 0 (by decide)) u72 72),Z369,Z369⟩,⟨Z1176,(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),Z1176,Z1176⟩,⟨Z2022,(zp true [21,26,59] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u126 Z2984 126),(zp false [3,39,51] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z613,(R (zp true [13,62] [32] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨(R Z1381 u28 28),(zp true [11,35,62] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk43.2.2.1.1.1,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3320,(zp false [5,29,30] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 26 4 (by decide)),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.2⟩,⟨Z992,(zp true [35,38] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1585,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1585,Z1585⟩,⟨bk113.1.2.1.2.1,(zp false [5,17] [40] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z244,(zb 51 0 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),Z244⟩,⟨Z1110,(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),Z1110,Z1110⟩,⟨Z1847,(zp true [19,21,26] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R Z2810 u56 56),(zp false [3,9,51] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u26 Z462 26),(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1196,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1196,Z1196⟩,⟨(R u120 Z2081 120),(zp true [21,35,38] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z693 u16 16),(zp true [14,41] [32] 0 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1412,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk45.2.1.1.1.2.1,(zp true [26,38,62] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3375,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 0 (by decide)),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.1⟩,⟨Z1022,(zp true [41,62] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨Z1617,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1617,Z1617⟩,⟨Z2628,(zp false [9,29] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(m.conC 2 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),(R (R Z296 u72 72) u102 102)⟩,⟨Z1132,(R (zp true [7,22,62] [] 0 0 (by decide)) u72 72),Z1132,Z1132⟩,⟨Z1878,(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),Z1878,Z1878⟩,⟨(R u120 Z2869 120),(zp false [3,17,51] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z512,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z512,Z512⟩,⟨(R Z1223 u56 56),(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2195,(zp true [22,26,38] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R Z772 u111 111),(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1487,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1487,Z1487⟩,⟨bk45.2.1.2.1.1,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3434,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z150,(zb 37 3 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),Z150⟩,⟨Z1044,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u72 72) u78 78),Z1044,Z1044⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,26,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z341,(zb 63 0 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z341⟩,⟨Z1152,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u72 72) u96 96),Z1152,Z1152⟩,⟨bk109.1.2.1.1.1,(zp true [19,38,62] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk49.2.2.2.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z565,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),Z565,Z565⟩,⟨(R Z1304 u90 90),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3211,(zp false [5,20,30] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u26 Z900 26),(zp true [26,28] [32] 0 1 (by decide)),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1514,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1514,Z1514⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3488,(zp false [9,24,29] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 18 0 (by decide)),(zp false [9,29,53] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z928,(R (zp true [26,37] [16] 1 0 (by decide)) u102 102),Z928,Z928⟩,⟨Z1519,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1519,Z1519⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z160,(zb 38 2 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),Z160⟩,⟨Z1067,(R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u72 72) u78 78) u102 102),Z1067,Z1067⟩,⟨Z1743,(zp true [14,28,35] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z349 u72 72),(R (zp true [7,11] [32] 0 1 (by decide)) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1158,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u72 72) u96 96),Z1158,Z1158⟩,⟨Z1956,(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),Z1956,Z1956⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u26 Z1315 26),(zp true [11,28,62] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨bk107.1.2.2.1.1,(zp true [22,38,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3255,(zp false [5,20,54] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 23 4 (by decide)),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.2⟩,⟨Z970,(R (R (zp true [31,37] [16] 1 0 (by decide)) u96 96) u102 102),Z970,Z970⟩,⟨Z1574,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1574,Z1574⟩,⟨bk49.1.2.2.2.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 44 0 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1099,(R (zp true [7,19,21] [] 0 0 (by decide)) u72 72),Z1099,Z1099⟩,⟨Z1807,(R (zp true [14,37,38] [] 0 0 (by decide)) u102 102),Z1807,Z1807⟩,⟨(R u126 (R u120 Z2762 120) 126),(zp false [3,6,29] [] 0 0 (by decide)),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [7,31] [32] 0 1 (by decide)) u72 72) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1181,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1181,Z1181⟩,⟨(R Z2043 u111 111),(zp true [21,28,38] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨bk43.2.2.2.2.1.2,(zp false [5,6,9] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [14,22] [16] 1 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1387 92),(zp true [11,38,59] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3327,(zp false [5,29,54] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 28 5 (by decide)),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.2⟩,⟨Z1001,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z1001,Z1001⟩,⟨Z1590,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1590,Z1590⟩,⟨bk49.2.1.1.1.1,(zp false [5,29] [40] 1 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z261,(zb 53 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z261⟩,⟨Z1115,(R (zp true [7,21,38] [] 0 0 (by decide)) u72 72),Z1115,Z1115⟩,⟨Z1856,(zp true [19,21,38] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u120 Z2818 120),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u26 Z473 26),(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1201,(zp true [11,19,21] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R Z3076 u28 28),(zp false [5,9,39] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z724,(zp true [14,62] [16] 1 0 (by decide)),Z724,Z724⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3385,(zp false [6,17,53] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 34 4 (by decide)),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.1⟩,⟨Z1027,(R (zp true [7,11,28] [] 0 0 (by decide)) u72 72),Z1027,Z1027⟩,⟨(R Z1622 u96 96),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R Z2650 u56 56),(zp false [17,20] [40] 1 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z304,(zb 59 3 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),Z304⟩,⟨Z1139,(R (zp true [7,26,38] [] 0 0 (by decide)) u72 72),Z1139,Z1139⟩,⟨Z1884,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1884,Z1884⟩,⟨(R u120 Z2878 120),(zp false [3,18,39] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R (R Z1248 u72 72) u96 96),(zp true [11,22,26] [] 0 0 (by decide)),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R Z2206 u110 110),(zp true [22,28,59] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨bk109.2.2.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (zp true [21,37] [32] 0 0 (by decide)) u102 102),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1493,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1493,Z1493⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(zp true [28,41,62] [] 0 0 (by decide)),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,⟨Z3452,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 5 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.1⟩,⟨(R Z933 u90 90),(zp true [26,41] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u26 Z1524 26),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk113.1.2.1.1.2.2,(zp true [35,38,59] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z165,(zb 39 1 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),Z165⟩,⟨Z1076,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u72 72) u78 78),Z1076,Z1076⟩,⟨Z1755,(zp true [14,28,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z356,(R (zp true [7,14] [16] 1 0 (by decide)) u72 72),Z356,Z356⟩,⟨Z1162,(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),Z1162,Z1162⟩,⟨Z1967,(zp true [21,22,62] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u26 Z2962 26),(zp false [3,30,33] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u26 Z1325 26),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R (R Z3262 u111 111) u128 128),(zp false [5,23,33] [] 0 0 (by decide)),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 25 1 (by decide)),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.2⟩,⟨Z983,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z983,Z983⟩,⟨Z1578,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1578,Z1578⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 44 5 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1103,(R (zp true [7,19,35] [] 0 0 (by decide)) u72 72),Z1103,Z1103⟩,⟨bk107.1.1.2.2.2.2,(zp true [14,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u126 (R u120 Z2775 120) 126),(zp false [3,9,17] [] 0 0 (by decide)),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,41] [16] 0 0 (by decide)) u72 72),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1186,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z2049,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z2049,Z2049⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,6,23] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [14,31] [32] 0 0 (by decide)) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1392 92),(zp true [11,59,62] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.2.1.1.2.2.1,(zp true [26,35,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3351,(zp false [5,33,39] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 31 0 (by decide)),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.1⟩,⟨(R Z1014 u28 28),(R (zp true [37,62] [32] 0 0 (by decide)) u102 102),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1610,(zp true [14,19,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.2.1.1,(zp false [5,33] [40] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z267,(zb 53 5 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),Z267⟩,⟨Z1124,(R (zp true [7,22,26] [] 0 0 (by decide)) u72 72),Z1124,Z1124⟩,⟨Z1864,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1864,Z1864⟩,⟨(R u120 Z2822 120),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z500,(zp true [11,21] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1207,(zp true [11,19,59] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [21,38,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u92 Z3098 92),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u92 Z1464 92) u96 96),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3394,(zp false [6,23,30] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 35 2 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1031,(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),Z1031,Z1031⟩,⟨(R u64 Z1634 64),(zp true [14,22,41] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2665 120),(zp false [20,23] [40] 1 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z310,(m.conC 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z310⟩,⟨Z1144,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u72 72) u96 96),Z1144,Z1144⟩,⟨Z1888,(zp true [19,35,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [3,20,29] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1261 26),(zp true [11,22,62] [] 0 0 (by decide)),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 Z3191 126),(zp false [5,17,51] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [21,62] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1501,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1501,Z1501⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨Z3458,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 2 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨Z957,(zp true [28,35] [32] 0 1 (by decide)),Z957,Z957⟩,⟨(R u26 Z1531 26),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨bk49.1.2.1.2.2.2,(zp true [35,59,62] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z177,(zb 41 2 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),Z177⟩,⟨Z1090,(R (zp true [7,14,28] [] 0 0 (by decide)) u72 72),Z1090,Z1090⟩,⟨Z1777,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1777,Z1777⟩,⟨Z2731,(zp false [3,5,30] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z363,(R (zp true [7,22] [32] 0 1 (by decide)) u72 72),Z363,Z363⟩,⟨Z1167,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u72 72) u102 102),Z1167,Z1167⟩,⟨Z2018,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z2018,Z2018⟩,⟨Z2975,(zp false [3,30,54] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u92 Z608 92),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R u26 Z1333 26) u28 28),(zp true [11,35,38] [] 0 0 (by decide)),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨bk43.2.1.2.1.1,(zp true [26,28,41] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3317,(zp false [5,23,54] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 26 0 (by decide)),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.1⟩,⟨Z988,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z988,Z988⟩,⟨Z1582,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1582,Z1582⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,33] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 48 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1107,(R (zp true [7,19,59] [] 0 0 (by decide)) u72 72),Z1107,Z1107⟩,⟨Z1837,(zp true [14,41,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2804,(zp false [3,9,30] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,59] [16] 0 0 (by decide)) u72 72),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1190,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z2062,(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),Z2062,Z2062⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z677,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z677,Z677⟩,⟨Z1397,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk45.1.2.2.2.1,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3359,(zp false [5,53,54] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,(zb 31 4 (by decide)),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z87⟩,⟨Z1019,(zp true [38,59] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1614,(zp true [14,21,28] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z273,(zb 54 5 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),Z273⟩,⟨Z1128,(R (zp true [7,22,38] [] 0 0 (by decide)) u72 72),Z1128,Z1128⟩,⟨Z1875,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1875,Z1875⟩,⟨Z2833,(zp false [3,17,29] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1215,(zp true [11,21,28] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2177,(zp true [21,59,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z755,(zp true [21,28] [16] 1 0 (by decide)),Z755,Z755⟩,⟨Z1468,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3401,(zp false [6,30,39] [] 0 0 (by decide)),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z141,(zb 37 0 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),Z141⟩,⟨(R u92 Z1035 92),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u72 72) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2678,(zp false [20,33] [40] 1 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z321,(zb 62 3 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z321⟩,⟨Z1148,(R (zp true [7,28,41] [] 0 0 (by decide)) u72 72),Z1148,Z1148⟩,⟨Z1913,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1913,Z1913⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [3,23,30] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1293,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1293,Z1293⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [22,35,37] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),(zp false [5,20,23] [] 0 0 (by decide)),(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1509,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2505 49),(R (R (zp true [31,37,41] [] 0 0 (by decide)) u96 96) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(zp false [9,17,57] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 22 3 (by decide)),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.1⟩,⟨Z962,(zp true [28,59] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u126 Z1554 126),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk49.1.2.2.2.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z192 u72 72),(zb 42 0 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),(R Z192 u72 72)⟩,⟨Z1095,(R (zp true [7,14,38] [] 0 0 (by decide)) u72 72),Z1095,Z1095⟩,⟨Z1781,(zp true [14,35,38] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R (R Z2755 u56 56) u62 62),(zp false [3,5,53] [] 0 0 (by decide)),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z372,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72),Z372,Z372⟩,⟨Z1177,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z1177,Z1177⟩,⟨Z2028,(zp true [21,26,62] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2986,(zp false [3,39,53] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z618,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z618,Z618⟩,⟨(R Z1382 u28 28),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3321,(zp false [5,29,33] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 26 5 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk1.1.2.2.2.1.1⟩,⟨Z993,(zp true [35,41] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1586,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1586,Z1586⟩,⟨Z2575,(zp false [5,17] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z247,(zb 51 1 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),Z247⟩,⟨Z1111,(R (zp true [7,21,28] [] 0 0 (by decide)) u72 72),Z1111,Z1111⟩,⟨Z1848,(zp true [19,21,28] [] 0 0 (by decide)),Z1848,Z1848⟩,⟨(R Z2811 u56 56),(zp false [3,9,53] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z463,(R (zp true [7,62] [16] 0 0 (by decide)) u72 72),Z463,Z463⟩,⟨Z1197,(zp true [11,14,35] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R u120 (R u112 Z2083 112) 120),(zp true [21,35,41] [] 0 0 (by decide)),(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z694 u16 16),(zp true [14,59] [16] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1447 92),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk45.1.2.2.1.1,(zp true [26,41,59] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3378,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 1 (by decide)),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1023 92),(zp true [59,62] [32] 0 1 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1618,(zp true [14,21,38] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨Z2636,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2636,Z2636⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(zb 59 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1133,(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),Z1133,Z1133⟩,⟨Z1879,(zp true [19,28,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2870 120),(zp false [3,17,54] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R Z1224 u56 56),(zp true [11,21,38] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2201,(zp true [22,26,41] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z773 u111 111),(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1488,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1488,Z1488⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [28,38,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3436,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z152,(zb 37 4 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),Z152⟩,⟨Z1045,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u72 72) u78 78),Z1045,Z1045⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,26,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.2.1.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk49.2.2.1.2.2.2,bk49.2.2.1.2.2.2⟩⟩,⟨⟨Z343,(zb 63 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z343⟩,⟨Z1153,(R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u72 72) u96 96) u102 102),Z1153,Z1153⟩,⟨(R Z1939 u102 102),(zp true [19,41,62] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨bk113.2.2.2.1.2.2,(zp false [3,24,30] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1305 u90 90),(zp true [11,28,35] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk107.2.1.1.1.1,(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3213 64),(zp false [5,20,33] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z906,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z906,Z906⟩,⟨Z1515,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1515,Z1515⟩,⟨bk113.1.1.1.1.2.2,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3489,(zp false [9,24,57] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 18 1 (by decide)),(zp false [9,29,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R Z930 u90 90),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u26 Z1520 26),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk113.1.1.2.1.1,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z161,(zb 38 3 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),Z161⟩,⟨Z1068,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u72 72) u78 78),Z1068,Z1068⟩,⟨Z1744,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1744,Z1744⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,5,9] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [7,13] [16] 1 0 (by decide)) u72 72) u78 78),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1159,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u72 72) u102 102),Z1159,Z1159⟩,⟨Z1962,(zp true [21,22,38] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2942,(zp false [3,29,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u26 Z1316 26),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨bk107.1.2.1.2.2.2,(zp true [22,41,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R Z3258 u111 111) u128 128),(zp false [5,23,24] [] 0 0 (by decide)),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 23 5 (by decide)),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.1⟩,⟨Z971,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),Z971,Z971⟩,⟨Z1575,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1575,Z1575⟩,⟨bk49.1.2.1.1.2.2,(zp true [38,59,62] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 44 1 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨Z1100,(R (zp true [7,19,22] [] 0 0 (by decide)) u72 72),Z1100,Z1100⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u126 Z2769 126),(zp false [3,6,30] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [7,35] [32] 0 1 (by decide)) u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1182,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1182,Z1182⟩,⟨(R Z2044 u111 111),(zp true [21,28,41] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1388 92),(zp true [11,38,62] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp true [26,35,38] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨Z3328,(zp false [5,30,39] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 29 0 (by decide)),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.1⟩,⟨Z1002,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z1002,Z1002⟩,⟨Z1591,(zp true [14,19,21] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,29] [46] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z262,(zb 53 2 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),Z262⟩,⟨Z1121,(R (zp true [7,21,41] [] 0 0 (by decide)) u72 72),Z1121,Z1121⟩,⟨Z1858,(zp true [19,21,41] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u120 Z2819 120),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1203,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u92 Z3087 92),(zp false [5,9,53] [] 0 0 (by decide)),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [14,62] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨(R u45 Z2312 45),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3388,(zp false [6,20,29] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 34 5 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1028,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u72 72) u96 96),Z1028,Z1028⟩,⟨(R Z1623 u96 96),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R Z2651 u56 56),(zp false [17,23] [40] 1 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z307,(zb 59 4 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),Z307⟩,⟨Z1140,(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),Z1140,Z1140⟩,⟨Z1885,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨(R u120 Z2879 120),(zp false [3,18,51] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [11,62] [32] 0 1 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u26 Z1255 26),(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨bk43.1.2.2.2.2.2,(zp true [22,28,62] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [21,59] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1494,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1494,Z1494⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(zp true [28,59,62] [] 0 0 (by decide)),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨Z3454,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 19 3 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.1⟩,⟨(R Z934 u90 90),(zp true [26,62] [32] 0 1 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u26 Z1525 26),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨bk113.1.2.1.1.2.1,(zp true [35,38,62] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z166,(zb 39 2 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),Z166⟩,⟨Z1082,(R (zp true [7,14,21] [] 0 0 (by decide)) u72 72),Z1082,Z1082⟩,⟨Z1756,(zp true [14,28,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z357,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),Z357,Z357⟩,⟨Z1163,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u72 72) u102 102),Z1163,Z1163⟩,⟨Z1996,(zp true [21,26,28] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u26 Z2966 26),(zp false [3,30,39] [] 0 0 (by decide)),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z602,(R (zp true [13,41] [32] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨(R u26 Z1326 26),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2242,(zp true [26,28,35] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R Z3263 u111 111),(zp false [5,23,39] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 25 2 (by decide)),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.1⟩,⟨Z984,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z984,Z984⟩,⟨Z1579,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1579,Z1579⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,23] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 4 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1104,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u102 102),Z1104,Z1104⟩,⟨bk107.1.1.2.2.2.1,(zp true [14,38,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u126 Z2778 126),(zp false [3,9,20] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z429,(R (zp true [7,41] [16] 1 0 (by decide)) u72 72),Z429,Z429⟩,⟨Z1187,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z1187,Z1187⟩,⟨Z2050,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z2050,Z2050⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,6,29] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1393 92),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.2.2.1.1.1,(R (zp true [26,37,38] [] 0 0 (by decide)) u102 102),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3352,(zp false [5,39,53] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 31 1 (by decide)),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.2⟩,⟨Z1016,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z1016,Z1016⟩,⟨Z1611,(zp true [14,19,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,53] [40] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z268,(zb 54 0 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z268⟩,⟨Z1125,(R (zp true [7,22,28] [] 0 0 (by decide)) u72 72),Z1125,Z1125⟩,⟨Z1866,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1866,Z1866⟩,⟨(R u120 Z2823 120),(zp false [3,17,18] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [11,22] [32] 0 1 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1209,(zp true [11,19,62] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2155,(zp true [21,38,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R Z3099 u128 128),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z750,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z750,Z750⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨bk109.1.2.1.2.1,(zp true [28,35,41] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3395,(zp false [6,23,39] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 35 3 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u92 Z1032 92),(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u64 Z1640 64),(zp true [14,22,59] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u120 Z2671 120),(zp false [20,24] [40] 1 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z315,(m.conC 7 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z315⟩,⟨Z1145,(R (zp true [7,28,35] [] 0 0 (by decide)) u72 72),Z1145,Z1145⟩,⟨Z1889,(zp true [19,35,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R (R u120 Z2888 120) u128 128),(zp false [3,20,30] [] 0 0 (by decide)),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1270,(zp true [11,26,28] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u126 Z3202 126),(zp false [5,17,53] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [22,26] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1503,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1503,Z1503⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3460,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 4 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨Z958,(R (zp true [28,37] [16] 1 0 (by decide)) u102 102),Z958,Z958⟩,⟨Z1533,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1533,Z1533⟩,⟨bk49.1.2.2.1.1,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z188 u72 72),(zb 41 3 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),(R Z188 u72 72)⟩,⟨Z1091,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u72 72) u96 96),Z1091,Z1091⟩,⟨(R Z1778 u102 102),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2734,(zp false [3,5,33] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z365,(R (zp true [7,26] [16] 1 0 (by decide)) u72 72),Z365,Z365⟩,⟨Z1172,(R (zp true [7,38,41] [] 0 0 (by decide)) u72 72),Z1172,Z1172⟩,⟨Z2020,(zp true [21,26,38] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u126 Z2978 126),(zp false [3,33,39] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u92 Z610 92),(R (zp true [13,62] [16] 0 0 (by decide)) u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1360,(zp true [11,35,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.1.2.2.2,(zp true [26,28,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3318,(zp false [5,23,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 26 1 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.2⟩,⟨Z989,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z989,Z989⟩,⟨Z1583,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1583,Z1583⟩,⟨bk113.2.1.1.1.1,(zp false [5,9] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 48 4 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1108,(R (zp true [7,19,62] [] 0 0 (by decide)) u72 72),Z1108,Z1108⟩,⟨Z1840,(zp true [14,59,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2807,(zp false [3,9,33] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z455,(R (zp true [7,59] [16] 1 0 (by decide)) u72 72),Z455,Z455⟩,⟨Z1191,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨(R Z2072 u56 56),(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z688,(zp true [14,38] [16] 1 0 (by decide)),Z688,Z688⟩,⟨Z1403,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1403,Z1403⟩,⟨bk45.2.1.1.1.1,(zp true [26,38,41] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3372,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,(zb 31 5 (by decide)),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),Z88⟩,⟨(R u92 Z1020 92),(zp true [38,62] [16] 1 0 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1615,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1615,Z1615⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(m.conC 9 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),(R (R Z294 u72 72) u78 78)⟩,⟨Z1129,(R (zp true [7,22,41] [] 0 0 (by decide)) u72 72),Z1129,Z1129⟩,⟨Z1876,(zp true [19,26,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2839,(zp false [3,17,30] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1218,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z1218,Z1218⟩,⟨Z2178,(zp true [22,26,28] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z756,(zp true [21,28] [32] 0 1 (by decide)),Z756,Z756⟩,⟨Z1471,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨bk45.2.1.2.2.1,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3432,(zp false [6,30,54] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,(zb 37 1 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),Z146⟩,⟨Z1038,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u72 72) u78 78),Z1038,Z1038⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [14,26,35] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2681,(zp false [20,51] [40] 1 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z323,(zb 62 4 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z323⟩,⟨Z1149,(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),Z1149,Z1149⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [3,23,33] [] 0 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1301 u90 90),(zp true [11,26,41] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2225 43),(zp true [22,35,59] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R Z3209 u110 110) 126),(zp false [5,20,24] [] 0 0 (by decide)),(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨Z883,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),Z883,Z883⟩,⟨Z1510,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1510,Z1510⟩,⟨bk113.1.1.1.2.1,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3465,(zp false [9,23,29] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 0 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.1⟩,⟨Z967,(zp true [28,62] [32] 0 1 (by decide)),Z967,Z967⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z193 u72 72),(zb 42 2 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),(R Z193 u72 72)⟩,⟨Z1096,(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),Z1096,Z1096⟩,⟨(R Z1782 u102 102),(zp true [14,35,41] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [3,5,54] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (zp true [7,31] [16] 0 0 (by decide)) u72 72) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1178,(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),Z1178,Z1178⟩,⟨Z2032,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z2032,Z2032⟩,⟨(R u126 Z2989 126),(zp false [3,39,54] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [14,19] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1383 u28 28),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3322,(zp false [5,29,39] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 0 (by decide)),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.1⟩,⟨Z995,(zp true [35,59] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1587,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1587,Z1587⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z251,(zb 51 4 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z251⟩,⟨Z1112,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u72 72) u96 96),Z1112,Z1112⟩,⟨Z1849,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1849,Z1849⟩,⟨(R u120 Z2815 120),(zp false [3,9,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z466,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),Z466,Z466⟩,⟨Z1198,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z1198,Z1198⟩,⟨(R u120 (R u112 Z2092 112) 120),(zp true [21,35,59] [] 0 0 (by decide)),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,⟨Z3047,(zp false [5,9,29] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R Z695 u16 16),(zp true [14,59] [16] 1 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1448 92),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk45.1.2.1.2.2.2,(zp true [26,41,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3380,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 33 2 (by decide)),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk1.2.1.1.1.2.2⟩,⟨(R u92 Z1024 92),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u72 72) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1619 u96 96),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2642,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z2642,Z2642⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zb 59 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),(R (R Z298 u78 78) u102 102)⟩,⟨Z1134,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u72 72) u96 96),Z1134,Z1134⟩,⟨Z1881,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1881,Z1881⟩,⟨(R u120 Z2872 120),(zp false [3,18,23] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u120 Z1231 120),(zp true [11,21,41] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2202 u110 110),(zp true [22,26,59] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R Z775 u111 111),(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1489,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),Z1489,Z1489⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [28,38,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3437,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z156,(zb 37 5 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Z156⟩,⟨Z1063,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u72 72) u78 78),Z1063,Z1063⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,26,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.2.1.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z346,(zb 63 3 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z346⟩,⟨Z1154,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u72 72) u96 96),Z1154,Z1154⟩,⟨Z1949,(zp true [21,22,26] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1312 26),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3216 64),(zp false [5,20,39] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z921,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z921,Z921⟩,⟨Z1516,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1516,Z1516⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3491,(zp false [9,29,30] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
