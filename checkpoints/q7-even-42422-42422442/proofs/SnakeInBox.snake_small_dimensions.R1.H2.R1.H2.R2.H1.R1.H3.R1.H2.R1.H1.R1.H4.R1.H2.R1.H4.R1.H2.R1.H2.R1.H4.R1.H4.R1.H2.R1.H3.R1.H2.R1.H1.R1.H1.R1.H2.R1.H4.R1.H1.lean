import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s22582 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483584058) (lf 90117) (lf 90117)) (node (lf 792726454291169416) (lf 8264961092519480180776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724066449) (lf 1071979318001647654) (lf 114912724066449) (lf 114912724066449)) (lf 113643491687329514818043960)) (node (node (lf 2885787659) (lf 6863008529720864587792) (lf 2885787659) (lf 2885787659)) (node (lf 1482805) (lf 116556554731566) (lf 1482805) (lf 1482805)) (node (lf 14564270233) (lf 8707709954294892953608) (lf 14564270233) (lf 14564270233)) (lf 3227941)) (node (node (lf 10403094675) (lf 112160387203096) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 9150593969139103825978) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892515) (lf 9002812830075578630164) (lf 1892515) (lf 1892515)) (lf 3473755)) (node (node (lf 10478164998020038606868) (lf 136347764326428) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8560262142083443769480) (lf 1004417075240370184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 792724797640802342) (lf 1941613) (lf 1941613)) (lf 13087244316))) (node (node (node (lf 872488965) (lf 14228676692) (lf 872488965) (lf 872488965)) (node (lf 15906201741) (lf 1008898683830009896) (lf 15906201741) (lf 15906201741)) (node (lf 102762089264516544363790356) (lf 1004410480854859824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846315707)) (node (node (lf 9731940491) (lf 123154966773776) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864341) (lf 837768495059386420) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728715) (lf 6936768482219049484300) (lf 1728715) (lf 1728715)) (lf 3424565)) (node (node (lf 810731505810817156) (lf 86864505847836) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114292407) (lf 136352864600136) (lf 17114292407) (lf 17114292407)) (node (lf 7852564517) (lf 127554489745446) (lf 7852564517) (lf 7852564517)) (lf 3285391)) (node (node (lf 1466531) (lf 810734802667208734) (lf 1466531) (lf 1466531)) (node (lf 100344237589254090412032012) (lf 1062972117002059788) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017663206) (lf 8560226090190170095654) (lf 139654017663206) (lf 139654017663206)) (lf 13087604776))) (node (node (node (lf 1105927) (lf 684626311284719632) (lf 1105927) (lf 1105927)) (node (lf 61026184060971) (lf 900819985864507438) (lf 61026184060971) (lf 61026184060971)) (node (lf 103367511432038938879508502) (lf 1062965523153518652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523849849)) (node (node (lf 711647915559436422) (lf 8264852997332330070040) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 130851414065166) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 12282224791) (lf 123151745138716) (lf 12282224791) (lf 12282224791)) (node (lf 117111478853765) (lf 123159127523406) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 15570108472) (lf 16577798375) (lf 16577798375)) (lf 3506559)) (node (node (lf 1035927981128999074) (lf 112160789856286) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 61028197556239) (lf 1004399483859370004) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329169461) (lf 1044949469739221048) (lf 68727329169461) (lf 68727329169461)) (lf 116559171977262))) (node (node (node (lf 84122371432583) (lf 86871082516496) (lf 84122371432583) (lf 84122371432583)) (node (lf 167129056083984) (lf 1008916274136809518) (lf 167129056083984) (lf 167129056083984)) (node (lf 8120901717) (lf 96766150443016) (lf 8120901717) (lf 8120901717)) (lf 3408153)) (node (node (lf 10035389073414974177288) (lf 8264952076524132401176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136297) (lf 9150593966940080570422) (lf 66524279136297) (lf 66524279136297)) (node (lf 1013431976714764496) (lf 1071934784022183950) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539279)) (node (node (lf 118757524684948) (lf 102262903357468) (lf 118757524684948) (lf 118757524684948)) (node (lf 1646665) (lf 1144037459111149664) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 7674593222366639472676) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 918841536568459288)) (node (node (lf 26940786647049) (lf 1116979577328959518) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412365) (lf 1004393987374891044) (lf 53331750412365) (lf 53331750412365)) (lf 16712130803) (lf 98966986260532)))) (node (node (node (node (lf 1204357) (lf 954873085252239432) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 109962437656616) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 941365585509941392) (lf 1004406082405629994) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905708437736)) (node (node (lf 9597722763) (lf 9150404794865009737744) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 123153624596526) (lf 64325255864371) (lf 64325255864371)) (node (lf 761883) (lf 6936615359831718608908) (lf 761883) (lf 761883)) (lf 3211559)) (node (node (lf 1220629) (lf 113259898847256) (lf 1220629) (lf 1220629)) (node (lf 1423205656064114740) (lf 12483264570) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1990851) (lf 9002893894868871446548) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 1302559) (lf 9371702681051725103134) (lf 1302559) (lf 1302559)) (node (lf 13893214411) (lf 1004380791624548364) (lf 13893214411) (lf 13893214411)) (node (lf 13429788191944845590604) (lf 801731996895559718) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 918841536971112478))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 12684927117) (lf 139649252048936) (lf 12684927117) (lf 12684927117)) (node (lf 9003002018649834406084) (lf 1099000916437008432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8389615677)) (node (node (lf 13758505101) (lf 9664692240) (lf 13758505101) (lf 13758505101)) (node (lf 64324987297813) (lf 112162266251316) (lf 64324987297813) (lf 64324987297813)) (node (lf 1663131) (lf 936825693676175372) (lf 1663131) (lf 1663131)) (lf 3424567)) (node (node (lf 954862087250813060) (lf 92362064068636) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 565315) (lf 113263388508236) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 103365502009386) (lf 15638241477) (lf 15638241477)) (lf 3408249)) (node (node (lf 10773348921001831055364) (lf 8264961087021922041886) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130305886871693) (lf 1004392886386851854) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983758) (lf 801737494453698608) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1144006675268616232))) (node (node (node (lf 11208302727) (lf 684626316519211024) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 1116992771199516718) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777815) (lf 1062972120760156228) (lf 1777815) (lf 1777815)) (lf 211114689265784)) (node (node (lf 927828394321764486) (lf 6715371531134182948888) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437233557518980268054) (lf 1144013269855338548) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14832804045) (lf 747675607227482126) (lf 14832804045) (lf 14832804045)) (lf 3375433)) (node (node (lf 31337759301641) (lf 1008905279020367900) (lf 31337759301641) (lf 31337759301641)) (node (lf 7822338331541218279556) (lf 139651802185806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 114361826410556) (lf 16040911015) (lf 16040911015)) (lf 878301992559493136)) (node (node (lf 1384489) (lf 9150512888952648220702) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 14161330214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641205973) (lf 8707908141265799938108) (lf 136905641205973) (lf 136905641205973)) (lf 1335342))) (node (node (node (lf 92919001325701) (lf 92368640737296) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879653521) (lf 1144024264971190318) (lf 11879653521) (lf 11879653521)) (node (lf 6510288921) (lf 6125057697579801018376) (lf 6510288921) (lf 6510288921)) (lf 3440925)) (node (node (lf 10035389090457605734408) (lf 8264961083723387158552) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524279119897) (lf 139650191573046) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 90169885884436) (lf 843877) (lf 843877)) (lf 3473749)) (node (node (lf 1269787) (lf 13690830876) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485877768) (lf 1144050653250683000) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 6936768495413189017636) (lf 7449976939) (lf 7449976939)) (lf 107212585271320)) (node (node (lf 57727112224777) (lf 837761893560336424) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412305) (lf 1044957720103157796) (lf 53331750412305) (lf 53331750412305)) (lf 16577880247) (lf 954870335600754742)))) (node (node (node (node (lf 1204359) (lf 954875282128011340) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 8265069178910537269288) (lf 15772115115) (lf 15772115115)) (node (lf 696403) (lf 1062972119015325738) (lf 696403) (lf 696403)) (lf 136905574121688)) (node (node (lf 13624500363) (lf 9150422809263519252496) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 17046683694) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827037) (lf 96766418878476) (lf 1827037) (lf 1827037)) (lf 3244331)) (node (node (lf 46732801187861) (lf 9150593950447406153752) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107381) (lf 1144016568390221882) (lf 12685107381) (lf 12685107381)) (node (lf 7315726437) (lf 103365099356196) (lf 7315726437) (lf 7315726437)) (lf 3514795)) (node (node (lf 1288081172555022350) (lf 1116979577059917854) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1679437) (lf 1004393985764278284) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 936839987327336486) (lf 1957999) (lf 1957999)) (lf 13087522846))) (node (node (node (lf 11074084997) (lf 123158389555296) (lf 11074084997) (lf 11074084997)) (node (lf 846773498378748044) (lf 918833285130780718) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 9003002017000365523092) (lf 122608163455032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389369917)) (node (node (lf 43432789811215) (lf 918817891967795224) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573461) (lf 113261777895476) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321749) (lf 8707709956493916209164) (lf 6510321749) (lf 6510321749)) (lf 3440955)) (node (node (lf 1677910023) (lf 11274616860) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 123158993305676) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 130853695766576) (lf 16443547845) (lf 16443547845)) (lf 3375485)) (node (node (lf 12148056197) (lf 7527109338470707314718) (lf 12148056197) (lf 12148056197)) (node (lf 130306960629901) (lf 122605076414478) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662515) (lf 8781496952580097933360) (lf 16443662515) (lf 16443662515)) (lf 102265520603182))) (node (node (node (lf 13356032135) (lf 819734300642738192) (lf 13356032135) (lf 13356032135)) (node (lf 11142049619144025096206) (lf 927843783054671918) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1826967) (lf 1071984269629177960) (lf 1826967) (lf 1826967)) (lf 3350935)) (node (node (lf 26939175854093) (lf 8264898033328603856920) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512780695877238806) (lf 109963377180726) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778271) (lf 8781397854696597929998) (lf 778271) (lf 778271)) (lf 3293515)) (node (node (lf 10330573028832560988180) (lf 837769590141796380) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630279) (lf 14228095060) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 134153036005436) (lf 66527500509225) (lf 66527500509225)) (lf 13087408144)) (node (node (lf 57727112241189) (lf 9150539910550412492830) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 14161412144) (lf 131405532717199) (lf 131405532717199)) (lf 1117027414004498612) (lf 13087244334))) (node (node (node (lf 110512261177481) (lf 1008885487811018768) (lf 110512261177481) (lf 110512261177481)) (node (lf 100617462112403) (lf 954876376337989678) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101272277) (lf 6494001586253917896712) (lf 15101272277) (lf 15101272277)) (lf 3359007)) (node (node (lf 97316510998665) (lf 8264979098121896673304) (lf 97316510998665) (lf 97316510998665)) (node (lf 11585104750433446281242) (lf 109963645616186) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892581) (lf 129752305074196) (lf 1892581) (lf 1892581)) (lf 3408215)) (node (node (lf 3959660571) (lf 13825064988) (lf 3959660571) (lf 3959660571)) (node (lf 128107132035269) (lf 1004392885984198664) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 9002812838871671652388) (lf 16846266603) (lf 16846266603)) (lf 13086605340)) (node (node (lf 57728185999369) (lf 11274666024) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750363153) (lf 1004399485067329574) (lf 53331750363153) (lf 53331750363153)) (lf 9372063017957968363702) (lf 12215148598)))) (node (node (node (node (lf 1597579) (lf 112163273277516) (lf 1597579) (lf 1597579)) (node (lf 11879669901) (lf 8265096200508301541416) (lf 11879669901) (lf 11879669901)) (node (lf 1990867) (lf 116010288349232) (lf 1990867) (lf 1990867)) (lf 8523833403)) (node (node (lf 15944059559941) (lf 9371864802941729341456) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538930286613) (lf 100067638165556) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810587) (lf 129751768203276) (lf 1810587) (lf 1810587)) (lf 3457327)) (node (node (lf 99516071190661) (lf 10201563160) (lf 99516071190661) (lf 99516071190661)) (node (lf 2089147) (lf 116561655005256) (lf 2089147) (lf 2089147)) (node (lf 7852630117) (lf 96768163708966) (lf 7852630117) (lf 7852630117)) (lf 3178861)) (node (node (lf 352291) (lf 7822230222052832739358) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 950362884863918092) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 8560136018197622521894) (lf 69826438094895) (lf 69826438094895)) (lf 92369915854888))) (node (node (node (lf 11074183301) (lf 17046986878) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877562298508) (lf 12080021550) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 680007) (lf 130856849883192) (lf 680007) (lf 680007)) (lf 8523800687)) (node (node (lf 113809185431691) (lf 83571205439512) (lf 113809185431691) (lf 113809185431691)) (node (lf 846776247694688404) (lf 123157382692916) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6241820749) (lf 96766553096206) (lf 6241820749) (lf 6241820749)) (lf 3178813)) (node (node (lf 10671562903) (lf 102258474074140) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 1117004866096398412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 130853829984306) (lf 7449944167) (lf 7449944167)) (lf 3383707)) (node (node (lf 30239724216359) (lf 9150422816960100646942) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132620) (lf 1044957718626762766) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 7674728338052042227762) (lf 2007157) (lf 2007157)) (lf 112161125400622))) (node (node (node (lf 22541666230281) (lf 9663905808) (lf 22541666230281) (lf 22541666230281)) (node (lf 1369121227842846736) (lf 1116994970222805038) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798002143725928598) (lf 6936606350433440595976) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3408145)) (node (node (lf 26939175837705) (lf 837753097467314200) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772813353) (lf 113261912113206) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826975) (lf 7231925395697705566222) (lf 1826975) (lf 1826975)) (lf 3359055)) (node (node (lf 84122774184073) (lf 100063880069148) (lf 84122774184073) (lf 84122774184073)) (node (lf 13490512007) (lf 15033401440) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899593) (lf 134156391448686) (lf 136904835899593) (lf 136904835899593)) (lf 819744752580083736)) (node (node (lf 31338833174537) (lf 1008893186271871006) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125265038) (lf 15571083368) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023543) (lf 918841538447507508))) (node (node (node (lf 7379454313395251101828) (lf 8264952072126085890064) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8929061901273753084066) (lf 1144027563506122798) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101272265) (lf 6936768480020026228744) (lf 15101272265) (lf 15101272265)) (lf 3490079)) (node (node (lf 7674638247921714299016) (lf 9371783742546483036184) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16845856947) (lf 113262180548666) (lf 16845856947) (lf 16845856947)) (node (lf 1876131) (lf 9002749779680795328532) (lf 1876131) (lf 1876131)) (lf 3539287)) (node (node (lf 837756402512576650) (lf 123153624596508) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128107132035209) (lf 1004400582565707784) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 1098968476816965668) (lf 16040943787) (lf 16040943787)) (lf 116559171977244)) (node (node (lf 128104447402121) (lf 810740300225347624) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085573321) (lf 1004417077253636134) (lf 123709085573321) (lf 123709085573321)) (lf 8121131113) (lf 918841538850160698))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087752250) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915957412) (lf 100066832859176) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 123709085556881) (lf 1099000915765919782) (lf 123709085556881) (lf 123709085556881)) (lf 136905775554793)) (node (node (lf 5033271307) (lf 7600878292670588829712) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286643) (lf 1144030862041055278) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711884953) (lf 8781496930589865377800) (lf 16711884953) (lf 16711884953)) (lf 3260709)) (node (node (lf 12013707411) (lf 9150503878454858579992) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 1008908579434659898) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 846758097833099284) (lf 1990891) (lf 1990891)) (lf 3490139)) (node (node (lf 10478164998020038606860) (lf 8264898036627138740254) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663051) (lf 1044957718224109576) (lf 1663051) (lf 1663051)) (node (lf 68726792429645) (lf 6936768496512700645414) (lf 68726792429645) (lf 68726792429645)) (lf 139651063988252))) (node (node (node (lf 2483101701) (lf 116561319788628) (lf 2483101701) (lf 2483101701)) (node (lf 11879620749) (lf 9371954888128416448552) (lf 11879620749) (lf 11879620749)) (node (lf 102762974726248130400632852) (lf 1044957720908464176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846250171)) (node (node (lf 112709673787531) (lf 9150593946049359642640) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661720085) (lf 109963242962996) (lf 33538661720085) (lf 33538661720085)) (node (lf 2056403) (lf 7231925394598193938444) (lf 2056403) (lf 2056403)) (lf 3506485)) (node (node (lf 954846693886673028) (lf 10603446300) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650460467358) (lf 13422788680) (lf 139650460467358) (lf 139650460467358)) (node (lf 6778560549) (lf 129753513033766) (lf 6778560549) (lf 6778560549)) (lf 3482023)) (node (node (lf 1351717) (lf 9371756724247253647390) (lf 1351717) (lf 1351717)) (node (lf 100344827885064449117683724) (lf 1071979316256817164) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877774) (lf 6936768498711723900970) (lf 131407344877774) (lf 131407344877774)) (lf 1116985077504344104))) (node (node (node (lf 2617319431) (lf 6715299469142098378768) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 927841584031383598) (lf 26941189316623) (lf 26941189316623)) (node (lf 1827033) (lf 1062972120223285308) (lf 1827033) (lf 1827033)) (lf 8523849825)) (node (node (lf 7600770206283894702214) (lf 86871619387416) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339772796967) (lf 12080611380) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 134149948997646) (lf 8389369885) (lf 8389369885)) (lf 3178821)) (node (node (lf 12282159239) (lf 376860) (lf 12282159239) (lf 12282159239)) (node (lf 125908377247941) (lf 9150593980134220103758) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 15972810808) (lf 15638257863) (lf 15638257863)) (lf 3244417)) (node (node (lf 1035920284480454790) (lf 918821193724297246) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465414) (lf 122605479067668) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434676557187077582389300) (lf 7674728343549600366652) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 116561319460910))) (node (node (node (lf 92919001325703) (lf 9150296708473952649232) (lf 92919001325703) (lf 92919001325703)) (node (lf 1450153) (lf 13422362670) (lf 1450153) (lf 1450153)) (node (lf 5973385241) (lf 9127264264) (lf 5973385241) (lf 5973385241)) (lf 3424537)) (node (node (lf 82209907429028706310520840) (lf 98966247473176) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 66524279136281) (lf 1008906380411404342) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709958095064) (lf 7674692289463813898254) (lf 123709958095064) (lf 123709958095064)) (lf 3375445)) (node (node (lf 972861642219094152) (lf 13422362652) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 44535120437257) (lf 16644014200) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129196200) (lf 8560036937906308562980) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 954870333587488792)) (node (node (lf 57727649128485) (lf 1144001175227432990) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523155985) (lf 1004399484933111844) (lf 44535523155985) (lf 44535523155985)) (lf 17114800375) (lf 878304194132918326)))) (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (node (lf 10994736874783047434250) (lf 900812292772921384) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1008921229322190992) (lf 1004410480452206634) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 136905708437720)) (node (node (lf 11476770955) (lf 819734305340571664) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834789) (lf 1144037459110920238) (lf 33538661834789) (lf 33538661834789)) (node (lf 680011) (lf 81373255860236) (lf 680011) (lf 680011)) (lf 3227943)) (node (node (lf 29139004497941) (lf 116558433779736) (lf 29139004497941) (lf 29139004497941)) (node (lf 1423205656064065564) (lf 139650460008506) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1990819) (lf 91270471270436) (lf 1990819) (lf 1990819)) (lf 3408225)) (node (node (lf 10551960965571011592206) (lf 837756396002197534) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13758980235) (lf 1004384090159480844) (lf 13758980235) (lf 13758980235)) (node (lf 15906726093) (lf 7674647266661679644710) (lf 15906726093) (lf 15906726093)) (lf 954870333990141982))) (node (node (node (lf 4630814725) (lf 1117015863829921888) (lf 4630814725) (lf 4630814725)) (node (lf 15906349221) (lf 1144006672785571880) (lf 15906349221) (lf 15906349221)) (node (lf 8117540287063797563540) (lf 122607492333618) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389566573)) (node (node (lf 918813498284261508) (lf 139647641436176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 9150503893848021368884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056347) (lf 7231970430594467725324) (lf 2056347) (lf 2056347)) (lf 3506487)) (node (node (lf 1237015) (lf 819747494782369820) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 9371873843126332932172) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 130853293113386) (lf 15638241445) (lf 15638241445)) (lf 3449251)) (node (node (lf 10773348927598900822020) (lf 100066161770526) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912724033677) (lf 1004393985898496014) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852679219) (lf 936845484885475376) (lf 7852679219) (lf 7852679219)) (lf 1144021519011135528))) (node (node (node (lf 13355786375) (lf 711647907975233552) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 100063880069166) (lf 61026049810471) (lf 61026049810471)) (node (lf 2023635) (lf 1044957723055947856) (lf 2023635) (lf 2023635)) (lf 3162371)) (node (node (lf 927828394254614662) (lf 6862945483724127797272) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11437512781245968695334) (lf 8264979114614571089974) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 794719) (lf 6936723447322287325198) (lf 794719) (lf 794719)) (lf 3408201)) (node (node (lf 31337759285257) (lf 12080021532) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412634141899923931268) (lf 1117005965608026190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 127555966140476) (lf 16577781927) (lf 16577781927)) (lf 878304191582781456)) (node (node (lf 26940786663461) (lf 927828392979054622) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967751) (lf 14966636582) (lf 131405666967751) (lf 131405666967751)) (lf 136905641205941) (lf 1597486))) (node (node (node (lf 110511187370117) (lf 756683910557270032) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466419) (lf 927853678659469358) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 6493992579054663139336) (lf 8120901705) (lf 8120901705)) (lf 3473693)) (node (node (lf 79724190736521) (lf 100065759117336) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279021593) (lf 1116992771468492854) (lf 66524279021593) (lf 66524279021593)) (node (lf 876645) (lf 97866467393556) (lf 876645) (lf 876645)) (lf 3490133)) (node (node (lf 2080612379) (lf 1117004865827602460) (lf 2080612379) (lf 2080612379)) (node (lf 99135754527527676485861384) (lf 1004379691844468744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 7674638258362913259556) (lf 7315742763) (lf 7315742763)) (lf 107212987154460)) (node (node (lf 31339370061833) (lf 900812289283047464) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750395977) (lf 1062972118612672548) (lf 53331750395977) (lf 53331750395977)) (lf 17114783975) (lf 1008906383028650038)))) (node (node (node (node (lf 1335431) (lf 954875284275494988) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 113260972589096) (lf 15771984011) (lf 15771984011)) (node (lf 942163) (lf 1071979318270083114) (lf 942163) (lf 942163)) (lf 2056315)) (node (node (lf 7453250302387237781643) (lf 837748703850086416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 136347764326446) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 9395699724) (lf 1810643) (lf 1810643)) (lf 3260715)) (node (node (lf 99516071190675) (lf 1008889887736987672) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548469) (lf 112163608428616) (lf 1548469) (lf 1548469)) (node (lf 7852597349) (lf 127554355527716) (lf 7852597349) (lf 7852597349)) (lf 3539297)) (node (node (lf 999886538786652302) (lf 86869740470302) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 59928551710789) (lf 1004396184787566604) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324303) (lf 1044926379994841126) (lf 69826438324303) (lf 69826438324303)) (lf 89620801880094))) (node (node (node (lf 13221568645) (lf 16644595832) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877965000868) (lf 927840484519739438) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 729159) (lf 122609505796152) (lf 729159) (lf 729159)) (lf 68727329366077)) (node (node (lf 43433863553039) (lf 1008889885857382424) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996881045) (lf 927840487606960180) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321741) (lf 9002893890470824935436) (lf 6510321741) (lf 6510321741)) (lf 3473723)) (node (node (lf 3691192343) (lf 92367298560028) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 11945836594) (lf 16443547813) (lf 16443547813)) (lf 3391869)) (node (node (lf 15369412773) (lf 7822257243650597011486) (lf 15369412773) (lf 15369412773)) (node (lf 8707854109071898132676) (lf 950362884998135822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846348531) (lf 8560226095687728234544) (lf 16846348531) (lf 16846348531)) (lf 107214866432046))) (node (node (node (lf 1122313) (lf 837748699420655632) (lf 1122313) (lf 1122313)) (node (lf 11142328842871013425166) (lf 954865381221548078) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 2023623) (lf 1099005867393450088) (lf 2023623) (lf 2023623)) (lf 3244301)) (node (node (lf 44531361898509) (lf 92369177608216) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388647) (lf 900819989354315830) (lf 12282388647) (lf 12282388647)) (node (lf 1843423) (lf 9002758783581515202574) (lf 1843423) (lf 1843423)) (lf 3375437)) (node (node (lf 84628054252196339615170568) (lf 1008906378532012060) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 5302198343) (lf 139652204838996) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004648) (lf 134153572876356) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 107212048400400)) (node (node (lf 31339370061863) (lf 954849990743326750) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297862) (lf 14966718512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1117027414004367540) (lf 139648916504622))) (node (node (node (lf 110512261243017) (lf 9664053264) (lf 110512261243017) (lf 110512261243017)) (node (lf 133602945179827) (lf 13825065006) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564368585) (lf 6936723444023752441864) (lf 14564368585) (lf 14564368585)) (lf 3408159)) (node (node (lf 114910844559501) (lf 102264782405656) (lf 114910844559501) (lf 114910844559501)) (node (lf 11585104750433446215706) (lf 112162668904506) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925349) (lf 134150351650836) (lf 1925349) (lf 1925349)) (lf 3424599)) (node (node (lf 3959676955) (lf 113258019799068) (lf 3959676955) (lf 3959676955)) (node (lf 114912455598217) (lf 1004393985495842824) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 846766893926121508) (lf 15906726091) (lf 15906726091)) (lf 107214866432028)) (node (node (lf 97318121824421) (lf 1144006672784932904) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858317001) (lf 122606687027238) (lf 114912858317001) (lf 114912858317001)) (lf 2039929) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 13826023502) (lf 1335443) (lf 1335443)) (node (lf 15906250923) (lf 116559507521576) (lf 15906250923) (lf 15906250923)) (node (lf 1728659) (lf 122607358115888) (lf 1728659) (lf 1728659)) (lf 17114816755)) (node (node (lf 42333143965709) (lf 113259361976336) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524332597) (lf 819754096549871668) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827019) (lf 134149814779916) (lf 1827019) (lf 1827019)) (lf 3178801)) (node (node (lf 117108257235077) (lf 139648178307096) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499295) (lf 954873080487510088) (lf 1499295) (lf 1499295)) (node (lf 7315693637) (lf 97867675353126) (lf 7315693637) (lf 7315693637)) (lf 3244397)) (node (node (lf 1351843) (lf 8264952079822667284510) (lf 1351843) (lf 1351843)) (node (lf 59928820162573) (lf 1004406080392364044) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485263) (lf 8707709970787567370278) (lf 140203773485263) (lf 140203773485263)) (lf 810740302842593320))) (node (node (node (lf 13221666949) (lf 17047249022) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877964951692) (lf 98964368425006) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 679959) (lf 134155384815672) (lf 679959) (lf 679959)) (lf 14093884496544902529118)) (node (node (lf 113810124972175) (lf 711652307095502872) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675319574692) (lf 9150593965840568942644) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389369941) (lf 97866064740366) (lf 8389369941) (lf 8389369941)) (lf 3277117)) (node (node (lf 10268893319) (lf 109955994992668) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 1144026463994871884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 134152364916786) (lf 7047274535) (lf 7047274535)) (lf 3408255)) (node (node (lf 88859811084653856798556166) (lf 837756400431480862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 1062972117136277518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727597867093) (lf 1044938474622779448) (lf 68727597867093) (lf 68727597867093)) (lf 112163272884270))) (node (node (node (lf 40133852274697) (lf 79173158928400) (lf 40133852274697) (lf 40133852274697)) (node (lf 167129056133160) (lf 102262903357486) (lf 167129056133160) (lf 167129056133160)) (node (lf 1777753) (lf 78074452492296) (lf 1777753) (lf 1777753)) (lf 3457297)) (node (node (lf 44531361882121) (lf 10200924184) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813337) (lf 116560447045686) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843297) (lf 8781451897892126474254) (lf 1843297) (lf 1843297)) (lf 3408207)) (node (node (lf 119307280490633) (lf 1008908577555300380) (lf 119307280490633) (lf 119307280490633)) (node (lf 15503843527) (lf 139653010145376) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 6494001601647080685604) (lf 136904835899561) (lf 136904835899561)) (lf 878301993096364056)) (node (node (lf 57728185999399) (lf 136350046027806) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 15839518828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523817079) (lf 1008913530995081268))) (node (node (node (lf 7379454317793767399558) (lf 98965710602256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8929043885775664726162) (lf 1008922871206674478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950553) (lf 8560081958509419560968) (lf 16711950553) (lf 16711950553)) (lf 3522847)) (node (node (lf 936845489248256136) (lf 7527172385566955733016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9224218816401005428890) (lf 927843786141843514) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925351) (lf 6272640663966070390804) (lf 1925351) (lf 1925351)) (lf 3359067)) (node (node (lf 33537050976269) (lf 16643981340) (lf 33537050976269) (lf 33537050976269)) (node (lf 8560262142083443769540) (lf 122604673761288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846250155) (lf 8560136017098110894116) (lf 16846250155) (lf 16846250155)) (lf 116561319460892)) (node (node (lf 128104984289445) (lf 9371756729744811786280) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912858284177) (lf 1044926379995062310) (lf 114912858284177) (lf 114912858284177)) (lf 8121131065) (lf 954870335869190202))))) (node (node (node (node (node (lf 1106053) (lf 107214866972730) (lf 1106053) (lf 1106053)) (node (lf 1044931881915941000) (lf 8264979106917989695528) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 123709085524113) (lf 1004399485335765034) (lf 123709085524113) (lf 123709085524113)) (lf 136905641238745)) (node (node (lf 2885804043) (lf 8264961079325340647440) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579237) (lf 15033172014) (lf 31339638579237) (lf 31339638579237)) (node (lf 761931) (lf 78074720927756) (lf 761931) (lf 761931)) (lf 3326245)) (node (node (lf 12013723795) (lf 918817895189413912) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810909) (lf 9371954898024021098554) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 1098959680723943444) (lf 1925315) (lf 1925315)) (lf 3539291)) (node (node (lf 85837127663780156267462668) (lf 92369580261406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5302231115) (lf 1062972116733624328) (lf 5302231115) (lf 5302231115)) (node (lf 1639378441399517284) (lf 7674638259462424887334) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 756694358199435294))) (node (node (node (lf 2483134469) (lf 1144030866671910996) (lf 2483134469) (lf 2483134469)) (node (lf 15906250917) (lf 136350717116456) (lf 15906250917) (lf 15906250917)) (node (lf 102762974726246480931749908) (lf 1062972119417978928) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1144052310303654074)) (node (node (lf 13758472331) (lf 1008885489690476560) (lf 13758472331) (lf 13758472331)) (node (lf 64325524299813) (lf 9150485879449511854132) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728667) (lf 846753699786588172) (lf 1728667) (lf 1728667)) (lf 3359031)) (node (node (lf 954862087250813074) (lf 1116979577059786780) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548465) (lf 139651399532616) (lf 1548465) (lf 1548465)) (node (lf 15906709733) (lf 130853024677926) (lf 15906709733) (lf 15906709733)) (lf 3228021)) (node (node (lf 10773132748219717271556) (lf 7527091324072197799966) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 100344827939109294114947084) (lf 1099000914021089292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017663182) (lf 846770192461004842) (lf 139654017663182) (lf 139654017663182)) (lf 92369916493864))) (node (node (node (lf 2617368583) (lf 6862873421732043227152) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 954863182198259758) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777863) (lf 1071979319478042684) (lf 1777863) (lf 1777863)) (lf 8523817057)) (node (node (lf 927820697673220230) (lf 711652312329994264) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339772698647) (lf 139650057355316) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305045) (lf 6125057700878335901710) (lf 15101305045) (lf 15101305045)) (lf 3227973)) (node (node (lf 6715326495144419672198) (lf 8321875996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111747289221) (lf 136353267253326) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 16375513144) (lf 15638257831) (lf 15638257831)) (lf 878288798419763216)) (node (node (lf 8486322021408760414342) (lf 9371864810638310735902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100948774286038799349235726) (lf 1062972117538930708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641320661) (lf 8707746011679214305340) (lf 136905641320661) (lf 136905641320661)) (lf 123156241842222))) (node (node (node (lf 110511187370119) (lf 711647914283483152) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879653521) (lf 1117002666804314158) (lf 11879653521) (lf 11879653521)) (node (lf 6510288969) (lf 103363220307976) (lf 6510288969) (lf 6510288969)) (lf 3375389)) (node (node (lf 10035389090457605750796) (lf 810731504132325400) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638497305) (lf 136351656640566) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709958095056) (lf 8560136005003482988558) (lf 123709958095056) (lf 123709958095056)) (lf 3391829)) (node (node (lf 118757524684936) (lf 109959484866588) (lf 118757524684936) (lf 118757524684936)) (node (lf 99135754527527676485877828) (lf 139654620758136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020815994978472) (lf 6936741473815424745508) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 10939990040)) (node (node (lf 31338833158153) (lf 810740295393460264) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412361) (lf 122606552809508) (lf 53331750412361) (lf 53331750412361)) (lf 16712130791) (lf 918841538581725238)))) (node (node (node (node (lf 1597573) (lf 109964250021960) (lf 1597573) (lf 1597573)) (node (lf 10994736881380117200906) (lf 112161460944936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1008921229322158224) (lf 1004417077522071594) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1121531563521933528)) (node (node (lf 10403045515) (lf 8264979093723850162192) (lf 10403045515) (lf 10403045515)) (node (lf 33538661834773) (lf 16643981358) (lf 33538661834773) (lf 33538661834773)) (node (lf 614427) (lf 90169349013516) (lf 614427) (lf 614427)) (lf 3162411)) (node (node (lf 46731190542357) (lf 954846692208443416) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107381) (lf 1116994970491748410) (lf 12685107381) (lf 12685107381)) (node (lf 8929278100447367282850) (lf 97867541135396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993)) (node (node (lf 1288081172555055126) (lf 1008893184392413214) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 15772278987) (lf 9395920908) (lf 15772278987) (lf 15772278987)) (node (lf 15906676941) (lf 8707664934791293583398) (lf 15906676941) (lf 15906676941)) (lf 1008913529518686238))) (node (node (node (lf 9463472261) (lf 1117015865977405536) (lf 9463472261) (lf 9463472261)) (node (lf 15906152589) (lf 837768490630152238) (lf 15906152589) (lf 15906152589)) (node (lf 9003002018649834406036) (lf 936846585403932722) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8389566525)) (node (node (lf 1171471) (lf 1116971880747565072) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 918833288352202804) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956932425629850) (lf 7674692288364302270476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359035)) (node (node (lf 1677910035) (lf 837761893560287260) (lf 1677910035) (lf 1677910035)) (node (lf 1614019) (lf 116561923440716) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 97868346441776) (lf 16443613413) (lf 16443613413)) (lf 3187075)) (node (node (lf 12148088997) (lf 9150404802561591132190) (lf 12148088997) (lf 12148088997)) (node (lf 130306155323533) (lf 1004396184921784334) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 1044931877552980016) (lf 16577896691) (lf 16577896691)) (lf 98966985670702))) (node (node (node (lf 11208351879) (lf 79167924437008) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 1144014369366392878) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827015) (lf 1071979320820219984) (lf 1827015) (lf 1827015)) (lf 3252619)) (node (node (lf 1187857) (lf 7527028270378879615000) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 102266795671606) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 778319) (lf 7231871352502177021966) (lf 778319) (lf 778319)) (lf 3424585)) (node (node (lf 10330428896601853558792) (lf 1116991671687872540) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 129754989428796) (lf 15503777959) (lf 15503777959)) (lf 918841536031588368)) (node (node (lf 31338833174565) (lf 9371873817837565493278) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858267791) (lf 14161362986) (lf 114912858267791) (lf 114912858267791)) (lf 136905641074869) (lf 136350381572142))) (node (node (node (lf 92919001391241) (lf 9371702673355143708688) (lf 92919001391241) (lf 92919001391241)) (node (lf 32439284441139) (lf 13690830894) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973286937) (lf 6936714436824497684488) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 97316511015049) (lf 819738703387082776) (lf 97316511015049) (lf 97316511015049)) (node (lf 1531963) (lf 1144014369366966326) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 9932570644) (lf 876647) (lf 876647)) (lf 3539285)) (node (node (lf 1946378259) (lf 112158508154908) (lf 1946378259) (lf 1946378259)) (node (lf 128107132035271) (lf 1004380791356112904) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 8560081973902582349860) (lf 7449960491) (lf 7449960491)) (lf 92369915805724)) (node (node (lf 57728186064937) (lf 927833887449923624) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388905489) (lf 1071979317867429924) (lf 44535388905489) (lf 44535388905489)) (lf 17114783927) (lf 1008913531129298998)))) (node (node (node (node (lf 1597575) (lf 13691543628) (lf 1597575) (lf 1597575)) (node (lf 1053944578863022218) (lf 927833890537193512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1745107) (lf 1099000916034355242) (lf 1745107) (lf 1745107)) (lf 8523849851)) (node (node (lf 1155085) (lf 109960827043856) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 1144050653250650158) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 103363488743436) (lf 1810635) (lf 1810635)) (lf 3309867)) (node (node (lf 117108257235091) (lf 9371954879332323426328) (lf 117108257235091) (lf 117108257235091)) (node (lf 1532087) (lf 9371864833728054919240) (lf 1532087) (lf 1532087)) (node (lf 7047258181) (lf 134151425392676) (lf 7047258181) (lf 7047258181)) (lf 3342691)) (node (node (lf 303139) (lf 6715425577628246376478) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 1004399483322499084) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324271) (lf 7231970444888118886438) (lf 69826438324271) (lf 69826438324271)) (lf 107212987924510))) (node (node (node (lf 10000375941) (lf 1335420) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280492531852) (lf 954862082686615598) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 974937) (lf 127558314950712) (lf 974937) (lf 974937)) (lf 114852565098911132447113276)) (node (node (lf 43433863667727) (lf 10200776728) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460757) (lf 116560312827956) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389402717) (lf 81373390077966) (lf 8389402717) (lf 8389402717)) (lf 3506491)) (node (node (lf 3691241495) (lf 1144006672784883740) (lf 3691241495) (lf 3691241495)) (node (lf 46734412161093) (lf 13691224140) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 103366038880306) (lf 15369543845) (lf 15369543845)) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 8264979101420431556638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8117504253868195217548) (lf 1004406080526581774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 936846584397103154) (lf 16577880243) (lf 16577880243)) (lf 109962102112302))) (node (node (node (lf 13745036271623) (lf 927820693310242832) (lf 13745036271623) (lf 13745036271623)) (node (lf 1450033) (lf 1008908577555300398) (lf 1450033) (lf 1450033)) (node (lf 1630359) (lf 1099008066416705644) (lf 1630359) (lf 1630359)) (lf 3293453)) (node (node (lf 26939175854089) (lf 756688308603781144) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282290327) (lf 112162400469046) (lf 12282290327) (lf 12282290327)) (node (lf 1827023) (lf 6936741461720796839950) (lf 1827023) (lf 1827023)) (lf 3391821)) (node (node (lf 10330573028832560988168) (lf 12214255644) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13893181639) (lf 1117009264142909524) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 130857722298476) (lf 136904835915977) (lf 136904835915977)) (lf 734173610880778264)) (node (node (lf 26940786663433) (lf 123155906297886) (lf 26940786663433) (lf 26940786663433)) (node (lf 8191291231262545068174) (lf 1826872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1103514964915290292) (lf 139651063988270))) (node (node (node (lf 6198790635083801870468) (lf 79173159075856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 133603213615283) (lf 1117005965339246638) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711885013) (lf 8560036922513145774088) (lf 16711885013) (lf 16711885013)) (lf 3440927)) (node (node (lf 114910844559497) (lf 9150422813661565763608) (lf 114910844559497) (lf 114910844559497)) (node (lf 12550824107) (lf 918836586887086138) (lf 12550824107) (lf 12550824107)) (node (lf 1990885) (lf 6567779561946705330196) (lf 1990885) (lf 1990885)) (lf 3473751)) (node (node (lf 10671579283) (lf 14227767324) (lf 10671579283) (lf 10671579283)) (node (lf 128106595131529) (lf 1004396184519131144) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 936838887815708708) (lf 16846282987) (lf 16846282987)) (lf 112161125400604)) (node (node (lf 97318121824393) (lf 8264952085320225423400) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085573325) (lf 950362886608748582) (lf 123709085573325) (lf 123709085573325)) (lf 8121147497) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 1008922877850550356) (lf 1597587) (lf 1597587)) (node (lf 11476967565) (lf 9371900844932887904296) (lf 11476967565) (lf 11476967565)) (node (lf 1744981) (lf 1004406082808283184) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 9887580933094851559428) (lf 927820696397660176) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339638464533) (lf 8264979113515059462196) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056415) (lf 6936723446222775697420) (lf 2056415) (lf 2056415)) (lf 3211569)) (node (node (lf 117110136316053) (lf 1116976278794076184) (lf 117110136316053) (lf 117110136316053)) (node (lf 2089143) (lf 123158724870216) (lf 2089143) (lf 2089143)) (node (lf 7315693605) (lf 11140530214) (lf 7315693605) (lf 7315693605)) (lf 3260781)) (node (node (lf 1368227) (lf 98966650126366) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 1004410478438940684) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452495) (lf 8781496947082539794470) (lf 140203773452495) (lf 140203773452495)) (lf 918826693899681832))) (node (node (node (lf 13221798021) (lf 139651063988348) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 1144013269854748718) (lf 26941189349415) (lf 26941189349415)) (node (lf 581655) (lf 950367286131720252) (lf 581655) (lf 581655)) (lf 17114816759)) (node (node (lf 113810124955787) (lf 7526983234382605828120) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098981675319574676) (lf 1008905280899776564) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241820701) (lf 103363622961166) (lf 6241820701) (lf 6241820701)) (lf 3309885)) (node (node (lf 12282175639) (lf 112155286683676) (lf 12282175639) (lf 12282175639)) (node (lf 117111747322053) (lf 116562057658446) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 12616958008) (lf 7449927719) (lf 7449927719)) (lf 3441023)) (node (node (lf 88859811120685952352403462) (lf 9371783745845017919518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898083468) (lf 1071979316391034894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727597867061) (lf 1062952873400696888) (lf 68727597867061) (lf 68727597867061)) (lf 113260637044782))) (node (node (node (lf 40134926016521) (lf 711647909048991760) (lf 40134926016521) (lf 40134926016521)) (node (lf 1369121227842846736) (lf 1144016568389681198) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6510288981) (lf 6124958618387998687240) (lf 6510288981) (lf 6510288981)) (lf 3522833)) (node (node (lf 44533509398541) (lf 83571205586968) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524279136309) (lf 954863184882860086) (lf 66524279136309) (lf 66524279136309)) (node (lf 12986944728738600517712) (lf 846754799298215950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440975)) (node (node (lf 84122707067016) (lf 12482723868) (lf 84122707067016) (lf 84122707067016)) (node (lf 13893165191) (lf 1117015861212676192) (lf 13893165191) (lf 13893165191)) (node (lf 136904835670185) (lf 747687701855387684) (lf 136904835670185) (lf 136904835670185)) (lf 878304192119652376)) (node (node (lf 57727112241161) (lf 10604216350) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 15973736558) (lf 1712209) (lf 1712209)) (lf 8121147447) (lf 12080930868))) (node (node (node (lf 7379454317793767399556) (lf 9150395787665754980368) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8929061900174174208146) (lf 14227767342) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101272217) (lf 846751500763332616) (lf 15101272217) (lf 15101272217)) (lf 3178789)) (node (node (lf 936845489248239752) (lf 109961363914776) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1548349) (lf 116560715481146) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 765693304271880212) (lf 1990887) (lf 1990887)) (lf 3391835)) (node (node (lf 10478020865789331144716) (lf 1015836) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7969930299079227113608) (lf 950362884595482632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 8781496945983028166692) (lf 15772246187) (lf 15772246187)) (lf 123158389325852)) (node (node (lf 128104447385737) (lf 6863008542915004121128) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709085573265) (lf 1044957720237375526) (lf 123709085573265) (lf 123709085573265)) (lf 66528306077753) (lf 1008908582051905594))))) (node (node (node (node (node (lf 1138821) (lf 1144021520219095098) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (node (lf 1008921229322191048) (lf 122606955462698) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1121531563521933528)) (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 1117015860944044078) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007709) (lf 6124958620587021942796) (lf 1007709) (lf 1007709)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 9371864807339775852568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1423171021246464028) (lf 136351925076026) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1925283) (lf 8707709960891962720276) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 10478164998020038557708) (lf 756691607138664478) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 99740291179273090748661770) (lf 1071979315988381704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1639370194860933196) (lf 8560081975002093977638) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 900827138461597726))) (node (node (node (lf 4630618117) (lf 15033720928) (lf 4630618117) (lf 4630618117)) (node (lf 15906250893) (lf 11275305000) (lf 15906250893) (lf 15906250893)) (node (lf 134704470204565) (lf 1071979318672736304) (lf 134704470204565) (lf 134704470204565)) (lf 8389615725)) (node (node (lf 9731940485) (lf 136349106503696) (lf 9731940485) (lf 9731940485)) (node (lf 64325524299797) (lf 900818889842688052) (lf 64325524299797) (lf 64325524299797)) (node (lf 2056395) (lf 882782497342423052) (lf 2056395) (lf 2056395)) (lf 3408183)) (node (node (lf 954862087049461892) (lf 86869740339228) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1540272) (lf 1117002667073142856) (lf 1540272) (lf 1540272)) (node (lf 16443580645) (lf 134151559610406) (lf 16443580645) (lf 16443580645)) (lf 3252619)) (node (node (lf 10773348927599102173218) (lf 7822239229252087496734) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 100344827939109294114897932) (lf 14966439950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654017630414) (lf 8781496949281563050026) (lf 139654017630414) (lf 139654017630414)) (lf 107213659013160))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 12214255662) (lf 61026184060943) (lf 61026184060943)) (node (lf 2023641) (lf 1099000917242314812) (lf 2023641) (lf 2023641)) (lf 8389599329)) (node (node (lf 927828394321764490) (lf 6641584554839210524696) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 65424767508519) (lf 1116991671956865076) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305037) (lf 6936714440123032567822) (lf 15101305037) (lf 15101305037)) (lf 3342661)) (node (node (lf 1253401) (lf 139646432821276) (lf 1253401) (lf 1253401)) (node (lf 8412670172896167502018) (lf 13825441870) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 107764756545596) (lf 16577847527) (lf 16577847527)) (lf 756694357259911184)) (node (node (lf 1035927981061849222) (lf 113260301500446) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929465358) (lf 14966620196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320629) (lf 8707800054874742849596) (lf 136905641320629) (lf 136905641320629)) (lf 123158389325870))) (node (node (node (lf 84122371432581) (lf 8264898028930557345808) (lf 84122371432581) (lf 84122371432581)) (node (lf 1450129) (lf 109959484866606) (lf 1450129) (lf 1450129)) (node (lf 8120967257) (lf 114358336749576) (lf 8120967257) (lf 8120967257)) (lf 3391773)) (node (node (lf 10035389090457605750792) (lf 9371756720948718764056) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524279119913) (lf 12214829110) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709958062288) (lf 8781496933888400261134) (lf 123709958062288) (lf 123709958062288)) (lf 3424597)) (node (node (lf 118757524668552) (lf 954875276826345500) (lf 118757524668552) (lf 118757524668552)) (node (lf 99135164195684672269221896) (lf 17046683772) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 792723698129174564) (lf 1925227) (lf 1925227)) (lf 13087473688)) (node (node (lf 57728185999397) (lf 819747494782418984) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523123217) (lf 1004406082002976804) (lf 44535523123217) (lf 44535523123217)) (lf 16712130743) (lf 954863187500105782)))) (node (node (node (node (lf 1138823) (lf 1144024269602144328) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 918826691282436136) (lf 12550758539) (lf 12550758539)) (node (lf 1008921229187940496) (lf 1044957720505810986) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 136905708339416)) (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 1015854) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608356753915930) (lf 91268860657676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195179)) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548475) (lf 9372062984415078187066) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 11006312484) (lf 1876069) (lf 1876069)) (lf 3473761)) (node (node (lf 1288081172555055118) (lf 10603577374) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 13893197963) (lf 14966423564) (lf 13893197963) (lf 13893197963)) (node (lf 130307833233612) (lf 846767993437749286) (lf 130307833233612) (lf 130307833233612)) (lf 10940039198))) (node (node (node (lf 10000343173) (lf 123156242071648) (lf 10000343173) (lf 10000343173)) (node (lf 15906349197) (lf 900818886352863278) (lf 15906349197) (lf 15906349197)) (node (lf 9002984002601856041108) (lf 1044957721042681906) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389500989)) (node (node (lf 25840603766799) (lf 1143993478646038544) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573477) (lf 9371864822732938641460) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810525) (lf 8560136003903971360780) (lf 1810525) (lf 1810525)) (lf 3391803)) (node (node (lf 2080579607) (lf 1008898681950502940) (lf 2080579607) (lf 2080579607)) (node (lf 1630403) (lf 9150539935839179931724) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 11811618864) (lf 15906676933) (lf 15906676933)) (lf 3219847)) (node (node (lf 11342749829) (lf 819742001921966110) (lf 11342749829) (lf 11342749829)) (node (lf 130305886822541) (lf 1004399483456716814) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846332147) (lf 8560136023695180660784) (lf 16846332147) (lf 16846332147)) (lf 100066497314862))) (node (node (node (lf 11208417415) (lf 810727101253779472) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 900822184887795758) (lf 61026049777679) (lf 61026049777679)) (node (lf 2023647) (lf 1062977070374420584) (lf 2023647) (lf 2023647)) (lf 3326211)) (node (node (lf 9346855575561) (lf 7822176175558769311768) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512781245968597014) (lf 837769594571014198) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1040479) (lf 8707610878401625505806) (lf 1040479) (lf 1040479)) (lf 3457353)) (node (node (lf 10330573011789929414664) (lf 98964368424988) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172895966150788) (lf 136353669906516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 130854501072956) (lf 1908841) (lf 1908841)) (lf 1008913528579162128)) (node (node (lf 22542605918217) (lf 116558836432926) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967695) (lf 14966669354) (lf 131405666967695) (lf 131405666967695)) (lf 1117027414004498644) (lf 10939760686))) (node (node (node (lf 110511187435657) (lf 837748699420803088) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816619602099) (lf 112158508154926) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120901657) (lf 8560027915313891016712) (lf 8120901657) (lf 8120901657)) (lf 3522845)) (node (node (lf 114908697059465) (lf 7527109335172172431384) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487979) (lf 8265042167208377647162) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 103364025614356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063)) (node (node (lf 1946378251) (lf 1144026463994478620) (lf 1946378251) (lf 1946378251)) (node (lf 128106595147913) (lf 14966390792) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 801730897383931940) (lf 16040960235) (lf 16040960235)) (lf 10939121692)) (node (node (lf 57727649128457) (lf 954855485616799784) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750395921) (lf 1004396186532397094) (lf 53331750395921) (lf 53331750395921)) (lf 16577781943) (lf 12214255651)))) (node (node (node (node (lf 1204363) (lf 13691805772) (lf 1204363) (lf 1204363)) (node (lf 11879669925) (lf 9371873823335123632168) (lf 11879669925) (lf 11879669925)) (node (lf 1728707) (lf 1004400585250062384) (lf 1728707) (lf 1728707)) (lf 8389615675)) (node (node (lf 15944059559947) (lf 112159850332176) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538930286629) (lf 139646433460270) (lf 33538930286629) (lf 33538930286629)) (node (lf 2056413) (lf 107761535320076) (lf 2056413) (lf 2056413)) (lf 3326251)) (node (node (lf 117110136283283) (lf 136349643374616) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532063) (lf 113263120072776) (lf 1532063) (lf 1532063)) (node (lf 7047258149) (lf 93469628776486) (lf 7047258149) (lf 7047258149)) (lf 3342697)) (node (node (lf 319523) (lf 7527082316872943042590) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 122604942196748) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291535) (lf 7674692302657953431590) (lf 69826438291535) (lf 69826438291535)) (lf 1144021518340046878))) (node (node (node (lf 13221601413) (lf 1597564) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877965000844) (lf 1008905279020367918) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 729111) (lf 129757338239032) (lf 729111) (lf 729111)) (lf 2089087)) (node (node (lf 87420906365067) (lf 1116976278524887064) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 954862085371232308) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 91268994875406) (lf 6510321693) (lf 6510321693)) (lf 3522875)) (node (node (lf 10268893331) (lf 100059182383132) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 139651667968076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 114361155321906) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 1368103) (lf 102265185058846) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 1004417075643023374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056519836713138) (lf 1098976173398360114) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 109964249595950))) (node (node (node (lf 13745036271621) (lf 1008885487810871312) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941189333009) (lf 12482723886) (lf 26941189333009) (lf 26941189333009)) (node (lf 2023575) (lf 76974940848136) (lf 2023575) (lf 2023575)) (lf 3375377)) (node (node (lf 44531361898505) (lf 9371702677753190219800) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107986125593821334) (lf 918834387863830582) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2089183) (lf 6936768483318561112078) (lf 2089183) (lf 2089183)) (lf 3457357)) (node (node (lf 10330573028832560971784) (lf 1116992771199516700) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15503794375) (lf 136354475212896) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915945) (lf 134156257230956) (lf 136904835915945) (lf 136904835915945)) (lf 878288798956634136)) (node (node (lf 57727649128487) (lf 9150593953745941037086) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297806) (lf 14966816828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1117027413064843444) (lf 878304193998700596))) (node (node (node (lf 7379382255801213173892) (lf 7600869285471334072336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6863008549520194945170) (lf 113258019799086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564368537) (lf 6936741458422261956616) (lf 14564368537) (lf 14564368537)) (lf 3473695)) (node (node (lf 792713258540826760) (lf 837753101896597528) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12550824091) (lf 9371864826031473524794) (lf 12550824091) (lf 12550824091)) (node (lf 1876163) (lf 738671706507608084) (lf 1876163) (lf 1876163)) (lf 3490135)) (node (node (lf 10671579275) (lf 15033171996) (lf 10671579275) (lf 10671579275)) (node (lf 128107668971721) (lf 1004399483054063624) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943819) (lf 1044925280483213348) (lf 16040943819) (lf 16040943819)) (lf 112163272884252)) (node (node (lf 128104984289447) (lf 98967321215016) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912858316945) (lf 1004406082137194534) (lf 114912858316945) (lf 114912858316945)) (lf 66528440295481) (lf 107214598537270)))) (node (node (node (node (lf 7158066364012550996100) (lf 14227767331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906201765) (lf 123156577386536) (lf 15906201765) (lf 15906201765)) (node (lf 102762974726248130400632900) (lf 950367285326413872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114816699)) (node (node (lf 9887797105876965343236) (lf 116557896908816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864357) (lf 102266661453876) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826971) (lf 7231871351402665394188) (lf 1826971) (lf 1826971)) (lf 3244337)) (node (node (lf 117110136283269) (lf 1143997876692549656) (lf 117110136283269) (lf 117110136283269)) (node (lf 2089119) (lf 9150593976835685220424) (lf 2089119) (lf 2089119)) (node (lf 7852564549) (lf 103365233573926) (lf 7852564549) (lf 7852564549)) (lf 3342701)) (node (node (lf 1400995) (lf 9150395795362336374814) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 1044957718492545036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144045712696983758) (lf 9002857875967457067046) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1008898686447255592))) (node (node (node (lf 7231862348606289805445) (lf 5829855753602429288464) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189349391) (lf 837769590141796398) (lf 26941189349391) (lf 26941189349391)) (node (lf 974871) (lf 1044957721713770556) (lf 974871) (lf 974871)) (lf 1148555360443678942)) (node (node (lf 113810124955783) (lf 7600770210677578252312) (lf 113810124955783) (lf 113810124955783)) (node (lf 1098981675319459988) (lf 9371954894725486215220) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369933) (lf 129751902421006) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 12282159251) (lf 113254932529180) (lf 12282159251) (lf 12282159251)) (node (lf 125908377215173) (lf 954876379022393422) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 13959299128) (lf 16040927463) (lf 16040927463)) (lf 3473791)) (node (node (lf 819747502366670982) (lf 109961766567966) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 61028331806795) (lf 1004396185324437524) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528305913909) (lf 1071960072789655608) (lf 66528305913909) (lf 66528305913909)) (lf 113262784528430))) (node (node (node (lf 40134926082057) (lf 6862900443329807499280) (lf 40134926082057) (lf 40134926082057)) (node (lf 167129056133136) (lf 954873077803057198) (lf 167129056133136) (lf 167129056133136)) (node (lf 5973385289) (lf 6936615357632695353352) (lf 5973385289) (lf 5973385289)) (lf 3375385)) (node (node (lf 44533509398537) (lf 7527082313574408159256) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772715033) (lf 123157516910646) (lf 31339772715033) (lf 31339772715033)) (node (lf 1013431976714764496) (lf 936826793187803150) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457359)) (node (node (lf 972861642219094152) (lf 1116994970222805020) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8486430125394151096454) (lf 9372063005305799114848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425576) (lf 6936723459416915230756) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 900827138058944536)) (node (node (lf 31339370061861) (lf 139648580960286) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523156041) (lf 16375513183) (lf 44535523156041) (lf 44535523156041)) (lf 8523800631) (lf 13087703092))) (node (node (node (lf 1006739467) (lf 810727106085814288) (lf 1006739467) (lf 1006739467)) (node (lf 8929061901273685835922) (lf 1117009263874179118) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711885001) (lf 8560136001704948105224) (lf 16711885001) (lf 16711885001)) (lf 3195173)) (node (node (lf 10134659219) (lf 900803496679899160) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504349) (lf 123157785346106) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 801722101290909716) (lf 1892547) (lf 1892547)) (lf 3440987)) (node (node (lf 10478164980977407000588) (lf 17046683676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262138234951729288) (lf 1004406080123928584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 6936741474914936373286) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1597468)) (node (node (lf 128104984289417) (lf 7822239234749645635624) (lf 128104984289417) (lf 128104984289417)) (node (lf 123709085556937) (lf 1062972118746890278) (lf 123709085556937) (lf 123709085556937)) (lf 8121032761) (lf 1008913531397734458))))))
set_option maxRecDepth 524288 in
private def p22582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13541ec43db89aa0f6a31fc4d70c7d09f60d0827c84ff068413f427b834209ea13bc1a104ed09e60d082789b9706846e54ee5827a37520c9c4d9032513a60ce84e887ff11e41ff4ee3826e057a1abc35708b13b860c5848d07893b7e1c483b89dbb00b403a4e3189fa157a167c133059d17ae2f58e309db713541aa84589db31abc3394ed78372347a76ac16102ca04547434e4f89b2393a703c36f08b11b1670386c49da7130c0b8830303013b3e2e08ece9da314ac2b047298dca0d92300c7290c013a3e23784c31d1d3b3e26183051d693b36732814c9d971344097818c9d7b0f9475e46cd8e561b32337c6c10cdd3b262f3860e9d8f18640b34ec584ae06e468c442188221082761c09b03053b0608584bd0b7e38f275fc4bd021a38f275ec35306d13aee36c86569d2b130474a4e37897a38da75cc4830c153ade307854308b13ad60888e369d67178c3054eb182220602757c6750d520b3a756c05902a93aae208810908453aa6037815c9b9b13446e646eb8e221baa32ec6c10cb91b6639c86d882af00bc03a414d82ae10dc0a64ea78822118408885bf097a108a214c41508513a9604d83e301c9387620a8e1c9d471544235805d06a60f9c1b44ea18892115c3054e7788c639da05bc13909b2064c0b28161016e044c7434e9f83720b3a34cc7230d313a7608681809d37130c0858e731d33398c0a84e8f882204347474117823e045c00f4e9782e20bfc08581809d2b026c0bf4e93822a007a748c47702c13a3e2dd84229d1b130c23785bb1cb539fe2698e7e9d170f3c0634e8980de37b2394cdeb0e513a1e0338061003d3a161668e8385e21a9e35386af8e6a1aba740c411066a107a352c7390d4939fe23e84e29cfb0d4c377c7390dde110273dc28b1a1d1cfe39f86df8e461b7a73cc05b02a939de08681509ba3177416e8dd082cf09b40b34e758bce182a739c10b060a0602738c46507e213726dcc3351b71385620a8e148cf71b0433d4e6f9a7a354414f8d1089c3131c20184e08d531cac35446638e56198a393c5e50bc21432392c7270e49394e0998e6e8ce3394c3384e6f88d2132c0b98e47031939b630e861b0a1936c61268db0885b1054264842c9cd710542164429867a10a2734c4150851399e08182769ccb0604731c6670cc139860b5812f1c520632723cdd702a101f60978e4680f701ec002807c9cbf016c1b34e5d8b8e172c2864e5b821a38de2088e368cf309b433c81670e221ad272cc2ff1a69395e24181609cab0b6c1664e538e721c22728c4831c5d392e2698e4a9c9f05dc05b81929c7b118c2088e3c8e6f1ce439b4e4d819e05fa725c475098a138a724c1730c2e134409a826d05e21abc39a867303191cce39a87329c8f13440b9818c9c8b09b41554e4386d61b9637287350d95390613682f09c7f120c71946e78e561b9a71ec42302a238ee37287350cc138e637287350ce538de2118e358dce1cac33481809c6704e40b04e318a7e18fa717c13d02c138b620a85c90aea1432715c7110cf1199e39a86669c530604713c6710e7219926fcc4d31bf138962f18e238b9a388623a860a9c3f0d4c1b341a9805606a270ec4c9067a10aa2a6c54d0a96116270dc5790b4107160ce854d03891c5638a867e9c13151470445538bfe154a70cc47f08b1058e24181628e4316d4305468f8a4a15140fb855e8d130684169854503ee0702343c1a11c3513b629885d0810b15b41268085041513a62a281f70e3d0ec60228249032a1a1c0dd84e909da069c1d88e188d0f065434386890e5a1cbc33e868f034e13ac70c46bb8e421aea70dc103056237f270cc0850492082a70bc62f06113856262842c87630ef433e43a987520ec4256435986b2007a709c67f0e2a096a708c1950a420a940d34e0f8ad21612706c47308b1382e2938560917f00ec2138126838b01440e24611807622fa304c609088e1842704c04d038d192e32580029c0f1c9c38d434f865a0d3a702c05108b1380e29f85608e3f01340e147158e5e1a7235cc1bf0382003c27d82148d2f0c742d046518ca21c7a345c72d0d0d19360cd803d0a6a06d22b9c64d0d1513be34b84ef0ca21c52183c5710ae612b2104c72f0d1d02060bd8081060e08241de86b88d1b0cb401e853506990ef6396868c876f0ef424a83b68cab1c1c32a4e018ca637fe39386c49bfb16c413e4dfb8e361a0639386808e33161c346872d0e3137e6262847109c137de32b80c98e7219c2063c0c7001e03226fac5f91be9010e021853b037537d63158b629be71524367c56f0b51159639186ce8ac7159427885629be3134c20a847108b131be0eb81cb18dd37be269847b09c530862bc85a2983f308460f84588c470bd413f8503042916ce22c84ad0b66143430e85f08c430bec31186210a1922fe19684270a620d3a45dc0af117515d62bb8575095922ee45d80b3117d37b624081649bd71cd43724de9897a10840bf8de78dce1cac3344de5896e05fc26e8de38cce1cd43854de1870a0e826efc4d506aa0e241f983d49bbb0d546edc4d307f20f521ffc4d307fe131c26f45a78af208522d2c5a709f616926ecc1551baf19c439c865e9bab120c0b247418cf21c443a0416782e20bfc178415d82ce11240ae4dd389a205ac6e64dd184da0b326e7c453088e01cc1bf4dcd826a06326e5c10304f5) (ReplayFast.packedGroup 6 0x2afa70ec4731c3934ae11f82471a553e5e1218d249f2b00d401b842a878716641a98385078618ea7c9c08901893e46224845506fd3e3e3868de89c930c047244ed99db20bc27c6c1730602185c7c24dd1826a37440b986ab1c56062a7c5c45d096e19cc06486671bd61c240bf842107321372155cea702220bfc13682aa9d33042c25b8e991d2d3e261e7840a9f0f0e141e34f4f9ba23d3c7804403898e100a645c09b19151a8e086846302d61a8a7c2c26d1d06374273ec1351cf93e0e455864111512b3e17f8ace9f03164431f4f7f88f21014273460188c218042114f7d82d63b2a201c40309c9374609a8dd09ef71adc37946d18d560d4c3684e5b86a6396a71ec10f1c793d3e71586aa9c8f3d3c0c5472989720cd439446a3826a391c6e642ab8d460aaa588c6a31c892c165828b110c8a2c0a582c6410c8e2c127bcc12f1c8e3b2a7b8c03b069d0dde25c842286db0ddc1b684588a87150c2a084589edf12c42114f6d9ee23db41478f6e9eef19145624f7589b2135c1914f719aa23dc469d4f73866a108271ec4bb1c793dc61458d149edf0a946864f6d9a6a0a4c6884f6b816a2e9a375c26304751a8e37586a29c8b0c047224f698b7e16f448646a7826609b42ef8ec70d4e0b32104c2090d393d9e0b884c30606060a62dcc8518b6036465c4f6585b63a6a7a4c10b1e913d8e732814e9ec306047afc66d0d6904a63388f42824b04a400481249ebb0fbc04d87029c7b04cc2e08e3c9eb715140e34f599bae3c027abc00700ed3d5623d8e749c9b04bc0b58463021a12f471684230dc61bb4064866f1c9a062a7a9c6f70cc91cfe058873e9c73063471c84229e7f3cfc3324f518d8e000a7a7ceed079138f616d8e3c9e9b125426f4f4b8cea198c0a74f4985b60542756c2eb1d591a96352865e9e8f012476e4f45866212b27a1c4b109b93d0606487090d813cfe0648f009e7b02bc0c84eff81623bfc1e34f3b8aba183a79cc48d07493cde058818a8b3b37fc19b459b8b3a166c2864f35866a044438245d78222175a796c63f0b223cb41e440bd82ee02f40c94f3382d60632394c41f0e520e9a798c4b91bc21ca420f4c97866a325a797c6170ded3cb6370867b031d3cae33280c90db23c16782818a9e530e2c1dd4f27827601e2792c13d02c93c8e1aa83d29e4305ac0c04f1f870a1bda78ec03706913c6e22b81609e330d4c7074f178ce2137278ac06d02b93c4e2f1863e9e2301b40b2455b8ab6143229ac535069d3c3e1f784dc9e1b115c0b2470f8dbe1c3a785c13902c93c262118deb1e0f1c2c26e4f05887a0f12781c3e11c1d3c060b98dcc9dff12340c5473988e21ce277ec04904053bee333817e9df3131c6f74e3b813638ea721c3350972390c21046dd8cc61b7277bc35301623bdc36e4e2d9c5a108a77bc6cd06d13bd60878e2d1de712ec08785c108453bae23685b908620ccc1b58eeb06cd0cfe23985c9067e39a2778c3a50dae19aa777c63f0b2206441e38eed8dbe19da755c5b91d5538ee26086670daa05fc24683a08bd338ec0a642738bd209cc2db4723805e01da372c36b04e31b9420f413f827e09c236ec6750dba1c8a775c43d0bfa0552774c35507a93b861c583b49dab04cc17181549d6b00cc1a4472d8a5a18320a1c1430e5939ce097816b03151cfe713818a87871cfc1e147298dae1ba22ebc4b9066a1ca421041018202064a138c271020d174e2eb84f50ba539c623d84e68e2b1c541304e61891a0f1272dc6ef0dc538b671d814e9c1f0e141e14de9896e3b9a08fce691cd6047c1a54de58aba1822637c35506f51ce626284e28e6b00bc019842a8e5f012c22c4343868639a2396c13f003d1cae2e28e2c8e471334770471788ee3b52388c4bd1d691c1e2688e60833312f472d408183320202382c4111bd11c0e2658de48e03177c74f46ff898639ca311c1a10c451b062658e708353148c0d446b9833e1ae20eac5111c1d06ee0ea8c6e80870774021418f89a2063a0cbc197037506f60cb81bc84170664105420d8332083219bc329066d0ce6194833886770ca419d41a7832a069a0d5c19503550f1626683c488471044211441f8822107a212c4110849062e268818a832313440c8463b899e18ea1e4c4cd07910f0e26683c2878f13341e341a5832a069235bc6c10d6d1be638886f88da31c44368466d8e2219b233fc72f0cfd1b5e39186d68cb71c8c32d46f18e561bc2350c72b0d411bd639a86f48dab1cd436a46f78e721bda356c7390d591afe35f87168d8f1afc36343878e0e0e1a325c72d0c95123e382848e8dfb1c0424746fb8dfe123a37cc703091d1bde37d848e8deb1bf424744418dea1102379c6f908811bc637984408da31bdc220464f8de211021c3c6d1070d000e3278002831b13440c64ee788d2137626584dc885311cc26484288bd7135c2f544e189a61382764c4831d91399e0d08e669c13067470440858332021238fc19d0e3d37f60d08dfc8b4f067c2d341b5833606d21a3c32d068d0d36196834c8b6f10642db41078836041a0e3c19d038d139626984e489c7134c27144df89a6137a0e1c19d038507060ce81c0837f06740df4431882a10c2215c415085510be20a842e86930cb41a4434b865a0d2a1eac4d507a9139e26984e686bf0cbc1af4215833e08521ebc4d507ad0f4e26a83d287b3)) (q (ReplayFast.packedGroup 6 0x69c5de8bb1175e08ec5dc80dd04b2091410581f91755037626a84d3019a036406e8b6d03522eda11dc5170a72154a105cbaf16da036413041a7978e3f0433f869d17a60344130408f986a023c2758200834b191c51541978e8218ea0cac935125e037e321893281171b3c60f40438b56170a020c6430f4d00a60e180150a19008e2a481c280030c4c26a84d7000230445c78fcd089a000401482810046069433e868b0cfe1a7402086830d76135426c82210116010c06680d5018e2eec5de8bb51c2e169a021c44d00520a047e680230e2a0692020c255032a08cc11881a7041608ec367804104ba03545dc80431755010612e80cd01be136426a8089018601042b784d709a6167c29b819717f20eb47c4423b89aa134c12c80cd01be0eba105c4d509b2082c11d8bbd01aa09620d3c4d509b20ec404480cb009a2f2c11e8bce8053000422682551f9a2e3c14084d509b200a41198231034e0ec4044825b01962dd4026823d16e50ec626a84d7076237cc1218bad047a2eaa121c23f04862fba1d8cc13047e2ef20d3c1a717b90ebe7d88c4c84b7135426c825a834f135426c86cf034e303c5c183af04b62ee21d7c6cf076208ec5fe425b81120ef20d3c5171c26069a11dc56f09aa135c4354029800211347e68281005208845d18b6b0d9e2e7c28b81a70cfa1a2c11d825b1f922e4212dc4d509b214ec0cb8041008a2e2404780ca8477135426b84d91be62e441218b89011e0eba014c001089a09547e68b8f050208ec04580290cfe1a7412d898b170e13ac5de84d509b2098405780b3138d13ae26a84d9075f011c0654029834e00a428e8c4283530de42064029832a06a40d281a71c2200a428b851d0ad900067e6844d0a460a0400083af044213ac12d8281048a091c2878bbb1fae2ed2287c4d509b2031c61a80eb16e513ae11082810002135426c84eb048e143c06380cd04c1143e01181a50d0a19445dd8fdb176913ae140800104b50ebe1408fcd089a148c00083ae877b03ac7e243af84b6135426c8241048a091c5f78bad0417013404480ca8003065434f869b0d020ef40d481a5034e000401180290a1e13ac28b85210a3a15b411083af0482082a1d7cc0b177e30541d784271ee115b65e28c4e8a4711347e682810b0a148c0d2867f0d3a15b2291c521174a145c5cf8523173a008c0148b6b1fb22e2a2b6c4d509b215b22c2c28109aa13640d3867f0d3a15b612d8261048e03347a1444d9f9a0a042268c490cfa1a1434586510ada086c10c8b9b174214742c28b911f923f4c5d145858432135426b858517122e4c608c5a517452e4e022824f1fa1161626a84d904ce031a2b6c44d05023f3462486850ca219f41de84d509ae136413380c70ada16945ee456d972615b40428b89176a089c5dd851d0b092e4e5c98c09044e30447edc51d1fa715a42c24c6b97de02145d5444d9f9a2e3c14084d509b22e5460e8c6b04663014226867d0d160ef44c58c27010a2ebc04480cb009a01045f8824b1fa131ae5ca8fcd171e08841408c250a3a069c34186bb183a385c1408c250a3a069c3428651183a31ac2b385849c2f0bb470b4c1f9f92080a226c195089a113c2288443035206947088c1f005230a41d78611178131260ca81a9034a069c01180290a2e148428e8fd3178a089c5ce8b6b17163f645d24bc5970a2f1462a8c491fb3109c7dc4fd78a3a15a40d38fd58d0a19442c2c62f0b093f4e6278227173d1b3e29f84d509ae1b3a7e8c53d032d262e26a84d70b4921be26a84d913162944058886e9f9f162c2864fcd971e2f1a7e5c64516b13f2626a84d70af221aa7e3c4d509ae15e429f85a89e87031c5c44a1787d2284a50ac709131109be24f849d04dd28463218a26931311747a1426f84de0bea436c86d09b2134c4c184d714222622436c4d509ae134c058886d142d2846321898690db28443218a1490d715242d4486790da219c321886a9f8b011c061421d843a30141118b92843b085c10e8b94971f2e3c1148223064d3f0e2a4871e9f8300940d24c3589aa1364047804d019517e62fc8c351836078c5f24be98906183a2fcc5f91846079c5f145f983be07b45f442cb8bf2308a164c2cb087e0b22353c2db0d4d138623e84e09023204c408801e9f7f11f40b042d588ae18fc2a482d5038d3ef62d8827a9f4300b40758fa09f7715bc2c74fb986ea14a4019834c9f6f108c6f38e948e53117c394472d8a4a1cb2638c47700ce046c0af4c6b842a022c11d4c69806614a41ba834a83bb07740f181d703de31a20eec1dd03d2074463841dd83ba31aa784c8691262287c50d8a0d07de04447844fb5857e040c13f4fb3800a00440914fb1875a102a7d7c7e90ff63c043c54f0988ba3c22094c45d02513eb617f87109f57026c0744fa981a2037478b818a9d33119c174812f1d313c1e3338f0683bb07746ad4fa785b236de0dc8d1c9ae325344af826d12ad340625b8f3f1e4133d655d8b0104da2b82154c13308d23a6214fc2a9053e35c41508cf4853f0a7c14e8d00855336dc67f82a91add061e2df8600806b00d4093417d82fa12240c34fa58a8217c27d1c3c7090a137201bc0371f4302240554ab38b362aca7cfc039007a10aa7cec3e51bd1122e33b86df0cea134405883530de2122c1e24efb8ce6026c2608efa9f37398c7694f998c82) (q (ReplayFast.packedGroup 6 0x4f422c42cb85fe05c40c042759bd2378c74b412982520632139c11102d638e2137c1ad04c60812130c47f1e7509662418eb2847b098c0da423b862206b415d421f81720e3c1ea421d9f76163c2b8863e8413131421541eb884e0d320eac5570ab5066623181988393191454641bd96ae06ce5b1864316c9067e0d0819f05f5068e2bf850c81e303c47a3413f809201d206ec545038102761bc8e02811f0b7c351408182e23a32000c3130001011615682fa8003000412a832680873b2c3388de8804b15240e040018102000414084d509ae023c0218bb5183a099c2d28c45004a097c604402589aa135c2d28c451862085c10d821917ce00940e68bf68087023c040800103920a0402280dd175e069c60d813f184e027461181f116ee01240df81a3180a087410f8c2503aa144438d871d0e4a1aec185817b17820ab415b8c1718520b2c021409d81ba04fc6138001034e023c5d780450102072414085450382070c0248b770346087403f8021019e06cc185809d0caa1af20d9c0dd027e309c60d8001034e020426a844f09ae110c0bd8bc1056e30a430585fb16d22a4c2cc8b4a8347021434986bb06120bbc1698c16827f03740478baf008a020400081c909aa13647e48549180a070413782d3182e0bbc57d8a5b016a26ea06ec045033a023c040800103920a0426a849f0936135c13385a503d6068c0de8c3917da06c411180dd012631440f88b87009206fc0e1807509fe007c089813e81bb00040e485450386005426a84d70b4a067424e849b036608942af857f1cba037401441bd811e2e9c14080010102011413381eb075a09345e741a38502000404081eb09aa135c2d282670392068c0de823b04b209840f381e5181e0824126826f10de0bbc11e8c2e84c3301c12fc24d0759096600084d509ae169411d8267039215140e081c304de012412c81e5180e093443782ef0d1230aa12cc26716ea093443782ef0d122de211dc1c9047630e20f5c4d509ae169413381c9042e086c10c81eb18722fb411dc1e703ca314412e8b8683d72f1c012c4d509a607ac61b8b970ad2147401281ab0d0a19442c483910736102c61941eb8392135426981e703ca07ac02481c30a8a2e7c62780250ad214740d586850ca216241c8839b0816312a0f5c4d509a62dac5c280250ad214740d586850ca216241c8839b08162e020dec1c917622ea40f381e5177209745b64045811e0114140800109aa135c2d281bd04ce0eb45d341bd837a07ac5de8c010492304a0f5c1eb049e092c5d641eb975609345f741bd842e086c10c81bd03d62f845ff8b910a3a15a40128fd5035507ae1278bb1039a2ea20decc01187207345f64045811e00045d78c1b17e2076c6118045049e09246138fc71809011626a84d7008a16946134045811e2ebc5f880450002069c04082810a7a06f4042821d03d62f040bd894483d72fc460d844f08a20ab460b82d70586292a0dec6910d2615cc35d81bd06120b041768f74811f135426c80c704ce2f4a040c23b17a6000411d808f0102069a047c23b00023074130808f1861013602681be81bb127422784d709b209cc2db8275064502060008081047607ac24f849d089e135c22884d904b218b412f82af05ae037212fcc3b03a6300a0f5cbd30392097c1d88bb90a8a070c0248bb103d62db21d8c1ed1761097e0e4871f0a8a2f640f68bd48477020400081c909aa135c26c85a504be099c0638bb5177a18bc5dd822504362ea45d6824b17562ec40f381e50476082212fc4d709a6097c54843ad89aa1364439898f016229ca12fc6431509090e0178078847b0b4c104420b8a8a00a20d3c5f9034e08f460d81cd03ca082a0d3c5f90392090c5f140818002072404081a704aa17e411e824397ca074c0f58be104ba2dc211ec1c90396077c0f08bf304ba2dea0d3c0810002090c0d38bd5178e00040e481cd03ca082c1338bcb0477113c16982b9057614b45b78049005e070c1d88074841707242fc8bf104ba2dda0d3c001047a097c0d38267041630720d3c23b0392113c0e681e5034e0b4c15c83ad009200bc0e1807509e20ec627e854517d204742e743ad875a2dfa1d7c0490385090e5ea8bc70392079c0e681e5048508f611e8c3084bf2f9c3178bea84872f2c104c1c1037e15140248b82835301240df40dd85f60c8a040c08117ad023e0e98bf6810309644c58281075e0894116808f01ba30146138b95055e0adc1268c1717820bbc040408f8c5a096414081a918722e5c0478c071876091c04082af05de30aa0d4c259093e02b424d8093036200040e481d303d607b412f81a918022e44635824301a208220d4c0490351097e5b58b8716ea034412380850413082412f41a98336127c0df81c309fe151400f81a9056e04fa1d7c62f17b50966000821f042e09640d38261041608f40e481eb03da0eb402481c30a8a18bc62743ad8c5e2e12130c1c9183a30c40f581ed16fe30fc12ec04904b715140e1423b8476311c3158c4284b3096460e81d31861096610581d3047b18bc61b423b8c5e18b462a420b8c5e30920d4cc3f0c5a314a0d3cbf70c5e2ffa06ec62d1851023e5e1862d056e30ea000c00101170c4c19340018002135426c8267018e21a44368ba680030c4c0008095050206b437582630462022c0478bc71f821a1433f86bf0d3a) (ReplayFast.packedGroup 6 0x4d40c54c37897e026c7838f66986b0adc3d34c339d4e0444618c6ed0cde05f21b4c00701890526236843d02920da2617c26d05b236223d0c7a10f96200c2e8c2d9037209b46c442538372094a185c5d50616174211ec031047930ae6b38d7703ae357214accf7052a35e2614c10b0e0d309e09c8dec984b0fcc63743c7870a0f8c05983c71d763a9260fc415183d308e76d84d5183f10642ea4bbb87de3c5c29e45ed8bba0b845dd457b864217b410a857b0c7d161605d8585092a12641ea8455032507fe241813d1dca39442f38ec91cea1a1c0ff825d05ad30760b88fac816f02dc0ba852097d704347bc4be3821a1c1a33fc13d0bce19fa2acc5590aaa39b2219c6d901922faa1e4c67717c61b7c21983c88687172423a834297e311747b7465588ba2fc22bfc45f0afd15f60758654812315f40484c1b897a3eda245c3e709150f0e1ef83c2982f177c1e14c1582663d922ebc45f0bad1b9622f86e49827117c79a4c1188c638b2607c3e91311302e2d885d4981302c40578a74942b0fa46048a14891b02c41f48489086e10cc777848d1c8d30261f481909803300448f4c079c3a2c9a602cad9016a291a601cac50c862b0a600c64312311c0616f870097ff2464321891a97fb2d243218b4686bb0e241ae4bf980b22fe2216c47508592fe616f815497ef005400c832f01820f520c8c6d9019202c40c8818f087a398210fc3fb043d2fce20b8f4491ff387447f40f980a602b407c4bf18962107a5f7c3e915b12fb61a2842a913b02d444e4beb81623bfc21e83c88d3b05cc34e470f87120fcc79144898c7e16445f1818f0912123426e870f078d2f9e2598f0e97cb0e140588f0497c719dc06486df0e123e8a5f0c2fd1ed9111e2238f0c97bb04342114bd9825e2f625edc09507892f661748ec097af002c00d812097a704240bf4bcf820600e409341eb807607aa5e5c3dd1bf12f1e0848680978b0f940944bc381ee03f41fd80ca807f120408d803e878b03dc07e80ad07ba0f125e0c0ad1bbd2e762008b9c977f06b41324bbd86a60f7c1b34bbb826a3a7a5dcc1351b9a06e47574bb587c202d47c34bb1826a1bba5d7c12f1bb2062a21dc43b03152eb6097813511d90996036826502ca0814100813b1eb52eae6fb80e6975329dc058887496ef2ddc0c74ba78b7638da5d2c4f7003d1be637c86b497470fe456c4341841e0bea01fc3410e6a3e547cf803e97430f7c78c4b9f962615445064b9d815203f25cdc4051bf113b621584ed1cd52e5e05883851e56060a5cac09b1de215c22f7c3350bdd2e4e32e86ec97130e145c445ef88c212e420f43578bde0d5a297c52f068d137e23c84de97230f8c6f04b8f9b860e746564b8b80a62e125c4c3e307892e1e225863e96cb11c470a469f96ca1a7c5614b8588f20d541fc837c86b30cbc1ac46578cae03925c1c3ed1cbd2e06297852506f52dee7b8837a96f31b9c20f4b779bee03925bac59b0c7d1a2e268838501620f8c345818b08722dce37a867289bf0fe426f4b71870a19425b7c3850db21bdc21c8e0e96db03f41e780f696d7085411a405f80be05525b2c69f0b7e2d4227dc4f109f52bee27f85090be21a12515c2011c1208121dec4ff065e141419883bc92670224437c047018121b613183268a6b00f429a486b8de21bea40ec2e905c62a6a3d3c03903690dde6f583768f2b06b415f47939f6a0aea312c10304f912162d685d109e217c21d3c1bf0382013c2a64091812208521d1c3a3090a0e9a119c2f5046513ee27d858e8b5f16bc312477b808e01d2375c5dd0dd51de60978f368e83185c30a8b0a8e4b13d4281858e8b8713442e1471f8a6606d2291c52314410d761ae83da8a473d642ad44d589aa0d54291471d8ba6341238dcf6911c91c5613781ad1dfa01da375c5db15d11b3e3f887f5003d087e1aa821e8d7f2a8c7c68af08d7b0f5c1ed8355081d1aee434805b14111a7e2dd85bd15691a76057818e8d371a6c17182e915311a6e47182dd11d51a4e002800701811a462ec8f808d170e14058818b1dda0f12344c1ad04011a16197841708b1028605080a7003d1a0e23b81151dc5041e09b81068d03111c78d467f8342067416b451180de14441bf467d87020df4294834e8cab011c01680788ca3104425c86f48bf71de43bd801e84e309c41b245f9823a3c522e1c1731e5d16de09e8f108b571e4c3ca801e8b0b0ff426f844508920f5425481928aff12e47b94029833a00a2105c19d041515ce0b98f848ae31304761456d88c63bd22b4c1331e91156e2378eac8aa7117c721453d826a3cf2298c46f1da90e1e25b8f2086570cac1c341eb8a6207aa078c1f501e10b5602782d48a7711ec759453988c63bca104c471041114de09e8fbe8a4710547064521827205947278e868a2f11a4231881c8a2313fc27b855e8a1f11c42628e6880e30cb419784ff09ee11e4202837b06fa01c42af44eb84ce022a24fc4c709c512762f18be888a337046d981d31b41113e0ac8458889b186430a880488870a7c682828519f10ef62d083da862320ec0eec5990f9506ee0ee83110376358c0f08c7486ff0cb4197848106fd0ec67c88dec875b099c193438f8cde0612139c4bd04e50b4e2f682d2869b0cb4197806f09020df2188c1dd18f635b40e78d86861711d421543098906105c19785e705a7)))) (q (q (ReplayFast.packedGroup 6 0x131c56a809b08fa139c1ee8e4b15b62b9c736845f066a31446d985b9062621b4501805d178d36ce3048eb90a9e385a5e3c33508be026c261841f0e5236cc376862f0a9e19bc5f48bc7030931464aa84c3153231442e08111069a107a5bcc34f15d22e5c56f8ae70c2a2554261847d1cda133c2708ad50e72139c7bf8adb07fa2b442088ad908be0cd4275838515321bec2e08b789d0f0fbc5f78ddf15a9391e72389549cdb25540b581711c7226aa735c03102b930160848e94972f0d3c7358ae8869f0c7c1a74b758a4e150c2b046578272393c32b8e868e2305ac04d83e3172d12361ff8ad4869f0d3c56f895513562b9c39c8e7f18d62b6c2638ad50e222a64088848d06322b32246c41112aa130c24688871efe0ff45688ad916ea15fa388c34f15be39fc2638ad515ce26ac18c8acd091a13ac443448d92aa026c52384898d3a389c7b3434f93563a941a78ae687631a741f78f16869f136c1d88259069d0ec626d834f0b721c4473683b112aa05ac3f887f5063236842e385cd159a3c4c2cd8adb0606164456c8c051c6e12342448109110e0f947548ad09cdb119c22e8ae515b6173412c43b1892e128c30984a70c3e18745738acd076239b4323845d15ca173456d43b195ce09641d84e6d92aa0c0c0b584d70fe21fd42dc86471cda2b947998483093a397409585428e2325540b584d70fe21fd475787110c7e125c30984a70c361874573864715ca127412c81d50ab216e456884651cda36842b08f330256128c24185429cdb255425b86730192199c3998709030618d426e80950b020e6c1ee83b915a91c4626d871118ab315457247119d5e2a644aa816b0fe21fd424e82591b4214fc2dc8e6d1d5a2b6c22e87109d5b16444aa816b0fe21fd42e2859b15b23014246818f110e0f241f28eac9d5f31445734ead87c22b4401f8ad49d4b178c730ce6115c93a7e0878f7896eb0e142e186e28b9711fc2f18eb30c1e172c2e3855916e939e63218ae89cd7190c5734e618c8e2b9a72fcacd06322ba2723c6671c873b4c5734e39862e2b321c0c47f070130d62998c3486df11641b781649c5b132419e83b29c33026c79c87029817179c2418ec90c16149c6054ded80e637b2129c25704a5044e09b81131cad385e34084470212014c2a94e15819e053a707c9d11c1d384e4ce89b704da26aa597c5c1165d38464e8899e9c1f383c4d049d19c2227842e089d09c2316f42df89d2992332440678c609c1f16ec4cc42d389ae0b4a397c13b0e5d1a7e34f8b63158217045a74e0d8bce388a704c47d0b6d37ee2b0855f0bce38626fbc463025e05ac0888c291ef20a6c13941018272059429080ed0201376602c84631bb201f26f9cd451bc718b469e41d983b231926e5c1e503b2357a6e1c1fb0ac137060818dcb062a09f26d9c3ed0dcb0cd43724da197d2149c12c4d77897a3ac26b3c4831e7533e6241813d0bce134c7aa85371cfe31ac5f48ee50d0e124c1b685270a860b5c0fc856099ef185c181817105e133d602881c298f713f42ea4065827601946f6415182660b8c0a84c75821e0b6c20042a78a4a18220d1c4170832128425181a285430a9c6778d51054234f2153c2a719da0a6c67942a785320a9c6a2434786e20d1a635c47d09cd0d5e09e848106ad06ae6fd81aa848b09146988f97198109161228247049e3462122ccb9048a32da003c00f000e01e2625c641122101d6007800700e92fc601b8fa106f92f862368e78978712cc1f78ee6977f1b8c2bf4b9b82122fc24b3cf5f03091f6e0238f928f3f04e40b285210caf03bc0ba81928bd333b47338d328b0b02c42198656880317a42bf43598db203240b58be481470ff42c2403f80de1204264833d1c3a100401f837d022a0d640518ee08f1b0584793815c85630ac46e545118022005c062438f8bf2287a1a6c38f0dd9041613b8e67020a057a0ddc26700de37b409b834d02761e7c28880a1184e05740dd8bc3000e1e323cfc06f02ba37b409e8137037612045df8265035e049a3cdc07110511e362758126896312c425984b712cd1e160b9861718720e145b946018bba18022fcca250c8e289a1d8c4db069f314c572434d837601bc1338b9d09f214040058683069e01bc2af83b0837701bc133834d0d062e6c2fc81ba8d07066c0ce82008377066c0ce850109f21e7c2af81ba8bf301bc613834d00de099c5ce819b033a140427c81a1090237b40ae820108aa042408e855f1f220e040dd861107ba1e6c3c287a30eda2f84635434d973601bc13384810d060d3428885f90b6e309c6248c4b0ffe1fb441688310fb63e343c64c4b82ba04241ee8267064e0bf46254c6f8b4618fa625c77f106631ac3c8468380de1a0c62580a102763a22628c955060a2a62627c64712f9312e037826701fa10141ee80f7015a37b40ae8c27027a042408e8c49064e0bf46278c5118aa31bc6258c750c8e258263acdd1129531be6358ab91ba22bfa635c467096e3c1c1c34c5595ce314e3238ade98a32b945b18b070c2e05cc61c86730cce1abc1788cf5070e35c2627c9db13ba191c4ea4c4b929237444ad4c49861e0c9a0d2ca25143e19140d24203840a080c02481c6988f191c3208b5a974b066c5d281b4988b00c461fc52b0369106e20d8415024d30ee2d8827881f704e4727819301f605d47434c3982e6) (q (ReplayFast.packedGroup 6 0x43423184230dda19bc0218adf15ce190c7698e5e80872b9c4aa8887069e23ac0018e4d1356010c5728641063e2ba204cc4bd17b9010e01b83dd1ce100de0218037159a0264263812d01d22b641ff8ad112aa05c4001834f11d6221c39c8def15b62b9425e819917ba0bf4374856510da3a8c50140e9898e03961fa84e48133255401b8acd02e2010c001834f11d6221c56a80990e722b6a04cc10d08c6306a01bc043000625541a788eb110e0c5c4d5816b1c9a2b6c04c8ad501363b2c52386730cee02bc333865b01ca3a5407082570212042c0a5805300b6280c1048a9915a209bc01b837119bd02660218955110e0d3c4758003062e26ac7268adb025e04b407480990cea1b34331814f02aa04240858b650412387454c833315a217341b585ff15c903a6443834f11d6016c074412d869e23ac23680e987fe2b4204cc955110e0d3c475816b025e154a01bc88712aa2b5404d84c1069e23ac0018e4d15b605ac0978043015a062c33986770cce1b5432d8e9501c204240a58209066600dc6f08ba31951010e4aa834f11d62b7c25b8043153209d40b6404380060d3c475895515be12dc2348de90e1637ac5ee8adb00862b5426487130cba1c3436688870c6604b4214809915a204240bd805b0bfa10c40748ae506660d1412a836b0a9e154438a8a02825b000c1a788eb12aa2b7c25b84691bd21c2c6f58bdd06a22b6a04cc51300060d3c475895515be12dc2348de90e1637ac5ee8adb00862b5438686630d9a199c44387f30fde10a4568805b029e053421e812d026205241b38515013205fc0b88e388133026404b864b0d860cea319c51300060d3c475895515be12dc2348de90e1637ac5ee8adb00862b543338e3912aa12dc0b88181021239842fec5cd0859144e1a788eb12aa2b7c6f4870901923df44d543518b9a3152021cadf00860d444d5448d805a01dc1d0c00f01550d46573834f11d625546f4870b110e199c4aa809b1ece38e2021c04312a9034e6f4870901923df2001c955069e23ac44385b9000626ac097816b01a60d4402d8ad107422b7c25b8de90e121c2c06486670daa3cdc0c58ad9015a033c6ef833902fe060c56a8adb021211cc217833315ce18cc1d143a1910e0d3c475835100b62b4402980d3000626ac2dc848d12aa05ac1a788eb01360e8456d810d08c61c1419c83330cca2e141ac8ad88743255404d84c102d60d3c475812f0a1e2d9419981091c763a54339866b1c3e062c36b8ad9015a0e841c18ddc86a3034c4aa8003135605ac1a788eb025e16e4443851315b617f456a84c1013619642878b650666042471d8e950ce61b2c330866b1c3e062c0a786d715b202b423683a106a22b441c18dda8cb3255406980031356010e0b5834f11d6010c56f45fd910e000c4d580d30a262b6c1a788eb025e16e44aa842915a211b432c814f02122d942fe8adf0d9a3e3a32cc887000626ac4aa816b069e23ac097865f0192154e0c580af148d144e4aa816b069e23ac09784bd021a118c0a7865f0cc2198c06486671bd61c3479b83391d2a10846f48ad9012a2b541998adf0712131c1fa83b481a7255400189ab02d60d3c475812f0b72221c289855315b60434231814f0cbe198406486670316034c19c4553910e16e41ee80551bf22b7a289c95502d60d3c475812f00b6036c06b8ad1031619cc333833915b601542148adf15aa30145b24339897a04340bf416f8aba0e02001c16f00062b6c4438ae707ba16e42dd8ae51ce22b7c1f8864315a22ba423f8eb282df221c721800315b605bc56f8339015a144c5688ae712aa0d3c475810d0b7216ec5728def0c12131c2a7855315a9144e4aa834f11d604341ff8ad515ce026c07086590cce3b4c71c433980062b6c2dc8887069e23ac02d805915a2280c57385bb1bca2b920b7c00315b6391c0b6cacd15ce015e18c8e788007390c05685b9110e1ce456f8a47000601561f883ef1cd9000e1a788eb08d210742dc89550fe61fbc6f4870b0e1a1c4c36686630cba000c56a809b186e03940708acd04ae015c02d805514060c3c0b6810902161e5454c416d8daa199c25b8e191c763a5428c833902da05bc7a84003883a16e44aa834f11d61fcc3f78391085217f4568810900b603840a6814f0132025c21e812d0262052400183670a261b1c19d45fd8b720d3c4758429099210b45688ae500b617f2721ce430e723a1a5c1c5990c750d461a788eb06a20d54568846d1705387e33586d70cd21b341a788eb12aa2e4456a842915a211b402d83e71c3d2e46260809b17213a1e7218adb1d0e37bc57285bb15cd3a1e2dc849903262b9c2dd8ea115c9390e4438adf1c86314456d8e391c8f25541a788eb021a12dc23484dd1c8e1c2a721cadf110e31444aa834f11d612dc23484dd0e1a198c366870b0cce16e418b8acd1d0e30dc56a842915a2016c2fe8ae5085a042472145fd9dd604240a6814f0bfa052261bc955069e23ac2348c3715cd3a1e1a788eb08d225542648ae7186e2b52736cad508522b42628ce8707e22b425e9c483016d2de63208ae8869f0d3c5748ae716f219045724b7996f2221c1a78ae9172e2b7c573861512aa130c23e8e6d099e392c56d8e7f09ce10442638ad50136314456883f915b20e14247866f17a6385e0ae868106f22fa2628cb79110e25545cb8adf1cfe) (ReplayFast.packedGroup 6 0x1f4c03386430f9d019e09c8e8900161ed405b841d0f8a028c29087bc801704e472b810900163a2405b8317063e2f4c3ea87b70ee21c443e380a309c21dbc3df400b816e107409c831706360c7c005871716f2120c72b8e8906b6059473380670352075c228879f01f6040405d82c5058e279a162c2c513ca0b1e3898c3f0e3e1822162c41104da0d246c58c2d1b6a27ac4f6892913e60b1c162845f06a63dec7634451803a049a0ebc13902ca06a40338a3f0f6628b44f4879f02020b643898dab1b2230fc0eb84508e2f0c5c18f871714ba29643208a5a8e2f0c6c18f8717149a29243208a4a8e2f2a3418f8717147a190451d4717816e0c7c1558947016e0aac320894480170c7c3e987cd0036002c05b841d0272049c72b435f8f9a1f4a07aca950c8e2a5a05bc35f063e03d454180b70906191453f40b786be03d43e087c3062e294c18d8a4506b604e47888161016e1e7c4f78e67069228d207ac35b0272393c18b831b063e136420a8c7108ee3c440b08165074e047408a8e6700c22e943dc87170f5e1ec43cc87ad069230bc13682d901ea221a3dcc7d50e23190c3e8435f86be1c4439c8f7f14bd1c461af81391d1229821afc1391c9e0d7c3e287c70e2e29ea1afc36109b20c7c18d813908fa1c44051816500c2195c280850b0f820d7c6f88e4b0be11c463e18e4b15f514862908a7b0f861f0432b4521899a04e418b831f0822148425e8a8509c23efc084876f0cae1f4c3d887b90c321c4232bc13908fa059432b8c6a8edf12f420884cd0f661f543dd844d0e2305c43884521862e0c6c18f89470ee225043b7847d128a1e7c05b86411ce235c41ad81391d120c5c18d877112821dbc270847d1f7e2b9449e879f1cce36e2222c6b10dce108a1adca8b0272393c744835b170a111438b831f14f229a418b831b12760f945218a5114e224fc1a78521146524ee2228b85062e0c6c5208a4f14be24ec1a78a2f0a432f4c3228a74888b1ed41f287bc86b70f7409c831f0176064c254817507aa0f5c222832f06b6148428385a095172a1453cc3dd18d529a65348a7907ca2a2a5c2c7b707ca1efa53aca6507ca29d23e6c7cd0c821f3a07dc79f020203ea102c2011eb608125bcc139022d2dce0e68dac96cb117c60e4b11826609b472a460d86de1832574c11d085d17f608e85fc92ab11f44aa8eb28bff016c235812f1dee17fc1d24ae7977a014c02b43c38bbe0f0a071c6650cd61ab439b865b05e618ec12080e28e230e1437b8bbe8dbb1bbc37185ee874b02c41f38353025e1b745f04359897e0e141f1835901361c4436983a495cb00ec75a815c95b705cc5b98c3895b3131c73f4ad581363212568c31d00052b361fe8c6a953311b402d8ef6948f12f474e427188be0cd41ef835304e1280e086805b0afe2e4c7d549ab813612224aace71093a39fc24b8f130bd6178c6d087391efe0ff42b085a304d23c542818327056a17521d2c62f074923ae0b58198910f35bc0e58da88feb0bfc0b88f611d8d0e1e0b583871c4e06323f9cec702221ac4373857e8fe31a1c16b47ef83f209721dac13507691e566ae82911b111cd625d85648b631cbc03c42b18b620ac238acd2103ce342a145c1b905b235746c483250516363a389c7131b5636440e58d748e271c4c6b581d31ac11c4e0e681df1b091c06731814e8d9f04cc38042a985b60aa2363cc6303523472361cd331cf634f2155c5bf05ba0aaa355c2db1a6519862598bba8cbf12dc0b58f171b9910ae21581218b9a04820a2c015003a0514342465d8b82043c29c82db1621196623a860e8c97178c23f85590c1d18ce6c981e31b01159622f84228aa7372c6394515858206e4289c2d904da01546c444ef83161c2421b84dc869309b416c8db480ab135c0128055074d00ee01d83488803043c200447382d6118c5f5443188d20f1e0998bf8876b09b40b983011d090dae261830518510216277808485933a0c16443678d5638ac61c4179803200740bc8bf286a305ac76741878bba061a1a7cec702e20bfc35a866d1aed061e0888186868b01647664187897a061a19dc173175d09be25e8be282ff1304388416d80b631d20aac16b025e3a6a0a6c1091c89052e0b58f78829310d474241318b320f1a096c5030ba9045e0368dd481ff11e41fc8f4d1e4503a6074857e8113179c2418ec91c16182a02bc353070a2f6c6f0405589463c4a021c10d084100de23a8eb280072b9c0218adb12aa0d3c475810d00062b7c321805715d22b3401b8ed28007000c572808915ce010c56d8955069e23ac74786ed0cde043402a408996f22b9a001c089098e2b5424b8955069e23ac0218adb021a000c07f8ae91efe39c456883fd0afe2b6437186d91742166452340ff92aa0d3c475810d00063c4c7bf8e710b222b441fe857f15b203a637186d9174102264aa834f11d6010c56d810d15ce37bc5728e8f0c821bb4574866f00ab0c647698acc80871ce4573804315be314c3218ae51c4a2ba2021cae715320d3c475895515be130c3218ae906322b3474b80378cca03241a788eb00fa0c7c4d540038fe21fd4443803707ba000c6fc8adf18a20fc41f78bef00aa2b4456a838906aa1c3c19e84731c3a13247168c2506fa0ed4296856f0a7e1cd402380890a1a1b3c08b85ad01fe308a001c00312aa0d3c4758adb097a))) (q (ReplayFast.packedGroup 6 0xa520a2c1730ef1048e13e883b0efe050414f831d02e2206c06281411052048c3b1831f0eb6178c26b81450eae11fc09a8bc50ebd048e0628141103620a41768123021a0c7c2f184d7028a3ebc23f80c910121c247ce41238282003400e812305da142413f8ceb05da108c2368ed3104511b633280c9063e3eba211c0c5028211b440d800d003a048c414851705da141400c8521042a05c42d4830305de108c3fb45a99c6e06042dc86671d661c2c23f8de907ca202a290c4ff002a071a211ccfb058633f21afc2db04da33fa14fc5e309ae11d414ac31f0a410a4e1af829f05120a4c14a427d8f9609f431b84ff0a0a16a400c881b018a005421180cb0b3214141768019042a330469582671a61108e18d859905da142400e84ff002a09fc0e384231a8634e41618d2488471a2c3f6427d818a09f43a7441799b633841618cd0828305040628829063e0b4a0a0c14106ff031441482d38b5620ea13ec6430ea5050627f81410846031440d85050b463c4c30987910efe3c0406487090ce61abc0b387df1c4a1d444148c0f1041097e0598cba8283108c24180c505da206c2828417065e006427f801504fa1b5416983090282030c10a85a906fe103412f882907ca0fa444a437f80e615741bf425f989a2edc12f8c0c8dab2e5c3f6427d818a20a41768b970a12007427f8015027a0c242f381c305ae000413e44238906206c00c80150846000c18481410f221f2c0658f6a8da73c5c799468b8c861fda221c4830b6e2e5a211c2ed08461a2c22146c9853a34ca221c01d0a120b0413f84ff002a208441d8443093a38942ae81c70f421f7a345c5ab09c1108e27084230b57190c41b442389c2031423684830b563c2c0b2815d0256042421187830f2e20f418183868847057408484831e16117412c85b908461b8c0648f010f2116ae2d584ff09ee195e036806f0ac116ae24e883a89c30314414446d88da1df4261883088db12d425b87808887120c20b832f003213fc27b8015093a0c7c169856100da09a419380cb040a08a407b44058bc6141427f8c6e818b134c202830908f6206c00c80151cfe31ac24c84c7018a110c3f288190f121ddc181846d0e9a030c0588cbd1c920c9404587d8888711ec2028c6b1cfe126406284d30612206c266838508a213844aa84430efe05c432886730f223c0400144e19036101423d8c6b1cfe1264062845108220e141ee84c7095e134c18484cd001a007400c80150156030c270876b0b561d140b883030c2e026c24786fd0cde1b5c0c28b9102120cd470b878689c313843c087530bf702c456a44e182e60e1426686170ca21b6c33981731e022f943a444518e722082062c019002a04e4785819301de0312202c47b1036003400e8019002a13840908657080a1e2c2fd8e71063e05040b883dd0886209441187e90606114444f8f7f1012305c3e144058cae12e4208881b09c21d9c1c284cd001a007400c80151ce21a2c3b585ab02e2043430b8303091e1bec33786e70ae215fc3a284050f0d1a2e40d86570ece0034090801d02461dfc18f8443097210441c28391099a141427b8171091e1bec33786e70b1e20dc08684b908c6010c0b883030a7206141ce8d0706261f7a32bc1210d16195c77c87608d173be4409465789c20484006801d02463be4231847b0f121ddc0a08171021a20643f28c1506061f641898cee89c3206c32b84e08d0b0f7c20f4657824206242e186850886195c3b446858c2e195c3b345c388f6134c2e14657870a05cc266807d0ce61944410464f825e1a2a2e1c5e30a430c740a244e1801a141400e801909ee005477c876110321ce409187770b1e2044181810d11d618ac678441f897e104419a845f0b861b4c371839f0c56107a236c4e1102d114606684cd07220e142608571013602ac3328b8d0ded110e30c8617107910ae196800d003a11d4264842b1cd1110602d880a841316e429d4121865a003400e82090242143a1b4c5cd08ee2ba21afc29f08860a1c1488d7886b707f462241418bce13640a08684869305ac77d8f32858b119475e4275896e09d20aac46f05d20552080cf9f187d03d60978a9880cf019c54240b7801602dc542400b951e040407a800b098e0ffc6f78a648017002c162873914fd0b167258a7c80172a3c20882c5063e002c07a8a910c32133c25d887314c62a345368e7112860fe40b8830314e60e1437b86650ae103d618f80f515210b1e2dc8db281eb0b1c162800b10e603d45468641151d03d66f7847b1ce2250c2638a8f07ba05c453680f511b604e46d981650b72014c5e342c78e7229f2162c31714ad075e0688c568393049c002836881eb05c4236833501360434382400b816e2a14005831b063e028c07a800302662a445468a73099e177c7258a7d12863dfc201841108c604345318a6d1cb615fa07ac0f502030c7c08040fb899a03ea080c641152103d618f8a97016e03d454440fb87be0d4c20884b9066a193c37784410daa1b2436f8ae681eb133c005831b01461ce47bf8403149629dc5408a6714de04cc2ef841108c612e41a983350c9e37ac02189448017002c46d40bb85b6042c676406780ce2a3a05bca8f063e019e3218a908017002c03381c9063e002c07a8067950a019c005813906360c7c26c847d15f6195a033c00b063e0d7a005c31f0016) (q (ReplayFast.packedGroup 6 0x125c290858f0052040418182250945129e30f861b04f200cc2c7802902020c0c69e8d111a6a0a1447189f705be000a251cd4d0c5635421a2c69f0689127e29f852504c615821a2c8e303322ad2185c53304050b961818171098601f433986670e66060c27e8634858b0b6413682c48593042c1728344858b06e416441d5893e16a2083c1711c521a7205cc12b1e2100ce0148101006602e424b8e7f063e041c18e8650820f125c73f88271052186c30e849d090613b40ea85050006287c28a8a84817300cc18f81010052186c30e80b90f1e1e4432389db093a120c27681d50a0a000c4c28515131d02e67248ad0806700a42c781010c3e186c18e82790c7a125c73f84ab063e0c0c0b884c30c3a129c30984a309ae2ae43ee899d0fbe000c78081350c8e19cc33a83871582199c35786cd0212096424e84830882192c0c182f302ba041c185854f03aa2a8c04a820700a61cbc01982c5003e1e3455880b9012519663238ac08ca32d5c0018f8d13a918ce3238ab88a4330d429044ed89ae13b2105c45d1d9d04062c780290c3e18cc32c8aff02020c7c4db41018c3e200440183050c361874251849709ae191c583836b11e6096424e8483088214142ac81d5041615842a185d514ae0c74503812b0202000c0dc82d90ca1196630f86330b1e00a424b831f1cfe26dc1b588f28c0f11d430346518f2a0e1a319c61f153d181e29385c90c0d141630d861f0a0a09e22c7c61f12ba0c74014894b063e163a2fdc2db1c89163e49185739c92000a294c07d12b90ba6174810f0b7e3412224c58f1ce9052e224858f1d4100a64be831f02962b0c294861b0c3a187c3098497063a39fc13c857315c62c0c418882f093a120c0ea80288a5317ec4ee45278a52149c73445fb82962b0c18e8b970c3e184c28e8b088bdf0bfc614414b8bf60c7c2f78ac308d212dc085861f063a18cc0a5870705b62b3a319c9bb055226ba2fdc31f158617bc085861f0bf62c0c4ec8071063a2b8a2fdc31d063e17bc56184971bde1ce427181250ba6116c2fd82e905b62baa2fdc10b0296274468245ef958617bc18f88c48bdf187c47b8613063a14744764573960627645ae857315c5173e60e8b088ae70bfc2b945c3801201e22d5c13d1d1116a625b86c08b3f178c23d853b0b1f149c3074587940209b450245579da63d7c67b44ed86121412238c47109d9148632685330615147633c8dd28a2f09241268d9c8a0b186c30e84a309ae04f42418ec90c9607542a1808889ff120c73a41ab8a3a06ac2c343478a520d1a1b9c3731d690ee62508415092614d43468371077113f604a8581046913de2518b8689df252c0868ab484bb07d412e40c189e213cc2d04019802a006406044e188be3a0224fc6710d390cee02d833a890f05ac5bb40178022005c060402383ea008a236cba9015e2272228c5bb0bdd113625e8df682a311bc0a84271897209c2021c463008511062f18da081d703ac499409988c60262211c33108450ef61de800c868713241a142658b6e0992219c4cd16dd108e5fb800c883f389c2b844099eea071c0278e04880b17942a28be8879313c427e85e50aae19642ea437f896e1b4a011c04900450cb605b8322862338f400142d389922fb20efca1f142e219a0e9c409093e10320e5c1df039630ac0e981db1ad9077e169863303be079c6c342d39aba356c0f68d628397072c0e88b72852316f4597427d93ea27e432189fa848b0a443644149835a15820a0c0030372289a061c4f51c6101de2418f0a80e30bfc1368173026a0b6c614814b090e0522014ca890a2a2882006c029001a09f44144029801a17cc28484f700521ce42e74029906e206c006802900ee050400a8189003217cc03880c30b761d440588cc280ef0cb42878077001a0914411864106322092122c77f00ee206c0068029062a13342088461048a0d4c16987f70bba04d437886751ba50b4e00685bb00ee0c6440d850509fe167c1888d58848b203418c8641101d07760868cf282830cb428788208243118420884cd06a61b7203bc077100500a60148077001a1e4418f88070c822012014c3170f2100361698791001a048418c883a801b05041bf84c70052003441984091ce100a60a0837f098e18dc09082d310361414284801909fe13dc00a859f0b1e07746aa830f04ce21b46a780cb005218bc1228a8e801b05047bf814106fe131c169881b001a006400a80c301561dfc40b85fb0ea10dfe0a08def10650486419814100ee206c1bf88071bde1dcc1e481210ff612f43ae846302d6131c402844d0ff23b3c32787d709d61d2a1e4c77302d6134c26683091cfe1ce422687e3098e1fec3fc83850ca219cc6e9437f828220cc16985c31cfe125c202418f82d6063a0cbc5df032e374a169c077062e200a0a0c14110510a7e3658bbc828320cc03b88030a0a13fc169861f0b463c4a091c4b702d60fa405883c9086613ba03bc077106609f403b881b1052048c3bf876702e220dc1818e8d08a1048e23e87391cfe31ac263812307ba1dfc41b8821102e1e441c28359083e0504405412389220c7c18d8122852b04bc6ec427d8c8e20da0a0c79b0ea1048e09c8afa818b13045ca407780ee05043b34077818a050409184e104fa033440d83e9081a0334006801500ee1104633427d86fe178c26b814108fe) (ReplayFast.packedGroup 6 0x4b608884bd069a3a9a08ac61902e63b6403e40bb890616e473a40a58a9a150c0e5409181221c5468e4091812235040e68d12812307440ed8d0e80d7237452589931502023c4a240399a7a31940f88d4a802b016416f86c6802701ac009801506320c7418f82630251004e00a831f04c626141318015063200e4009806b140e1ce449884c3060627c450d88d3021a041a035c263144d004e1318a2704c6004c00080151cfe124c18e847d074e0c6418f8003130a281c49880419e0219cc3578313057900e6133826310d10056009831304ce098c12a801500821ce401c8869143614145138e711bde0f7449884c7141a026c0988a1307f22824501833511a62b946d98d470b7218bc39440418072098c5088a1e8073098c514401584c627c2009c01300720c6418a832504c609f4004c01500d6010415080091f7901ae00a8dc1056213d43d385328027098c1338325002600e418a886913ee1ce403584c71cfe37bc09285d3054101ae0018985143624c45068135009704441a44039864a098c00d89f6803b1ce4093401b802a006c29986870539006e0da8015802a006c69a8039052e0a6c6868c351a75006e142828905060a1c6a88d11186a33ba00acd3d1a661b0c146828f19da30d46a24013864a098c18b831b0aea004c00a801b06f61ce409282a10b7200e400e89fd125623244ff846318390076136801c807334cc69a829919d5007646580bb1259006e7338c3b05410056009857506360c5c1318003140e24c415488d28027099c1318589143e006c131826700260044004807900ee17e2009c575064a004c00a80391cd50056299829d005e046c03b85d28027098c13383250aea162400d831b062e09dc09c831f09b2007403c8013002a011c0258193094a12a40208109024e056c397806b07aa077c048406b8272064c254826304ce0c942ba85890036029418f840d07b603042a38e1b0b4215bc11e82390a660eac03540a5855e103c048406b8b5a12a40b484990036098c1338589063e0c6c18b84850bca1724286858b07760ecc04a83dd126213f4381846514150106150871f05390076785815d08ee049a00dc26304ce162409c8575063e0c6c18b832500ca309c240806b02c2106c733837b0036045400e833d08520104006812d014a007c3d486450f45029626484d902ee02941c5842f095a162c2d7412d84c60c7c09c848104ce1624613806b02c2006c192831b0aea019418b8e6706f6045400e8041001a10a438f84c90836136428d833f025a007c3938177014a0c1c1098238825b13f43d2404188520cf426a870f184a03042a386030abd00761578091081602f4020801c812334dc69f82831a9100765d280ab003e0074151404180821eaa00ec76d0e8e026c3ce401b84c60c9418b831b0aea399c1bd810908360c7c26c8267024e006c00e8175032607241aa8edb025a0f443878fa109620fcc048437b940a161c72c892e81231c3c1aa8f23071a02441bd84f10a822dea1bdc37b09ea2e042f8858104710dee7b887270abe0dea1e8c0c108960f442a385b2825b0d542ba831f06360c5c192826704c6125425783f307a603042a3823d0b4204b429943f380060fcc503826d0bd234d414d8f088b1304e439c8c6b1cfe11f424c8fbf032605940e4802f008e0fe403c4581986a0d6c304457584c627da151cc93191a0a5c64a429d854634f4688829d19dd0a8e2ba8d0f054633b22bac297053233a2299ce6f0a660a9414d8d0e8a67351414b8d14855f21a41f78a0c836b06d41508dfd00120aba0dac0390c4a13d40da45058a0a289a290c493074d146e26c848300ee2fa471f8139005e106c1b785b08a2b04a451345118d76234a277ca1f09de289a0bdccbd02f632d220fc41f1ba514163208a2489fb13bc255c31f0253261450f85f90006281c49881290956287c277c643145112ae24186171e02147433986af13ee0c4c02a82bd860633dc69e82c31a3d04a618184ef09560c0c30b816b098604d4780851d070e19cc08486670d5e37ac3998f6719ee025413584fd118e0c4c71282bd119e16e409486350caa0f742c0839b06660edc46644fd860609bc50d8e2513ed13be1818617026a287c780851d070e190c339827d0212235c357826f19ee287413585cd09db0c4c15e44ab91a20dac13789f51c4a2862217c4c91e510d2e1a5842e894f09e461d85b51d71072628881c884d33824036847d1e2209a478a813b026e0814159c0390e72049c15983268947146c1af86c50b11112e22585750e4d11c66f3857e855f0abc38f435f8a36009c19b429389923b7a0fdc52b1b85055629581fb0abd040623f837c81030c0c04040378c8e243c0aa89d48067191c4874029863a00dc3ee8033006e2f5c0cd84f90342163c01481010c3611c41af841d0baa0a4a1afc35f0eb20c7c724875486bf0684085835f0fce1ce43f54471840e1d921a2c6ad02cd00de1a2831f006e00cc2c781010c260c7446183c98a3a000a1a2c31d0b1e00dc08581010052000c172c26d0aad081e1548002806f0c7c4ce858f0066125c309861b00520404251831d068a18f418181710986187400188e30fbe3c04383867309de1abc01b860705e616e4286820705ca0f242904345860605c44ce84c3158218cc1a288e308e2042438344a3864a0c7413184a70c36))))) (q (q (q (ReplayFast.packedGroup 6 0x38ca225c1a705d911262028088887b17047b4891c886738a4739415b827a179c7928c0b02b63b22216c30f11f1107e088857e88370b8c4ca441382120434216800a881704341bd43f78c2a185c58743f58cc615a21f9cd4f049634a20a1c14309a90f9e6c781b9131d0f8e63c80cf19ad057e25e84c1165900ee75a803b02bd06ae08681aa81c7038c73f43b189660ec21a5c34b1c210f7e2f3844886bf0e741af414b88ae052a021c4bd0085046e23b811a80af0f7c02b436f89020dba1dac61707690da62318e9e869717cc70741d798b6324406a81d6866330244c880b313910cbe057809b090d0a763608c06820b0cbc198829c80df0b4c24182791876041473384f500de10b41a542d38b9a0da208dc11b05a50da6750836887ab1a9c00143d38d5a3b1a08fc11f0a4e18221b4c5cd0bfa04741b4816318d218221e8cab904da042c2ab41ab897a06aa1e0c09b18250eae2668f1e860f0c1c15d43a582d605c44dc43a1878218ea15cc11903620ae21bdc09b06f50e7e22f8aee871b033c652438b91de23ec5b288de80bb0fb402e8faa86f711c40be435998320e9c6c042d785da0b5a1a6c111021a238a19fc1350691018609d806102c90ca60a780db06710c1e75582b885db11642a68cf4817702ec00142af866a2c9214cc60b1c16183a14bc561039506ae71a857e805700ac0d5428d8c4e0e7a11bc58d1f9d083e20e85c10e39077e66b8db11b4502ae01680070155064e40b88150b3505ee1618d2c825312940c940e38932064a070c129130d021628185a280830e1405a8f2d087a3bba01ace271ba5002e4ba8b51010a002c070831900820c5c01a8b2d053239c44e78b53156a000c0b58615060a107c071889e810b2d44005830d010a0c640208317006a2cb414c832718d609541ee89cf16a629f40b5861501c6227c0a2c09b01ff02bc5bb40e3806a2cb47bf80fe81c30a3418c800a80830c54005cafd02e202140208139006a2cb42608b510606185c070847d063e0c6c5a980030bbe051417684e318d638fc03b889f09320f74005810900a6026c0c98185015a038a070c04103be2d32020c035165a0214183804101c2227c4e78afd0c6e2d441818643083e2d340018cf90519038604280410c6e00d45968b510e82190c5a68f7f01c239c467c80ff87fa0cfa070c6370519010601a8041113e2bf4596809b139e0abc5a8404195fa2d4c04284d7139e29f42688041169a11f47bf89551cfe09a458c8b4f092631ac18e8a1b0ac611ac1d383fd000615440dc85ed167a04d42ee8bfb0da101065a88617052e0c7424e8b970a3a010455a4085810a25d2062c005074102160428317121602140bd8035165a031444f80e116a2273c58c835908f22cf41aa83f909be03fc24a83d5061e2fc4349867d10de1dec1078263046e2e047dd42f387f2139a070c035165a031444f809b07da016c4e78a7d015e038473940c582f603147bf8b18818b05ec0428035165a0c641468e7107fa2cf45a980c517421b8433d8f7d139d038633b865b01c103162cc8a7c810b2d440bd80c5006a2cb44858afd05da227c30b830302e20c7c146831b1ce20f742b886650cd61ab439b865b010a2cf41fc8b5300062c6453e85df00b60bcc31d82411f55021618181710ae219ac36b8b9106522d4c40f808485db185c18f831b01463dfc19f8b52818b2d4401a82ed1659021618185710cca1b643568615099e13041c283e3069a164c2cb80c50dee160c21c841305e602145c442ed860e130457e890b139e0c0c03e8c290ce62ad4333857105d90d361f18432867f000c59e8b19078629f210ec5e30e5a087219ecf3f1ecd0c1e0b5817113650abe2448a7c82f705ec14cc29916990a1635e840a82f725d457e890b169a05ec0efc31f050905ee5a68307055e077c0bd836b15690c1e1578035165a0c1c064870917860bb6275889e82f7243456e82a9156d03d61e386a50d9d0106045804104c6037201ac0f515b200d207ac0351df20bb448580f5006a3be40bd89d3063e0a320bdc0350806227c07a84c709ca0fd477c83ff02f62c6a07ac0351df2051418f80f515f90bb618c828d828a2d420bdcb3f05062d520a2cb4f0c822d4a01ac391006a2d32080c2e1177103d61ff84c71df2138c272840308b60f741fa889f1216273c58c8b4f167a04bc07a8145074a17dc245403592ea05ec1468b2d052e0a1418e803509d6227c24e85e3063e0c1c06487090b522c646b3867301ba0c4c3578b51057a2e5a01ac285063a110418f849d04b2178c17684db0052175478985eb0a0616442d18035113e0c1c33b80c90d321c242d48b191bbe359c0568515113e29f41298b96806b120c1fb865702ca057422a8137117e00d41db8101093e03f2183c0031e02273a0bdc17b055f0c74142417b851a000c53e828512160aa455a813316a213ac18f889f06060c4c4e78489070e02bc436810902f6013402042a3986a02420b7c07302dd0a860dc8d8e853b0f6c006429986320a161428b52852f2d443238b4e851b0a145a9831915f90a163218b5085070f9c2ff427782563c44513415f88fa04e40af42479b4a092466e423d9b4e091c66a421384da1aaa0efc9a713320aa44d941b5897213820bbc171136905d62668b7082d30fac1bf4071821601c20adc7ef05ad04c60ad841b089d) (ReplayFast.packedGroup 6 0x14113821b044a033c78980db09e9033e2778067090e0fcc06781e503b1008606e810510da0eb401c800501d600ac789802301b627c4010887281d7019c075848681a308f411380d081bb21b401c8549004a00142b7869681a3034406e838e81d70344110802281bb08941cb402181a208b401040db833a151429285590ac1033e6be8cc7049a359201cc327000a089401c409d8cba000a007c00f1ead01fe112800480a314b41534039813a004a016cb211646191c58e402b86320c7435c402383c6077a002c005064d00860f08d6918f207a46d7400584c600ac00280210a920c8470d40218042099c01580050326085c011831d072e0ebc2a581bd1d9201ea011c1930056001410b81a9072d0086133802b000a037412d800f009e014412e8545004200ac00280dd04b6003c2bd804f00a209742748219042e064c011840d06e213942f383bb0922126c142402387b2036c1208d7d03ca36fa010cb7d16fe37ec279831504290016010802b01d608e40028dc9005a32040118192805b310462181f303520ebc1338031009204fc1ab8078800b00846208c43005603ac11c81f30a8a05540fd847f000a009412d85e7009e0bb2011c1f11b79008613380eb047200ac0f980f10a923f0c01281c300a2013c0ed898b0042008c016807f0bce3b24307847f0072144203fc38f047a07c40ec402d995e3394067831d090d00860fd81a306c20ee45d98b99187a0d7c03f80cf00420e7401641db805603c40118c64834714ac6fd40f184ce03c40d1819300a600e20ecc38d19b9068e078802b01d608e40f98c6503b604fa078c0eb047200ac002c19d0a8a14ac0d181f304b603740028051009e30fc0008dfa81d7088c01580eb04c6076407881db8a2e06a476481bc83b303ac1cb819384c6064a079cec9080a071a075c02b01e61fbc07540f383ee13a4012825b09fa03cc062831d018216946ef8e0281d7099c01581f701ba0c7412d80c5044613a40c981db090e076401584e903ee096c1ae8067016603aa120c8731136166445541db87e6019a0ecccc703ca33720e8c0b710b9034606883e2805700ac193416988ca05a2015c2630055036e06d8cad019e338a06dc0db01ae32220e7c0310e3d073618f8514832713bc5138319063a12aa015c02b064d00f630186051c0e08fa016ce01013d00ae0098267005a073401e802b013a085c0c985e3093a01ea0c9c31f0062066c295835b1c4a002c7dc81cf08d614341db824f0b8e270459888970326285459441cf8bc6135c27b8f13048208fc00c864a839b00b4240831d073100f601e8012805b06f4277802d04ce019c01e81cd042e00c40e78609186a352c0e8824703b6347a0e8c77b1c2e11c20e7c03108d60de4238824a807b347c0ec8d3c805b00ac13381cd042e0e6c2d281bd090e019c0e783b705261a34016803d06aa377c0e8860f070218243bd8c350d0107461ba8c65192a036c6a441cf81aa06f42778505049e026c3268535193a32b470681b907de2b7a0e6c09d09dd03ae5fe8b40813b344468f81cd1a7900b623a847f0d1900ae10c82670446073c016857d1f421f6c07583910e1e004c0e8831f063602dc29f8375000606e42d08d9b1abe363c6ca856705b200aa016c1cf013a00b4111809503a2004c18c831d063e135c001840f0bc60cf412484d5048e06e411f82d91b3635fc1bc83750ad6122c0158d94867b250c4c78a8f067a295a120c5e309ae04141258f1309ee1f24120440f89c6120204ec22303a202741258066813b030404e84e0839f088c0e743bb881a0dc41b6849309420a161dd8284881b10341ae840e864315240128321038501ee307847f00f5145e18e81a88643003c19085a68a1b3acc304847f0a56380a1cdc39b00cd14165988b350c862cda019c9170066246227ec4e1063a009227ac397002513c61cb84ee89cb06f41c7831d01ba0e5a271c24709aa073468f44e18a7e16942d080c10aee3ba470143999dae000a0e8c1d10025073e00981cf0aa6363a0e7c399039e372c6b9439998da073463e41d1873207446dd81cd1af5091e1238d8e84932f345d9824917e913566b28d5f0492331a0e8c1d107310e5e1cb8d7b18da07c46b94397872e07940f38c7e872f36ec0f48c7c83a3076c0e88d72849f093c6e38397196107be0f788d487e731dc641824d18bd0e6e1f98d1e873336646af81e71b1d0e5e1cc8dc4849f2e3c1cd83971955092e1258d9d1afe0934665424b849e145c1258ce6849f369c1278cd4899b25ac4b7864112d912e60dc800287c70f8c65044b38af2308410f82148963171471044ad92f612a64be84a58c8225fa24fc53f0a8e183a245cd97072e365216ace3d108d080626b8201040a0b54702413f806204fa244cb331662191c59a42838506248a243c8ab1152190c45044859c922bfa06cc97b189e25da06ac97f12ee190c4be40d181aa31640688c5e81ab035406c8c8889032a345428647151d09062ac823f80f201ec241872e837b06f46238fcb16cd08f645488a10c8e229a0f7c8d10c86235a0f1c23d048208fc67341e183c231b40f78d7a83c3078c0f08c7e88f3216412b894288e3011c238446b86f211aa238c0ef00f111ae29f81fd1da103ee22f80fa85e711e417940e38272038a22dc45b10aa02d4426445b815e02c449f444f88fa)) (q (ReplayFast.packedGroup 6 0xc4c18d87390016039418b80bf013a2bcc1ea8aa8817f25b456b8aad0d4e2bd201dc31b0e72002c0b681f100760c4c05f831710f6000c44a87f3111d02fe0728897007707c40b680391bde0c6c25784930e72002c738847b01ca134c17e831303a607dc107809b000608bc18b80e3027200ec71f8221094e0f3405f810908b217940e381f3066a329c65182c3193d07ce55181f315e108be47e834d11c615fc37186ad1d8e0c3c479420f966a000c5548b130222170418b873515e60f4c37141f782da0bf418981f106361ce400580e5028e049410781f7045d083e0a3800304822cd20fbc09b05fa04340be81f7041d08be04d810d08c60dec0be8aa715a60fd433441f180720c6c39c800b1ce20fe4117831303e2091c43d82d50005091e454822f807239c41fc816d099e37bc18d87390016104425780e5062607c4117861500060d34120824711c624241c2830f11e605c437c8ec6848f026c20882fd1c7a05f45588665061e0eac0b88a9e84832aa471e8900845f1ce4189816d0636002c116c30f00062b0c1a78b08842b05c437b416d90b200e423d82151ce2074c0e183131bde0c6c249873900160f74269816d00ee038c09c8e3f008e0c941e6824308b217942f08963043f36cc301830b0ba905b645a8739062608540e1831b001605b4187821e82db25944ac816d129d087e45a809d929602744ae421580720c4c39c8e7107f207c418d800b12fa22d4188894a838703944b4411f8b9a070c08f41f78b7219a4373809883bb05ac0c186650192374c001411f8b9a11ec07284c5023d070e6fc850f06e21822082ce7f09263dfc23d84d31d9213fc09e8e0916e9015e635802300ae38fa05cc6150c32258202bc2b506f2182201cc0b9095a00e439c800b082203940af8f7f00ae070c1898917159a2d8c34f8b21036a1b8c1878104838702e425680390e72002c20880e502be015c17e831316c61a7c04c88eb0dc6276c0518317020b0fdc5a281c3160d02e60728057166500e602b8039114d015e07281dd1efe1ce400581f700ae11f4566819d16ce16ec59b8b2504e217d42a88121017228a202bc1f7123612b40ee8739001604140728f7f03ee2cdc0af81fb08a21ba436b86e30db20cd42dd810d0626099c2e981251a123c7475a80fd00ae0ff40ce41fb9efe2c92082c1f70e72002c48f83130ba6041456441f7895a077439c800b01ca3dfc2ed864103ee11f46358acd03c22c8c1ee8b4706a60c4c561869f0bae04842a8827683ef190448c8739062604942e9864100160ba456141dd80723e0a0d1c1250ba60ba2040c3850d0900e639c80e505fa02040d1803903ee002c20881dd042a0c4c2e9830f07ee087c0fd822f1e3a08841d2869f1aae354c2b88bdf07263d4a110c47d01ca038c09c8fa102c907ee10f81a3010207dc18982150136002c07285d303f618ac64d421f83ee0bf4189821503ba020406682f303e2276c0bf8b44842b02040728b3283bb07dc00580e50346020418981250ba6077448b820f821a33cc645862b045e33c20eec5d3024a002c4818aab052207720fdc5d3193632642e0852f192e2a920fbc08112f5068e04080e505fa26040af800b03462da459c8c6b01360c4c563811103b2278418b831b161a2bac0f9c17112ce3b1a0ecc09b02fe05ac6098b4b07f22c9a0d1c0811302039417e83130016057c48e8b39158e0434231809b02fa19a433186e70ad202642108aeb0666068c18d834a834704341bd8b2702fe04fc5c58b4a81030334040800b08c2068c2dd81d90626174c32081e9013607cc4ef81f586a22b120f9c47d09ce002c07280e302723efc0b281c906e63e841fc82af196507c6071813903923efa0f4c0e5166d076625281a392fa0bf4189800b03b2068a0f1c1710259076604d81d8834703940f08b3a8103020417e84a90016026c0f1864103460c4c473812d02e210b20f1c0810952002c189809b05fa07666198ac2810307640728b2d03c62cec4838081061e2bda0f1c0e503c3190459a41d981ca13320e1c1710755068e0868c311d1d039656c840301c9064e0e1891682eb064c4ed40e5898e37bc26380e50346245c39c81a302ea002c0ec8313024a0c7407885bb0ba6077e1a6869b1a0903c62e988e50e3603c40888d0483b7064433241d98346070e48c8641123503464d0881d01a104fe0b5812f027d068e39c81750016043418985d3024a1a7c679419d968e19045a4419393be19044ee4175916a25ec0ba84ad10b225c418f828282eb0ffc4b14039897600e20aacb0913ba2cd45a38b2316a218640b9845f066a05d414f414388c604340a7413f88c6291c086870081e320740784105824a0ba2079c1730c9d03c647282dd11d903b627c85010d061582075c463021a1c0476940dd929a260445b810f041d036e10f814281a304bc0b584bd021a399473b40cf821a3e6c73b407f8bba0b3a03dc3c501ee1b6c37080ad0dea19ec21d404985222aaa01cc4bf1659008e23e8f0a800b00e40028327009203b40fa80228093012401c8005064e13a4436804d063a13c2024c07f064d00ae18c81bc800b001401c832703ea0eb4011c517037a00861d7854b0092096c079807a800b0eb401c800510da0084011868f01a1008e01080dd10da00e424081bd0056008a010c02101ba041443683ad0072) (q (ReplayFast.packedGroup 6 0xd44557405b806a07ec18980e500ae1ce4005803500760bf402d89df115605fc5a482f31649016e4e28b3b11322c54557816b05e60d446bb8b2b086e1cfa02bc97f006b00e423d82fd0172016c1898e710e72002c08281150146015c30a803507fa0c3c03d890915622be40ad811101d6000a03dc16b0822130404083ab00f62a7a01ac0b905fa0c4c02d80390e72002c0828115014600d423d887b108e04440ad857f00061b8c356830f1d8e223a075c0eb0afd01ee371841e80af0bf405c805b00721ce40058105022a028c0b58e7107ba0c4c260803500ae00ec23d80e5023e0ff4187826700f503ae1a286e280f7133c5848b4702aa03ac30c838506a6014c04a807a81d70cd422f80eb1231047e424887f02b60444445857f0dc61ab4763830f1125045605c810502d600e439c800b082239c417e831300b6130401a8057112a0ff408f861515462c5c08885c10229047e02b8b22822b0eac33286e30e6206440c2410580721ce400584111ce202e4189805b0982015c267803b137e04141fe89dd133a271c08883850afe1b8c077830f136d043e7248842820b00d401d886081d736cc2dc8f31168d028e0b581aa80b700d405c84cf007211ec07282fd01d6043c02d88970e7239c400583fd0822117c1378b351552240459481110b82056c1a987350006028c371405b8172043c0b580eb006a133c01c80e505fa0c3408f800b02be104422f8e7104de240467c8b350c2a225c1fe8af30006016c59440a38bbe2ec202dc5df026a0d4c37986f110d619ec39e83a1187100d605c803905fa041401a809b07da016c0b585710cd219ac37386d706261ce4005840b036a0b1c19a8c13036a0e8c31588e480b7041401a80b9007600e423d82fd0e72002c2058313118626740ad8111000615fc37186ad061e3b1c4db4035820a02e401c847b01ca0bf439c800b08be016c0878313014605ac4828aad02b635dc01a8ad6821f00ec07289c0820b02e402b803908f60bf439c800b01d6026c08781051cea16e472688fd1ca20ad40ad410f80ae00ec4df410589820772075c05701ca2c4a02dc03b007211ec07282fd00b604fc4e180eb061e26c2075c13f02e203ac0cc81330b7239d44d240b980ae133c01d803901ca02e4738873907ba002c2088969021e258c22f88b510b204146d983fd0b7206d43718923000625c42ef8e7c821f039401c803b017225a439c800b082239c42678463026225f41898923025e21641fe894b021e14e4371897106a60454074413180ae258a08ac6390ddd02e602b803b007211ec17e8e710e720f740058115038602e430a831312c622d46d9815b0b7206d437186ad1246252c001830f0262257205cc1c3022a00e439c800b1ce20f7402b803b05fa259445c89271b6616e40da86e30d5a0c3c18980b912c233e44a7817305e209b44ac413182e6390208ac7390016015c01d81150626248c097896300b615b44a54115838600e46f784af0e72002c02b803b05fa2594493805b025e0c3c1898961129e045408784010512304202bc05702fa0604098861500721ce4005841101ca057c1798e711efe00ec23d82fd10c2225c44d884702d6385c1d5816d02121994371873110f606142e081918c6a0e74212413182fa04c20c0c17d1efe21620bec17d0302026c17981910986015c267803905fa071c0bf81dd1212076e18a8cf8838f026c01c8739001610441798e71098600ec17e89c711860e1470b8109061e26dc0b880ef0cca06120c0c0391ce20f74179817d0322130c02b803b01ca0bf44e08901165205ac70b810903b606020c8c17d0076039417e82f301e62cd20bec057099e25f430a81c3097e00e439c800b08220bcc738803b08f622d44918971070a02c40b6815b00060c3c56d895c82db385c15a809d8c12182c1bc844680af05f402b87390016118c04e8f7f007621840b6816b1d9e21ea0bec05702633dfc4544057813a00e439c800b021a0bcc02b84c1099e00ec23d82fd013605f433486e7013216e473a819103ba271c1c28130832300e423d809d0e72002c17e810d00ae026c0be86690dce02642dc8e75062608b20b6c03b1efe218404e803905fa047c137800a82630bf4208810d02fa199433480ef0dce26dc29c830d133903ce5a3817f13b902767bf8859007200ec02b82f31bde12bc4be8615061e248c4b880f312b9015e02b84df098a027205fc16b0865015e0e18f7f007600e40728057013a37e408f83dd1382225c5948aa902d6064433286fe81470d44554409d8016070c01d80e505fa09bc4e0405781ca2cd201dc039007602fc02b80a31235015e04e80bf007600e418d8739001639c41ee84d300ae05b4189891b00ee038c71f802f008e090c19283cd026217942f0821f164905b602b80391ce211ec0e94057817e00ec02b891a81df185c10a40578072028c71f80e30e7239c41fc8057039102fe01d831b0e72002c5b38313061e000c585865d158902760f4803b80720c6c39c800b00763dfc18980bf013a028c45a822f0005028e738807701de038a04ec0bf00760c4c18b826701463dfc18d87390016027400185df026605b407d8af90d4e2ac20b6caa30d4e2bc204ec0b9013a25944ac89730786251205fc3130076028c00680391efe0c6c39c800b08f639c407280bf041e1dd43cf88b0817f) (ReplayFast.packedGroup 6 0x136c1898005060613ac454407d8c3205c422e8411096e132c086807d025e034c33986751f16199c6f586f50cc60ce40218083029e009c1b1809f0ca637fc04c851f066d030e00d89dc81732c1c3238b0880370c7c00d408182123a44005401b8036098c26d81bd0102006c19381391bda057c18d83171c7e042418984b70006300c05c86c10e16199c165811e81732bc41728b22812f02e4092401b803605b203bcd2f02f6346201ec0c30ac5006e0af831b01020c5c09c8483016e04a401e80030036136c76284ee80370c9400d8c02807b020409c831b090604a405b80771c7e00bc0af80cd062e136426d83130226056c002832704fe13bc00181b91792346c01e8c35044a088c10b8d271a46323c68b8519012e026c177812c807b039401e80908187030c7d2836e82bf057c0b6c4db037904a626c804d02520e9a0afc08100ee0c6c09c84db090e045c03384ef035213ac6018fa70005056e20c85e1047e120c2e385e10c1905561038b06828f196456140b985fe02e2098c3050c8612dc26d81bd090e2c2c0b88275040e0b241f885e709de0984592412d8ad61c641064081863e0202092cf771581020618b80808243177c5c1408186362ffc040800318060aa408fcb0b0c862c2207dc31309b603ea08ac26b09d9020618f8080821f136c002864706062c1a07dc3030009020626d808081df130c07740f586261e4a03fc2e300fd03c618982b881d7178425840e986260afa072c31305750056160801480130a0400440dd86260c1a068c5e51d6d033e1ce84a280370a0400d40b996161914583408186260204547891916ce11a427588a90636000c07a886d144d028e2d48be716461c3c59a4081862600143218303062e2c2a020c3e10081017e23782eb00bd01ee3218b0a80b7124c1d9405781723b4a025c41109761bd2024c00f121d00ee067800a806b2d64007c0350092178c23d831f00760394269831300523c4c19287391bde39c429d860f0b3e057c005849307ba16e42a785eb0baa140c2d183fd07f20f2c70184590256003c02b815d00a6016c37289bf112a012c551405b93822cd45548b1308be0d4202bc137063a05641598200801f012423d84d3006a00ec1898def0926178c73880291e26183c2f587390a76167c2ea85030b460f2c22c812b07f2380c1e783fd0b72002c192831d0632039410e831f05fa015c00782010452075c02d889310ca222c43f80711091016e02d8860801f003c246835b16d5016e05188e302220d24087884480af015c051838a809300ec06e873900163dfc01a831f01ca0bf4189831d0092016c03d8acd005210444ed8ac10d3e2c840018b4509a2044422f81b5026a0d4c07486e30d221bba02dc2fd01ca00d401d80dd0626012418e873900163dfc18f8081159a034434f800313ba2c8c02d8b4681a303740408035159a0bf4072803b0626012418e873900163dfc18f800304ce0c3c08a85dd026a1afc07d8ab11f1a2be2040c2fd006a00ec189831d0e72174c005831f024a020407882e901a1020601d8739024a00d418e800b0b76077a024cb33063a1ce40058f7f063e02041348b9f0092283c5568ad705ce061a024c15f00922aa4001811105ba180206ec035063e00ec17e807b0e7211f4273831d06260374075830f023e218c456887d11223924444411f80160c7c08f89db158215cc583411f93c2076456340eb81ba1ce41898035063a00ec00580e502be0c7c18780eb023e21ec001888f1f1a218208fc87f11260aac44540eb861e118401a831f00760bf404d80eb0006041408ac99d055626da082c16b06a2060c79f8a9e81d703ac4d081e3137503ae0b5812d03062a8479f8a9a81bb03945998313006a00ec39c800b063e03942308aa913820d4459a407b8e7200d418f803b05fa002c18985d3024a0c7403d826f11c610f40ef891680f704942e9834b118601ec4f0899f1c7a26b205cce6302a1028e10488ea80af265c45e8057138501ee2f9810d00f6106c682408188c2028c04088df06a22412051c5f3132e01ec45e408582d635dc713818e810305ac5ec8e8d155901ee0a3841d0345012659685bb0091015e71e89a4807700ec39c8313006a00a4072805708f6178c7898e7107fa167c29d860f0baa17ac04240578e72002c7bf831d063e015c566896912c6248c001897b0d3e25c402dc5dd026a048202bc7390ba6002c18e8125129622d417480dd05b6255a01dc859006a00ec18c831300520c7418f80e500ae11ec2f18f130e7239c42cf853b0c1e002c74585d5187617ac1a385030b460bcc00189691296248c4ae8963128609b419a80af19b1015e4a68981124a257c724895680770c4c01a831f063a0c3c01d885b10a6213c4258f8d10a100ee01a831d063e0c3c00185dd00760b744ae8923076a3744057894480770c4c4a540398a5222d201ac0e505fa00e401d803500ae39c439c83dd0016057c02d831300f602040b580a301720ff45b38b49066a10441c2891b1b6616e40da86e30dd20eac36b828c8173015c072803b006a016c189807b0e72002c04080b908be07d205cc16b115e0f04564408185fa039401c803b006a015c02d831300f61ce4005841102be39c44f189a3022215fc37186ed0cde0c3c4de861702e20eac0c289cd01360ff4455407b8e72002c22f89c51676)))) (q (q (ReplayFast.packedGroup 6 0x9b409a8d33070e0b640848f1509dd022609e85b70b563b2404484ef187e069c068403f8c8e01f400d84db007e051c05c81bd13b6185c03fc31d079100fe321807d04ce014c013801b00ee00fc585407788ee01841a182670152132426b802904b212740bc8f130bd6195c07b8b9d16da032c076808d0e5500fe30b80270686190c08d8477082a006c26d8c03013e20e428e803f0006110c09e8ec90bce13bc61f807680fb009c02984db0bfa13ac11e405389b6014c03e84b700fe121c18e80c3112621242f7887e8187000c4478e4910f501fe03f8b0900fe029405fc31d175a12dc79986730cce2b0c74b8918814b12dc60185ef180101fe03f88f306d62a7a03fc0a50152099c03f40a58c8e136c0de8ac100660c740aa407f8606190c01383430856017c0018e49026a238c3ee8ac5070e034c2f180290c7e04242098e1d0b8a2a8c2cd83e51561017e18e816b096e300c48d8275021611a409783dd017e03e47b1405380fa009c26d80971612014c11e8e25090d014e04b802709b6099c0528bad015a000c78086750cc61aa45b189190a62054403f8053021206dc70e802d00be1a242fc40ad8002105423a83430b9a10a430480eb1d42150c0a480f4814b383404cc31d0379025e26d8313000a009c321830316163894087407d8036277403e83130107006c4db809f063a020a03ec01b09b6001418189b680ef069c22580a5052d004600885c280b70b2c17f8665020e03247808a4a804f025c005845d00b60444013807d02d63d7403b83190132300418a80a2813305ac22e84b7025e03ec3608de907d2053c59a8b2317fa2f04739409780fa01dc02d8281001602b404b85bf017206cc18e8098812f002c013805b00ee02b42dc845d012e120c7598e75014502b622e85ce812f01f403b800b00b6044404b831d175a11341c382ff11ed025e2268c0080fb030c03bc05b0016117400d85c106a2307404b89b680b701dc0ad805a80ef016c18c8077015a009c005845d00fa028e00d84db13ba06f403380af000614f432f867701920f741f883e90d321c245918bfd01460d542c8825302de13ba03ec31500b501de02d8319015a0c4c02d80270016136c09680050c8606f43168483062a000c54884db037a1174057853d0cbe1984339867707e20fa459b8deb0d322c945fe870f0caa16441998253184a1574277405b80b62b0c02d80ad004e002c22e801b096e136c6018147133a2a7c014848304b2110424e85e3063a129c0b583030bd6307c0018005020a102409a83251f5201da02dc0d7161205f402d817b015a035c01380cd0016117400d84b7151e02bc34e81d5076219cc33b80c9142a37ac34c870900fa26241ee800308462c8c59a8b470146172c6ef859104a617e40d6826300e628aa0bec01b0646016e18e84db037a02b427f85c70b723b242f3867f090604f40bd80d7004e002c26d806700020c24584845d0d3a07541d88673019228546f5870917fa19544c4833307ba2c8c59a8edb0aaa0e2411b805a82f7030c06bc4db0626001400d8643060626dc06b817b0172009c005845d1002200c001865f142a0fc457c85cb15e105ee32184db062600141818b0a81af0c7458540ad815a035c0b580270016117409f812f01f637a4765814f821a19cc33a86670cc60ca209fc31917fd035e05680270016117425b814f02f6393407d8de901ae18b456140d7821a04fc06b80be82f7238c0a7c313015a009c005845d064e004c0a7810d025e3df402c8f4a829f002c01384db0626001448c83030c5a393447940fb8e1a198c38586670e1203240b5810d025e39cc70a8338815b02b400d899d0177006c4db80fb13b9009e013831902f602ec00d809f02fa002c088845d000604d41398387051e0a6c152814e82fb0c54013417b8176009c0adc3191805053e6998d0f179e33b2018c1190062057208fc31902d900c6018802f01d102ee013831909b613ac24340ad8036025e18c809e810b190c4ef407d8342066c06e4043986a073c0ae4027804e02e4013807d00860c74005845d010a2a7c001844d026a23cc13985b904b10216013801b136d009e03e8043063a002c00d8003004e02644ce82ab13b5009e03e804300520c7400180270016117412c8441093a16e42f580971e023074339887b1bd6195c0424097804e01f412c85b900860c74005845d003612dc4ce8e13012e04442228cf68133051c001811105fe340204bc02700fa096402180291e2612742208483012d009e03e8043063a002c013834d0006026478081350cea0e1c33182ff158205444714027808601f418e8637001617cc01340998036267415488c2804f000c1a6817108ba020c78081350cbe0e1c18180268107006c4ce82071185010e04184eb111d009e33a86630ce637ac333845d1232192408683390132010c0a787431f16009c28f83630b39025e03e80290bd6006c26d85d50a16140c28485a310ca268432b82ff00c200140b28325026e02845b640859736057203ec11f001605c4041807d158a082c5b3407d825a05c420884b709961864322807d1582025c08882cb010a0e1c3328667015a10fc39b86f70e1618ec1c189890b220efc1ee83d7168901f622e807d180630741a780ba80fb04b432184b700fa17bc48c407d80fa238a096c01b013f277c32189dc8107) (q (ReplayFast.packedGroup 6 0x2c618a80f5061e03cc0588319064e09540de84ad114e31ac1ee80f982d62ccc0a28a8c816303cc058830f064e004c18c81bd09a611f42568f831cfe124c1d380f903c2190404d8a8f0282323a07cc16b00061bac0808a90816302c407ac317063205d2058c0f31892088c0098255012a0c5c06281bf063206f4058897b02d631ac1ee88a701222ddc2b182f3066102c66248013044603140df8319037a095404a80f502d63e0c63583dd01222ddc2b180b105e6067207ac319095903ce56c802a81cb08cc07240ef825e156c6eb818c81db17b4057836680f701ec57f40eb826622942918b0281bf23c448988c111d23e34488407195c201c44eb40db80e2276206bc6511571034e0858aff00ae2d62042c88d15963b1452a408388c6043404184730109032647a85ed11b1030e42f88450d46220205fc85312723b144a840bb8372250a05cc30315fd02b67cc8aba8153312c48a40a796062d845718abd0d4e244a052c8e11c92230204fcb05160102664bc895b0602252204bc005011b022458182ff157902261828303153901f603e8a84810b21944d7899300b204cc36786a502a5020e576808f13c501fe2618305059101d612b80af18c201d465c404f838206fc0e2854b1f66013c6f8407d84ae228203ac07510dd017e1828ab880a70014029805e80ef037c49a406f88d214f46eb83c680a71904029405f96c20c1455f4053860a2aea00cc0190779010601f8124805b136c00d830f005a00fe1828004805b00b40ad801a805b00b4019c319003500b6013802d05a605b2016c01b027e00b4019811f003500ce18980270b9a37cc193800305be004a016c3150037014c00d89dd00de0104029803f00be00cc01681471e9e000a016c04102e2014c01f802d16722bac5638f01026a0bfc0b48673164e199c2b881bb115900ce0198b6280bf01bc01f802d09b6017c23384eb047a000c09a848907de0dfa019c4db00663a640a3406f807e136c04c405f80a600fc5b140538c8e014c01f801b13b5016e189800480a700fc04b807f008302e401fc01b00a627740b58053007e009c71280291e26178c016805b088203ac59a8835106e2a3c2cd8041168d016e02d8053004e00fc71280be80b72c24029c027007e3894014831d1e2611d401680531d6603ac2e4805b0c2e05c42c8801b096e132c70989c10f221e3c67b859b0d661adc4e386df070a3c0c21c848e80b700fc0138e25005211d4029802d1d661724075831d1e2616440018e491e021f7451c8aa90fbe19dc2cd86df176a2ac2029c03f005a006c4db816b004e38940148f130b220c74579880300062a7c52b8dcd06d619dc47986df08822ed403e403f807e2c2403d803f804e00b401f8053025a016c16984a702e2300c00182ff1e02147404686730c3222bc33385711675016e0968053007e016c601800300e2300202dc12d00a600fc01385cd1c4603ac2ec80f5035a2eb426d8003180213bc78082df0cea394c3548109022a0b32029c02d007e04b4029813d004e38342f3817108ea105400d84b709b6300c59a82ff00b6121c2b880f30cce3b6c38586c11645016e09e8e0d08ea105402d4053804e3834052403f89b60c0c0028313025a00fc2b98c02807f04b40138475005a179c73a83df0c1e153c01f805f027a16e426d8303000a0c4c3218b3700a605fc5928c2317f9017e01f80cd09b60c0c00283130c8601ba01fc027025a136c18180050626190c016803f027a11d420a88ab00b7099c6388088807f0c0c321803e80a7185c18184b7099611941f584dd0e121c2c38686670e661b347b38635073a0e541b2843901dd00fe2f384db000a0c4c0138c0311562cdc41c883b1236099c13a805f07d60f840538b2501b62ff2016c02d00b602e2016c01b004e00b402d8077007e014c0148f130b22048c26484d702f20d0c03ec0291e26200457c80eb0b3501de02d8b0900f6016e02d807700a600b401f8027096e01f40a3831d05fe000c7a78f01026a03241c3870902120a7202dc027068611d403b8053005a00fc06684c9003612dc04f811b01d601f426b8029063a12747898179094e1644091808300b6042470e82450f1a05740fe8d0d050e343a03ec02d18060bfc0138053007e12dc26d808500ee014c01f84db00fa2c8a04fc02d00ee014c01f8027096e029418e8bad1e66032438486c115860bfc02d8c29021223fa041c7e1156501de029802d00ee01fe30b84db037a01fc32c4077807e00b402980270686185c264801b01d6020c26b8029063a3c4c0bc80030b2201da041c03f00a6009c3218303096e136c04180859c3a042408380668107014c01f84db164a01f60ea806680ef14740918ab10fba166a037cac50262246a029c01b13ba00b401f801b00a6191c4ed802700360d0c07580cd0f1e1e440428029063a3c4c2538e13131e166c063825f138d014e041802d807e009c26d809701762c24029806f023a387424081d5005901be26d81bd06260c740018f010cea198c35483270026120421885ed123900b626d802c80a73834056403f807e01f426d8487063a22a400d800310f62184724888e807f136c03e801b007e014c0a380b9037a277418e80031e9e2d8a029c05300fa136c133803f004e046c23b8415003601dc1938c0305fa02240378b09011b006c04f84db0006) (ReplayFast.packedGroup 6 0x6e420b8ccf199a321c2ca80ce80130c5c04a8def0926134c0078483074e126424b8e711df200744c783271c2e011408483170032120c439809100120de40b2808502560d24518401d801e0c9c6f78499092e39c470b801105620bec10d82f3062e006400b849309a6120c1d3801f017d0046241809c800f003c269848303a600440034017801e1a4c00b80f501090046007819f090600c415882fb0422004422a845702960f6c701860e8023134c241816501a200bc0088e5d003900c6305860908a617942b080c107b5001e241868102ba395c75c8299000e052c63d401f801e0c9c18b80191bde126424b819f0926134c24183a7092a39c477c806505e6385c063804501321c94113821b01260bec08182b104f600c400f4099862e031c04c80af197a18bc65f4045842e01140214099862e0c9c0638e170032067c24180ab06f2056430480d105620bec1088e5d013102ae1938317018e0064241844702ca021475c81371f7a026605580b5013102ae43b828b110502566f7849309a6003c1938483074e095473883dd092e3be42cf831f1d66178c24e8f13043a17ac2b085911d160bcc70b837906da30840848c35025608e404a80ab01ba264c43a834914dd03764ee800308da06e46648cc503ca3172055c0ab131e21cc1a4858514d502ae05580bf90c2271c0598098815705ac07f8087013312e40284087816a226a025c03d004237bc24984d309060e9c7388e4b0096021c191844f0046038c017847105e60de40e48609056e0242043c04b007a00846f7849309a6003c24183a71c96002c2088e71095e125c77c859f063e1274789821d0bd6158474582f312fa248c268845b00a212e449b8939127a1e1449f4051999e18bc665404b8042003c01e83271ce237bc77c8317063225f4491849309a6120c1d388590032126424b800f00960214003815901a2250c08c80f5001e067c05780030372332c317862d199e334c028821b05621882003c11309061a0470b823f000e02ac14c80f10362188c27d8238810b044c0cf848302ba111c0b281191d7204ec00f82b10681012e00b894b0006250c16c81b9015e332200bc0170d2603d400e815c804300f4241804b027a394477285e7010a0c3c73a80210fe10216043803d00960c5400d809700fa0212043c04b063a0352042c00103fe2f447288ee5005e179c09e848305da0b5c11f836f055a072a025c03d0132012c042830f00362c0c0b88ae306262af458182fd09062a240dc82c50c322d842538512810b012c04c803d16b2006c013831905a60024601405d80062ae424289d48097000c01e804b01320174241830f00360c4c03e806703720c947ba835905b22ae202ec09900960c3c00d8313007a120c759831f00aa30ec192808500ba04144d4405d800601747248ec5146d017643885d110f1012e01e8099098602fc0028327060618a43178a8500be0b4c00580dd090e000c02589d5062e01ea025c1b900fa13440b58b5b015e374c0cb86730cee16442ca85990096196c34c8b4107060944043820d0d2a0cac04d805d16ee2c741ee8f2281bb044c24183191d660c7c02a8acb0ffa22343ff85c7136a06e413f816b026a02bc0c58cb71a4619cc06382251bd6172c1cf80dc80bf017c00240bf807a026400d802705a60014182815a813302644be40438906010c304860b06b6111a04cc0b1007a0384241805501320c4c19284a7017e250c00185d11295026601e848300aa0c7c759832708f200144a189230c6218bc07080f912a6215c4ad8099026a06e4057817302260b4c2e3818b001609fc33986750cee37ac354869904a20bbc1688d8d086a089406e40f98c6218bc4ae800310b20c040dc853d1296348c339811305a6171c1128deb001609fc22e80dc81c30c64058c97f0c8625da01ec03d0162038429b810902020c6c18e80f9001612b458384bd16c605d418188a7020e2a32080c03d01c214dc058831b063a03e40058101022a046c5b389dd02e2003c7c18ad918d60c9c54781e107ba09540a2411b82e211840848303174d045618e8b090c822c2a080c31d095903e639c80e1837a0c7401ec0e1001e03cc00180b101f20384080811513b604e423e831f09a604a405b844f001e06e4583803d06062d8a01ecbf51b1e00f46cc81ed03ce360c6af8c35044a367c6fa8d9a822b038423e8115027202dc094811b000504765e5800a82370b846db4115800602c407c80e1020226dc23e800f09a639fc24983a713ba0b8418183e68203040418f84ac820303e449140e181f202c408080e1063e0692080c0b101b2006c56f80b101b2006c07c8101022a275a080c0b101b203e400d8101020a045618f81bc820b05c44ec898d0606185c00282c50626266a080cb05063e26d207cc0b1031203e4009810f0a2903e6080800f020a04541938ad918d609541ee80f9114d04564bd8105820211f426980b1020a39fc24983a70006003c1708115023603b469e8303151d046e00788a905c20c0c1508872822b0b842ee816b1772295a082c0b10209043e0078326820b257442c894301da000a080c0b10202036400d8b0115c2228c5438b5d0372130c1818e49020e2aec084831302ba06a468f41018202036207dc0fb12a104060b584810006177408040fb8d3a24da07ac0c707f211c2079c013064d))) (q (ReplayFast.packedGroup 6 0x161d68001800e098c045800500022d640098001003625f2009c3150002001c13180190026312400e80a712f1004e00c8001000e0c6400985e3063e0984010801b157a2b8c58180db1225008642d895912f2253c4b088b9128a249c4b2846905b602bc19d401386320064000801312fa00cc5718b5d01a6244a00cc019000200845ac8023000e0004013802b090e028c2328b22805715746b380731b9e182422b842702c5008e000897c804306f400cc001063225f400d8b58802700044a780331579002613c8c3b0e4100060008005801e21b4003400180020c6c00280130012001c131808b0036130c0448ab9121e30a44ea40058012001400080070906179c27f8ec9027a3c9471781f90fe1002618a8001800e002401080190026000400d831f121e000c1e8807a8043006400980010036001471f831f0212000c03d82e51571007e4d4836b11d10066009800100360172000c00700020026131808a80030004009830f00bd000618780050026001c1318027082a002400081ad05a6173411d80e905ea0bdc17c80e504620ea406284fb040a080c2ae872280130c641878013007e300a002c0130056006c004831301720012004c1bd063a004c0038009003e006c04f861715be02b426181670d621ad435786a10dce19b439d8019016e008474b80a88043185c09c8ded004220ac4168b5f163e04845a180bd0046002c23b8f0b02c2018c0348e928047130c08885c10ac900862de82dd0556020472240198036022472480170031007e0048013061e014c18780090082004a00cc4c301be30a4038810b00ae26a200bc08913ae26d44cd89a90b7a0b742ee82ab02e2185c0b3826d1d0a002c358812b08ee1a840a68160802b000c00b8aff157201c400f40098632004c019831f0011004e06a831d01aa0c7c06a892301b2001c2f18261063221644bb84b500263d044b1401381f614f4780893880233884005400981ae2bfa003c007001200440098315064e022c18d831d001e09f40f78195003628841b58982802300240038011062a00b400a831b001e019c00d890f090e0164189801913b20c9403a4019957201fc1b58176802b00b400483150022001c18d80190e72002c25e8037021a008c02c801505d600e40ba802f00422a4a01cc4d30bce39c46f7847b1eaa124c30785b9182204ac068836d053100be0ba802f160d008e08684630046218477c8f551efa225c2dc83770ce500de0c988471df2230c479891911b626ac48040198636006c0028097150a06f42438e0d0016243c02c80371606276434e812f003219d201bc00b0c5a39344ea402d80220024003802d0063003c06a402d862a0c9c18d825512fa22d425680b11ce221644a1892300720f7402c80af17550086097805904ae02bc73986750cee198c32d8143023a039a00cc6630285004618e80098012003c079801100050056631802d19d9004600a80210032002416f832d037200c400880228063134c6f7847b0a423472011cf83114d00560018021002a0064004800f09a6001c0c98847064e3be46f7847b065a124c1d381b91a3a23cc48c89010606026c64e8223018a3b742a940218006001c0048019002a008400782df02661ce400583170106378c75f4021801e064c1938ef91ce20c5c12a83dd108e230c46d832f120100560018007116a216405d801480330024003831f06321ce400c80210046000a017c30304dd00b67d981568047002c086800f05be04cc04780231d7e005469e81b90c5a01aa011c00f018621940e883030372363c0278d028043000c0078319063e00842f18ef91bde39c423d860f043a125c02a85eb1e260a6474582f30046236c0dc88bb196d0086423802111ee247446e80ed1189008646188db026a3ccc05786730cea1abc35485ed0192008415e804d1979008e41f88411092021c0dc8050804323d4181891c8033000c18c88b50e72002c18f82df003206e400a8858803321344908295127100260038009003200844688a01144224bc5118023140a0c0c353805b04f9008e0098c488043002400980211892006a010c019001201da00cc009002631240e640098012000a008c019065900260048011000e243c54281b9002a121a00ec01b01a900260088009000e0354013841508ea007416f8bd5074e34740dc8066803b00b460040118006001c004801100fa0c7c00e8319003e0b7c0998d2f064a2a1400281b9011a005471288a50076223200fc91311e20294181805a803b22cc42b8941003306e400a4011800e0c7c18c801b116a250c491806f10b100260de831f000e00ac06c801b0012004405c80050626005c58089d71c922aea00bc0370c6500464ec891301d62d72004c01b135223a44428ae102d603ba003c0070026043c004831d09dd0026003803d00120c4c18785151c7e0c7c0848011003628045028a21144627d426187f48023145418f8194801303cc003c03d0042076c010803d1ce237bc24984d309060e9c0258095000e0c8c227802301c600bc023807900220de41514007807a0084725804b012a37bc24984d3001e0c9c24183a70932125c24a8e711df20c5c00c8017000e0d841798e170212004430882b105f6086410d8009003a292c4c98875067e29ba00ec01d138626bc4e58865013606e40598c86803b16940018b6708da) (q (ReplayFast.packedGroup 4 0x14187800a801b0c6c001400b9ca2045c2f3813d08921fc427f4003800a003c0068b59001a00040058007000a0c3c189800f05fa004c0de8ab9000601ec05b826d02e2185c67b82c50d6213bc35086a916f2243c16d810b162239142ec80108027001c0188004801b002c0038005001e0004066815f01a9002e002830f000e0c8a004c007000a0c3c007801c800f0c7418f8007001200d40024009800e00141878313001e006c06c895d124e25644a78173001a22e410982db00120da423a800a801b00140038313001e03644a280291e26253c4ac830f12ba00342538515004a1742006c5e304c20c4c0148f130002099c78a806d04b212740f58012800f0c74003800506260c3c007800d0bc60c7c00a89771572003c008801f05fa003c18784c3002e185c0b386b10d42012408585fa802316e42e08010802f23c461489b4802b006c4ae89230ae6252a006c007063e00141878313001e036400d8014800f00141898029061e000413380071e26120c2208259093a0c7c030849f0cae05740b28455026e22fc0098e0300862e74259837d043a0fec11a800d0b46141c05040138906059409b815d00c20c4c007855d04ca08ac11481af16da03f407b8127080e10bc0654007800a0c3c189800f01b20c7400d831f00062bfc55c8e49002d) (ReplayFast.packedGroup 1 0x2800f00122d6400480050626003c55c8009001a001c002830f001e000400984c300f6243c2f789d48003001c002800f037a000c00085ab027a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22582 : (runProg 6 (evenMask 217) (s22582,get4 s22582 0) p22582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [15, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h80 h86 h87 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u31 := (R u95 Z1572 95)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22582 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4538 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1036 u92 92),Z5358,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2088,Z6392,Z2088,Z2088⟩,Z3076⟩,⟨⟨(R u1 Z200 1),Z4838,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1307,(R (R Z5575 u87 87) u126 126),Z1307,Z1307⟩,⟨(R u107 Z2277 107),Z6852,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3491⟩,⟨⟨(R u65 Z437 65),(R (R Z5032 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1526,Z5744,Z1526,Z1526⟩,⟨(R u113 Z2514 113),Z7246,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3738⟩,⟨⟨(R Z694 u16 16),(R (R Z5190 u78 78) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1888,Z6008,Z1888,Z1888⟩,⟨Z2734,(R Z7502 u92 92),Z2734,Z2734⟩,(R (R Z4184 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4680 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1131 86),(R Z5410 u126 126),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2177,Z6468,Z2177,Z2177⟩,(R u109 Z3150 109)⟩,⟨⟨(R u86 Z276 86),(R (R Z4894 u56 56) u120 120),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1323,(R Z5606 u126 126),Z1323,Z1323⟩,⟨(R u109 Z2322 109),Z6973,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3566⟩,⟨⟨(R Z506 u78 78),(R (R Z5059 u78 78) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u95 Z1611 95),(R (R Z5811 u56 56) u120 120),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u49 Z2531 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5245 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1965,Z6088,Z1965,Z1965⟩,⟨(R (R Z2835 u87 87) u120 120),Z7552,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4737 u87 87),Z88,Z88⟩,⟨Z1152,(R Z5523 u87 87),Z1152,Z1152⟩,⟨(R u43 Z2225 43),Z6586,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z347 u87 87),Z4932,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1360,(R (R Z5647 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2338 45),(R (R Z7065 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3620⟩,⟨⟨(R u107 Z557 107),(R (R Z5110 u78 78) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1772,(R (R Z5843 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2603 113),(R (R (R Z7357 u16 16) u80 80) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3885⟩,⟨⟨(R Z984 u87 87),(R (R Z5288 u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2012,Z6188,Z2012,Z2012⟩,⟨Z2965,(R Z7754 u92 92),Z2965,Z2965⟩,(R Z4398 u87 87)⟩⟩,⟨⟨⟨Z172,(R (R Z4780 u56 56) u120 120),Z172,Z172⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(R Z5554 u87 87),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨(R u43 Z2245 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3433⟩,⟨⟨(R Z375 u16 16),Z4986,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1422,Z5699,Z1422,Z1422⟩,⟨(R Z2483 u80 80),(R Z7134 u92 92),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3688⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5146 u78 78) u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1837,(R Z5868 u126 126),Z1837,Z1837⟩,⟨(R Z2677 u120 120),Z7405,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z4092⟩,⟨⟨Z1001,(R Z5310 u126 126),Z1001,Z1001⟩,⟨Z2051,Z6296,Z2051,Z2051⟩,(R u107 Z3028 107),(R Z4462 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4600,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1063 u22 22),(R (R Z5386 u56 56) u120 120),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z2098 u120 120),Z6416,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u65 Z221 65),Z4846,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1311,(R (R Z5579 u87 87) u126 126),Z1311,Z1311⟩,⟨(R u45 Z2301 45),Z6892,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3500⟩,⟨⟨Z459,(R (R Z5038 u56 56) u120 120),Z459,Z459⟩,⟨(R (R Z1541 u22 22) u32 32),(R (R (R Z5748 u56 56) u120 120) u126 126),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u113 Z2518 113),Z7276,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨Z724,Z5207,Z724,Z724⟩,⟨(R u109 Z1918 109),Z6032,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2759 u22 22),(R Z7512 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4696 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1138 86),(R (R Z5414 u56 56) u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2202,Z6488,Z2202,Z2202⟩,(R u64 Z3162 64)⟩,⟨⟨(R u86 Z289 86),(R (R (R Z4899 u56 56) u120 120) u126 126),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1327,(R (R Z5628 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2326 109),(R Z6995 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3575⟩,⟨⟨(R Z511 u78 78),(R (R Z5074 u78 78) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5819 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3859⟩,⟨⟨(R Z906 u22 22),Z5253,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1979,Z6112,Z1979,Z1979⟩,⟨(R Z2839 u87 87),(R Z7633 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z4310⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4749 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,(R Z5529 u87 87),Z1160,Z1160⟩,⟨(R u107 Z2230 107),Z6640,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨(R Z351 u87 87),Z4940,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1381 u31 31),(R Z5652 u126 126),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2360 109),(R Z7085 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3652⟩,⟨⟨Z573,(R Z5122 u78 78),Z573,Z573⟩,⟨Z1779,(R (R Z5849 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2614 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4004⟩,⟨⟨Z989,Z5295,Z989,Z989⟩,⟨Z2021,(R (R Z6238 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2986,Z7787,Z2986,Z2986⟩,(R (R (R Z4406 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨Z181,(R (R Z4795 u56 56) u120 120),Z181,Z181⟩,⟨(R u96 Z1244 96),(R Z5558 u87 87),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u43 Z2249 43),Z6779,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3454⟩,⟨⟨(R Z379 u16 16),Z4997,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1429,(R (R Z5704 u56 56) u120 120),Z1429,Z1429⟩,⟨(R u49 Z2490 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3712⟩,⟨⟨Z618,(R (R (R Z5168 u56 56) u78 78) u120 120),Z618,Z618⟩,⟨Z1862,(R Z5872 u126 126),Z1862,Z1862⟩,⟨(R u49 Z2682 49),Z7425,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4116 u126 126)⟩,⟨⟨Z1005,(R Z5329 u87 87),Z1005,Z1005⟩,⟨Z2058,Z6332,Z2058,Z2058⟩,(R u107 Z3041 107),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4626,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1077 86),Z5398,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6436,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u65 Z239 65),Z4856,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1315,Z1315⟩,⟨(R u109 Z2313 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3521⟩,⟨⟨Z478,Z5048,Z478,Z478⟩,⟨(R u86 Z1550 86),(R Z5752 u126 126),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u49 Z2523 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z5232 u87 87),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1943,Z6048,Z1943,Z1943⟩,⟨Z2787,(R Z7525 u92 92),Z2787,Z2787⟩,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4704 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1142 86),(R Z5513 u87 87),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2206,(R Z6536 u92 92),Z2206,Z2206⟩,(R u64 Z3174 64)⟩,⟨⟨Z309,(R Z4913 u78 78),Z309,Z309⟩,⟨Z1343,(R (R Z5634 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u45 Z2330 45),Z7005,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3593⟩,⟨⟨(R u43 Z521 43),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5828 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3873⟩,⟨⟨(R u86 Z926 86),Z5260,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1989,(R Z6132 u92 92),Z1989,Z1989⟩,⟨(R u113 Z2928 113),Z7657,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4378 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4756 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u31 31),(R Z5535 u87 87),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u107 Z2237 107),Z6680,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3328⟩,⟨⟨Z356,Z4947,Z356,Z356⟩,⟨(R Z1386 u31 31),(R (R Z5676 u56 56) u120 120),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7092,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3668⟩,⟨⟨(R Z588 u16 16),(R Z5127 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1784,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1784,Z1784⟩,⟨Z2648,(R (R Z7368 u16 16) u80 80),Z2648,Z2648⟩,(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z993,Z5300,Z993,Z993⟩,⟨Z2038,(R (R Z6246 u16 16) u80 80),Z2038,Z2038⟩,(R Z2994 u126 126),(R (R Z4416 u87 87) u126 126)⟩⟩,⟨⟨⟨Z186,(R Z4821 u87 87),Z186,Z186⟩,⟨Z1283,(R Z5566 u87 87),Z1283,Z1283⟩,⟨(R u107 Z2269 107),Z6794,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3460⟩,⟨⟨Z391,Z5007,Z391,Z391⟩,⟨(R Z1489 u31 31),(R (R Z5721 u56 56) u120 120),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u113 Z2506 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3718⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1875,Z5972,Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z7442,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R (R Z4136 u78 78) u87 87)⟩,⟨⟨Z1009,(R (R (R Z5336 u56 56) u87 87) u120 120),Z1009,Z1009⟩,⟨Z2067,Z6356,Z2067,Z2067⟩,Z3047,(R (R Z4498 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4644 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1124 86),Z5403,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6454 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z258,Z4882,Z258,Z258⟩,⟨Z1319,(R (R Z5594 u56 56) u120 120),Z1319,Z1319⟩,⟨(R u109 Z2317 109),(R (R Z6928 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540⟩,⟨⟨Z499,(R (R (R Z5052 u56 56) u120 120) u126 126),Z499,Z499⟩,⟨(R u96 (R u95 Z1602 95) 96),(R (R Z5803 u56 56) u120 120),(R u96 (R u95 Z1602 95) 96),(R u96 (R u95 Z1602 95) 96)⟩,⟨(R u49 Z2527 49),(R (R Z7308 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5241,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1956,Z6066,Z1956,Z1956⟩,⟨Z2807,Z7534,Z2807,Z2807⟩,(R Z4258 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4718 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1146 86),(R (R (R Z5517 u56 56) u87 87) u120 120),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u43 Z2216 43),(R Z6560 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 Z3216 64)⟩,⟨⟨Z330,(R (R Z4919 u78 78) u126 126),Z330,Z330⟩,⟨(R Z1354 u92 92),(R (R Z5643 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2334 45),(R (R Z7056 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3598⟩,⟨⟨(R u107 Z545 107),(R (R Z5104 u78 78) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1755,(R Z5835 u126 126),Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R (R Z7350 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3881⟩,⟨⟨Z941,Z5265,Z941,Z941⟩,⟨Z1993,Z6152,Z1993,Z1993⟩,⟨Z2946,Z7712,Z2946,Z2946⟩,(R Z4390 u87 87)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4764 u56 56) u78 78) u120 120),Z158,Z158⟩,⟨(R (R Z1222 u22 22) u32 32),(R Z5539 u87 87),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨(R u107 Z2241 107),Z6722,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3393⟩,⟨⟨Z365,(R Z4968 u87 87),Z365,Z365⟩,⟨Z1415,(R (R Z5689 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7121,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3680⟩,⟨⟨Z593,(R (R Z5136 u78 78) u126 126),Z593,Z593⟩,⟨(R u107 Z1819 107),(R (R (R Z5864 u56 56) u120 120) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2668,(R (R Z7395 u16 16) u80 80),Z2668,Z2668⟩,Z4074⟩,⟨⟨Z997,(R Z5305 u126 126),Z997,Z997⟩,⟨Z2047,(R (R Z6276 u16 16) u80 80),Z2047,Z2047⟩,Z2999,Z4440⟩⟩,⟨⟨⟨Z190,Z4833,Z190,Z190⟩,⟨Z1302,(R Z5571 u87 87),Z1302,Z1302⟩,⟨(R u107 Z2273 107),Z6820,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3465⟩,⟨⟨Z402,Z5011,Z402,Z402⟩,⟨(R u95 Z1505 95),(R (R Z5734 u56 56) u120 120),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u113 Z2510 113),Z7200,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3724⟩,⟨⟨(R Z665 u78 78),(R (R Z5185 u78 78) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1882,Z5988,Z1882,Z1882⟩,⟨(R u113 Z2720 113),(R Z7451 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4166 u78 78)⟩,⟨⟨Z1025,(R Z5350 u126 126),Z1025,Z1025⟩,⟨Z2080,Z6380,Z2080,Z2080⟩,(R u64 Z3063 64),Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4540 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1037 u92 92),(R (R Z5359 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2090,Z6396,Z2090,Z2090⟩,Z3080⟩,⟨⟨(R u1 Z201 1),Z4842,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1308,(R Z5576 u87 87),Z1308,Z1308⟩,⟨(R u107 Z2278 107),Z6853,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3493⟩,⟨⟨(R u65 Z440 65),Z5033,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1529,(R Z5745 u126 126),Z1529,Z1529⟩,⟨(R u113 Z2515 113),(R Z7248 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3739⟩,⟨⟨(R Z695 u16 16),Z5203,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1890,Z6012,Z1890,Z1890⟩,⟨Z2751,Z7503,Z2751,Z2751⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4688 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1133 86),Z5411,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2178,Z6476,Z2178,Z2178⟩,(R u109 Z3151 109)⟩,⟨⟨Z277,Z4895,Z277,Z277⟩,⟨Z1324,(R (R Z5621 u56 56) u120 120),Z1324,Z1324⟩,⟨(R u109 Z2323 109),Z6985,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3569⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u95 (R Z1624 u87 87) 95),(R (R (R Z5812 u56 56) u120 120) u126 126),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R u49 Z2532 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3830⟩,⟨⟨Z883,Z5246,Z883,Z883⟩,⟨Z1966,Z6092,Z1966,Z1966⟩,⟨(R (R Z2836 u87 87) u120 120),Z7569,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,(R Z5525 u87 87),Z1154,Z1154⟩,⟨(R u107 Z2227 107),Z6588,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 Z3267 64)⟩,⟨⟨Z348,(R (R Z4933 u56 56) u120 120),Z348,Z348⟩,⟨Z1362,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1362,Z1362⟩,⟨(R u45 Z2339 45),(R (R Z7066 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3632⟩,⟨⟨(R u107 Z558 107),(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1774,Z5844,Z1774,Z1774⟩,⟨(R u113 Z2604 113),(R (R (R Z7359 u16 16) u80 80) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3889⟩,⟨⟨(R Z985 u87 87),(R Z5290 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2017,(R Z6196 u92 92),Z2017,Z2017⟩,⟨Z2968,Z7776,Z2968,Z2968⟩,(R Z4400 u87 87)⟩⟩,⟨⟨⟨Z175,Z4781,Z175,Z175⟩,⟨(R u96 (R u86 Z1238 86) 96),(R (R (R Z5555 u56 56) u87 87) u120 120),(R u96 (R u86 Z1238 86) 96),(R u96 (R u86 Z1238 86) 96)⟩,⟨(R u43 Z2246 43),(R (R (R Z6769 u16 16) u80 80) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3434⟩,⟨⟨Z376,(R (R Z4987 u56 56) u120 120),Z376,Z376⟩,⟨Z1423,(R Z5700 u126 126),Z1423,Z1423⟩,⟨(R (R Z2484 u80 80) u128 128),Z7139,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3707⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5161 u56 56) u78 78) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1850,(R (R (R Z5869 u56 56) u120 120) u126 126),Z1850,Z1850⟩,⟨(R Z2679 u120 120),Z7406,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z4100⟩,⟨⟨Z1002,(R Z5312 u126 126),Z1002,Z1002⟩,⟨Z2053,Z6304,Z2053,Z2053⟩,(R u107 Z3031 107),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4608 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1065 u22 22),(R Z5388 u126 126),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z2099 u120 120),Z6424,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u65 Z226 65),(R Z4847 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1312,(R Z5580 u87 87),Z1312,Z1312⟩,⟨(R u45 Z2306 45),(R (R Z6901 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3501⟩,⟨⟨Z471,(R (R Z5043 u56 56) u120 120),Z471,Z471⟩,⟨(R (R Z1545 u22 22) u32 32),(R (R Z5749 u56 56) u120 120),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u113 Z2519 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩,⟨⟨(R Z746 u16 16),(R Z5224 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u109 Z1925 109),Z6036,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u86 Z2770 86),Z7516,(R u86 Z2770 86),(R u86 Z2770 86)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4698,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1139 86),(R Z5417 u126 126),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2203,(R Z6496 u92 92),Z2203,Z2203⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z295 u78 78),(R (R Z4900 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1330,Z5629,Z1330,Z1330⟩,⟨(R u109 Z2327 109),Z7002,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3578⟩,⟨⟨Z512,(R Z5076 u78 78),Z512,Z512⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5822,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3861⟩,⟨⟨(R Z908 u22 22),(R (R Z5254 u56 56) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1982,Z6116,Z1982,Z1982⟩,⟨(R u49 Z2902 49),(R Z7646 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4751 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,(R (R Z5530 u87 87) u126 126),Z1161,Z1161⟩,⟨(R u107 Z2233 107),Z6656,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3317⟩,⟨⟨(R Z352 u87 87),Z4941,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1382 u31 31),Z5658,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7086,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3653⟩,⟨⟨Z579,(R (R (R Z5123 u56 56) u78 78) u120 120),Z579,Z579⟩,⟨Z1780,(R Z5850 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2616 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4008⟩,⟨⟨Z990,(R Z5296 u126 126),Z990,Z990⟩,⟨Z2028,(R (R Z6240 u16 16) u80 80),Z2028,Z2028⟩,Z2987,(R (R (R Z4408 u56 56) u87 87) u120 120)⟩⟩,⟨⟨⟨Z182,(R Z4797 u126 126),Z182,Z182⟩,⟨Z1254,(R Z5559 u87 87),Z1254,Z1254⟩,⟨(R u43 Z2250 43),Z6781,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3455⟩,⟨⟨Z380,(R (R Z4998 u56 56) u120 120),Z380,Z380⟩,⟨Z1433,(R Z5705 u126 126),Z1433,Z1433⟩,⟨(R u49 Z2491 49),(R (R Z7177 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3713⟩,⟨⟨(R u45 Z622 45),(R Z5169 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1863,Z5956,Z1863,Z1863⟩,⟨(R u49 Z2688 49),Z7428,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4124 u78 78)⟩,⟨⟨Z1006,(R Z5331 u87 87),Z1006,Z1006⟩,⟨Z2060,Z6336,Z2060,Z2060⟩,(R u107 Z3042 107),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4628,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1078 86),(R (R Z5399 u56 56) u120 120),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6440,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3105⟩,⟨⟨Z244,(R Z4857 u126 126),Z244,Z244⟩,⟨Z1316,(R (R Z5584 u87 87) u126 126),Z1316,Z1316⟩,⟨(R u109 Z2314 109),(R (R (R Z6922 u16 16) u80 80) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3522⟩,⟨⟨Z488,(R Z5049 u126 126),Z488,Z488⟩,⟨(R u96 (R u86 Z1556 86) 96),(R (R Z5792 u56 56) u120 120),(R u96 (R u86 Z1556 86) 96),(R u96 (R u86 Z1556 86) 96)⟩,⟨(R u49 Z2524 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3764⟩,⟨⟨(R Z772 u80 80),(R (R Z5233 u87 87) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1949,Z6052,Z1949,Z1949⟩,⟨Z2801,(R Z7526 u92 92),Z2801,Z2801⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4712 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1143 86),(R Z5514 u87 87),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R u43 Z2212 43),(R Z6548 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3176⟩,⟨⟨Z310,(R Z4916 u78 78),Z310,Z310⟩,⟨Z1350,(R Z5636 u126 126),Z1350,Z1350⟩,⟨(R u45 Z2331 45),Z7020,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3594⟩,⟨⟨(R u43 Z522 43),(R (R Z5086 u78 78) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1731,(R (R Z5832 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R (R Z7343 u16 16) u80 80) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3874⟩,⟨⟨(R u86 Z927 86),Z5262,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1990,Z6134,Z1990,Z1990⟩,⟨(R u113 Z2930 113),Z7673,(R u113 Z2930 113),(R u113 Z2930 113)⟩,(R Z4380 u87 87)⟩⟩,⟨⟨⟨Z141,(R Z4757 u78 78),Z141,Z141⟩,⟨(R Z1173 u31 31),(R Z5536 u87 87),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u107 Z2238 107),Z6684,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3375⟩,⟨⟨Z357,(R (R Z4948 u56 56) u120 120),Z357,Z357⟩,⟨(R u95 Z1397 95),(R Z5678 u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7093,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3671⟩,⟨⟨Z589,(R Z5133 u78 78),Z589,Z589⟩,⟨(R u43 Z1789 43),(R (R Z5859 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u56 56),(R (R Z7381 u16 16) u80 80),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(R Z4044 u126 126)⟩,⟨⟨Z994,(R Z5301 u126 126),Z994,Z994⟩,⟨Z2043,(R (R Z6248 u16 16) u80 80),Z2043,Z2043⟩,(R Z2995 u126 126),(R Z4418 u87 87)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4822 u56 56) u87 87) u120 120),Z187,Z187⟩,⟨Z1284,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1284,Z1284⟩,⟨(R u107 Z2270 107),Z6797,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3462⟩,⟨⟨Z395,(R (R Z5008 u56 56) u120 120),Z395,Z395⟩,⟨(R Z1490 u31 31),(R (R Z5728 u56 56) u120 120),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u113 Z2507 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3719⟩,⟨⟨(R u45 Z634 45),(R (R Z5176 u78 78) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1876,Z5976,Z1876,Z1876⟩,⟨(R u113 Z2713 113),(R Z7444 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4148 u78 78)⟩,⟨⟨Z1016,(R Z5339 u87 87),Z1016,Z1016⟩,⟨Z2076,(R Z6364 u92 92),Z2076,Z2076⟩,Z3052,(R (R Z4499 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4660 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1125 86),(R (R Z5404 u56 56) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6456 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z262,(R (R Z4885 u56 56) u120 120),Z262,Z262⟩,⟨Z1320,(R Z5596 u126 126),Z1320,Z1320⟩,⟨(R u109 Z2319 109),(R (R Z6930 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3545⟩,⟨⟨Z500,(R (R Z5053 u56 56) u120 120),Z500,Z500⟩,⟨(R u96 (R u95 Z1604 95) 96),(R Z5805 u126 126),(R u96 (R u95 Z1604 95) 96),(R u96 (R u95 Z1604 95) 96)⟩,⟨(R u49 Z2528 49),(R (R Z7309 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5242,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1959,Z6068,Z1959,Z1959⟩,⟨Z2827,Z7535,Z2827,Z2827⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4720 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1147 86),(R (R Z5519 u87 87) u126 126),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u43 Z2218 43),(R Z6564 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3237 u31 31)⟩,⟨⟨Z335,(R Z4923 u87 87),Z335,Z335⟩,⟨(R Z1355 u92 92),Z5644,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2335 45),(R (R Z7057 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3602⟩,⟨⟨(R u107 Z547 107),(R (R Z5106 u78 78) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1756,(R Z5837 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R (R Z7351 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3882⟩,⟨⟨Z959,(R Z5266 u126 126),Z959,Z959⟩,⟨Z1994,Z6156,Z1994,Z1994⟩,⟨Z2958,(R Z7736 u92 92),Z2958,Z2958⟩,(R Z4392 u87 87)⟩⟩,⟨⟨⟨Z159,(R (R Z4766 u78 78) u126 126),Z159,Z159⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R Z5540 u87 87) u126 126),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨Z2242,(R (R Z6732 u16 16) u80 80),Z2242,Z2242⟩,Z3395⟩,⟨⟨Z366,(R (R (R Z4975 u56 56) u87 87) u120 120),Z366,Z366⟩,⟨Z1416,(R (R Z5694 u56 56) u120 120),Z1416,Z1416⟩,⟨Z2435,Z7125,Z2435,Z2435⟩,Z3682⟩,⟨⟨Z606,(R Z5143 u78 78),Z606,Z606⟩,⟨(R u107 Z1827 107),(R (R Z5865 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2669,Z7399,Z2669,Z2669⟩,Z4076⟩,⟨⟨Z998,(R (R Z5307 u56 56) u120 120),Z998,Z998⟩,⟨Z2048,(R (R Z6280 u16 16) u80 80),Z2048,Z2048⟩,(R u43 Z3005 43),Z4452⟩⟩,⟨⟨⟨Z192,(R (R Z4834 u56 56) u120 120),Z192,Z192⟩,⟨Z1304,(R Z5572 u87 87),Z1304,Z1304⟩,⟨(R u107 Z2274 107),Z6824,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3467⟩,⟨⟨(R Z404 u80 80),Z5021,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1517,(R Z5736 u126 126),Z1517,Z1517⟩,⟨(R u113 Z2511 113),Z7202,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3733⟩,⟨⟨Z688,(R (R (R Z5187 u56 56) u78 78) u120 120),Z688,Z688⟩,⟨Z1884,(R Z5992 u92 92),Z1884,Z1884⟩,⟨(R u113 Z2725 113),Z7456,(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4168 u78 78)⟩,⟨⟨Z1028,Z5351,Z1028,Z1028⟩,⟨Z2082,Z6381,Z2082,Z2082⟩,(R u64 Z3065 64),Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4548 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1041 u92 92),Z5368,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2093,Z6404,Z2093,Z2093⟩,Z3092⟩,⟨⟨(R u1 Z206 1),Z4844,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1309,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1309,Z1309⟩,⟨(R u45 Z2299 45),(R (R Z6885 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3496⟩,⟨⟨(R u65 Z446 65),(R Z5034 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1538,Z5746,Z1538,Z1538⟩,⟨(R u113 Z2516 113),(R Z7255 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3741⟩,⟨⟨Z696,(R (R Z5204 u56 56) u120 120),Z696,Z696⟩,⟨(R u45 Z1892 45),Z6016,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2756 u22 22) u56 56),Z7506,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1134 86),(R (R Z5412 u56 56) u120 120),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2180,Z6480,Z2180,Z2180⟩,(R Z3153 u126 126)⟩,⟨⟨(R u86 Z283 86),(R Z4896 u126 126),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1325,Z5622,Z1325,Z1325⟩,⟨(R u109 Z2324 109),(R Z6992 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3572⟩,⟨⟨(R Z508 u78 78),(R Z5070 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u96 (R u95 Z1653 95) 96),(R (R Z5813 u56 56) u120 120),(R u96 (R u95 Z1653 95) 96),(R u96 (R u95 Z1653 95) 96)⟩,⟨(R u113 Z2549 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3845⟩,⟨⟨(R Z904 u22 22),Z5250,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1967,Z6096,Z1967,Z1967⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7588 u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4740,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R Z5526 u87 87),Z1155,Z1155⟩,⟨(R u107 Z2228 107),Z6592,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z349 u87 87),(R Z4935 u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1368,(R (R Z5649 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u109 Z2356 109),Z7068,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3635⟩,⟨⟨Z559,(R (R (R Z5113 u78 78) u87 87) u126 126),Z559,Z559⟩,⟨Z1775,(R (R Z5847 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u113 Z2605 113),(R (R (R Z7360 u16 16) u80 80) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3984⟩,⟨⟨Z986,Z5291,Z986,Z986⟩,⟨Z2018,Z6220,Z2018,Z2018⟩,⟨Z2975,Z7778,Z2975,Z2975⟩,(R Z4402 u87 87)⟩⟩,⟨⟨⟨Z176,(R Z4782 u126 126),Z176,Z176⟩,⟨(R u86 Z1239 86),(R Z5556 u87 87),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u43 Z2247 43),(R (R Z6770 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3451⟩,⟨⟨(R Z377 u16 16),(R Z4989 u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1427,(R (R Z5702 u56 56) u120 120),Z1427,Z1427⟩,⟨(R (R Z2485 u80 80) u128 128),Z7140,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3708⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5163 u78 78) u126 126),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1858,(R (R Z5870 u56 56) u120 120),Z1858,Z1858⟩,⟨(R Z2680 u120 120),Z7414,(R Z2680 u120 120),(R Z2680 u120 120)⟩,(R (R Z4106 u56 56) u120 120)⟩,⟨⟨Z1003,(R Z5327 u87 87),Z1003,Z1003⟩,⟨Z2054,(R Z6312 u92 92),Z2054,Z2054⟩,(R u107 Z3033 107),Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4616 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1067 u22 22),(R (R Z5393 u56 56) u120 120),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2100 u120 120),Z6428,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u65 Z231 65),Z4854,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1313,(R (R (R Z5581 u56 56) u87 87) u120 120),Z1313,Z1313⟩,⟨(R u45 Z2310 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3517⟩,⟨⟨Z472,(R Z5045 u126 126),Z472,Z472⟩,⟨(R u96 Z1546 96),(R Z5750 u126 126),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2521 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3760⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5230 u87 87),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u109 Z1930 109),(R (R Z6037 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u86 Z2779 86),Z7518,(R u86 Z2779 86),(R u86 Z2779 86)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4700,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1140 86),(R Z5510 u87 87),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2204,Z6511,Z2204,Z2204⟩,(R u64 Z3171 64)⟩,⟨⟨Z300,(R Z4901 u126 126),Z300,Z300⟩,⟨Z1341,(R Z5630 u126 126),Z1341,Z1341⟩,⟨(R u109 Z2328 109),Z7003,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3589⟩,⟨⟨(R u43 Z516 43),(R Z5077 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5824 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3866⟩,⟨⟨(R u86 Z920 86),Z5255,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1985,Z6120,Z1985,Z1985⟩,⟨(R u113 Z2921 113),(R Z7647 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4370 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4754 u78 78) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,(R Z5531 u87 87),Z1164,Z1164⟩,⟨(R u107 Z2235 107),Z6664,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3322⟩,⟨⟨Z353,Z4944,Z353,Z353⟩,⟨(R Z1383 u31 31),(R (R Z5659 u56 56) u120 120),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7088,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3654⟩,⟨⟨(R Z586 u16 16),(R Z5124 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1781,(R (R Z5853 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2617 113),(R (R Z7366 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4020⟩,⟨⟨Z991,Z5297,Z991,Z991⟩,⟨Z2029,(R (R Z6242 u16 16) u80 80),Z2029,Z2029⟩,Z2988,(R Z4410 u87 87)⟩⟩,⟨⟨⟨Z184,Z4798,Z184,Z184⟩,⟨Z1255,(R (R (R Z5562 u56 56) u87 87) u120 120),Z1255,Z1255⟩,⟨(R u43 Z2251 43),Z6784,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3456⟩,⟨⟨Z385,(R Z5000 u126 126),Z385,Z385⟩,⟨Z1466,(R Z5707 u126 126),Z1466,Z1466⟩,⟨(R u49 Z2495 49),(R (R (R Z7178 u16 16) u80 80) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3715⟩,⟨⟨(R u45 Z625 45),(R (R Z5170 u78 78) u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1869,Z5960,Z1869,Z1869⟩,⟨(R u49 Z2694 49),Z7429,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4126 u78 78)⟩,⟨⟨Z1007,(R Z5333 u87 87),Z1007,Z1007⟩,⟨Z2062,Z6340,Z2062,Z2062⟩,(R u107 Z3044 107),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4634 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1094 u87 87),(R Z5401 u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6444,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z247,(R (R Z4872 u56 56) u120 120),Z247,Z247⟩,⟨Z1317,(R Z5585 u87 87),Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R (R Z6923 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3524⟩,⟨⟨Z489,Z5050,Z489,Z489⟩,⟨(R u96 (R u95 Z1599 95) 96),Z5795,(R u96 (R u95 Z1599 95) 96),(R u96 (R u95 Z1599 95) 96)⟩,⟨(R u49 Z2525 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5235,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1953,Z6056,Z1953,Z1953⟩,⟨Z2802,Z7532,Z2802,Z2802⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4714 u56 56) u120 120) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1144 86),(R Z5515 u87 87),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u43 Z2213 43),(R Z6552 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3183⟩,⟨⟨Z320,(R (R (R Z4917 u56 56) u78 78) u120 120),Z320,Z320⟩,⟨Z1352,(R (R Z5639 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u45 Z2332 45),(R (R Z7037 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3595⟩,⟨⟨(R u43 Z531 43),(R Z5087 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1742,(R (R (R Z5833 u56 56) u120 120) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R (R Z7344 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3875⟩,⟨⟨Z933,Z5263,Z933,Z933⟩,⟨Z1991,Z6136,Z1991,Z1991⟩,⟨(R u113 Z2934 113),(R Z7691 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4386 u87 87)⟩⟩,⟨⟨⟨Z146,(R Z4761 u78 78),Z146,Z146⟩,⟨Z1201,(R Z5537 u87 87),Z1201,Z1201⟩,⟨(R u107 Z2239 107),Z6696,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3378⟩,⟨⟨Z359,(R Z4950 u126 126),Z359,Z359⟩,⟨(R u95 Z1403 95),(R (R Z5683 u56 56) u120 120),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7098,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3672⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5134 u56 56) u78 78) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5860 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,(R (R Z7392 u16 16) u80 80),Z2662,Z2662⟩,Z4054⟩,⟨⟨Z995,(R (R Z5303 u56 56) u120 120),Z995,Z995⟩,⟨Z2044,(R (R (R Z6256 u16 16) u80 80) u92 92),Z2044,Z2044⟩,(R Z2997 u126 126),(R Z4420 u87 87)⟩⟩,⟨⟨⟨Z188,(R (R Z4824 u87 87) u126 126),Z188,Z188⟩,⟨Z1287,(R Z5569 u87 87),Z1287,Z1287⟩,⟨(R u107 Z2271 107),Z6801,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3463⟩,⟨⟨Z398,Z5009,Z398,Z398⟩,⟨(R u95 Z1503 95),(R Z5730 u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u113 Z2508 113),Z7191,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3721⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1879,Z5980,Z1879,Z1879⟩,⟨(R u113 Z2718 113),(R Z7447 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4158 u78 78)⟩,⟨⟨Z1021,Z5347,Z1021,Z1021⟩,⟨Z2077,Z6366,Z2077,Z2077⟩,(R u64 Z3057 64),(R (R Z4500 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4676,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1127 86),Z5407,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2155,Z6460,Z2155,Z2155⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z268 u22 22),(R Z4887 u126 126),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1321,Z5603,Z1321,Z1321⟩,⟨(R u109 Z2320 109),Z6950,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3546⟩,⟨⟨Z501,(R Z5054 u126 126),Z501,Z501⟩,⟨(R u96 (R u95 Z1605 95) 96),(R (R Z5807 u56 56) u120 120),(R u96 (R u95 Z1605 95) 96),(R u96 (R u95 Z1605 95) 96)⟩,⟨(R u49 Z2529 49),(R (R (R Z7310 u16 16) u80 80) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3814⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5243 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1962,Z6076,Z1962,Z1962⟩,⟨Z2830,Z7536,Z2830,Z2830⟩,Z4282⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4732 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1149,(R Z5520 u87 87),Z1149,Z1149⟩,⟨(R u43 Z2223 43),Z6574,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u95 Z3250 95)⟩,⟨⟨Z341,Z4929,Z341,Z341⟩,⟨(R Z1356 u92 92),(R Z5645 u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2336 45),(R (R Z7059 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3603⟩,⟨⟨(R u107 Z548 107),(R (R Z5107 u78 78) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1768,(R (R Z5839 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R (R (R Z7353 u16 16) u80 80) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3883⟩,⟨⟨Z962,Z5267,Z962,Z962⟩,⟨Z1995,Z6160,Z1995,Z1995⟩,⟨Z2959,(R Z7737 u92 92),Z2959,Z2959⟩,(R Z4394 u87 87)⟩⟩,⟨⟨⟨Z160,(R Z4770 u87 87),Z160,Z160⟩,⟨(R (R Z1224 u22 22) u56 56),(R Z5541 u87 87),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R u43 Z2243 43),Z6734,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3399⟩,⟨⟨Z369,(R (R Z4977 u87 87) u126 126),Z369,Z369⟩,⟨Z1417,(R Z5696 u126 126),Z1417,Z1417⟩,⟨(R Z2457 u16 16),(R Z7128 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3683⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z5144 u56 56) u78 78) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u107 Z1828 107),(R Z5866 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2674,(R Z7401 u92 92),Z2674,Z2674⟩,Z4080⟩,⟨⟨Z999,(R (R (R Z5308 u56 56) u120 120) u126 126),Z999,Z999⟩,⟨Z2049,(R (R Z6284 u16 16) u80 80),Z2049,Z2049⟩,(R u43 Z3009 43),(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨Z193,Z4835,Z193,Z193⟩,⟨Z1305,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1305,Z1305⟩,⟨(R u107 Z2275 107),(R Z6839 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3488⟩,⟨⟨(R Z405 u80 80),(R (R Z5025 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1519,(R (R Z5739 u56 56) u120 120),Z1519,Z1519⟩,⟨(R u113 Z2512 113),(R Z7217 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3735⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1885,Z5994,Z1885,Z1885⟩,⟨(R u113 Z2726 113),Z7458,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4172 u78 78)⟩,⟨⟨Z1031,Z5352,Z1031,Z1031⟩,⟨Z2084,Z6384,Z2084,Z2084⟩,Z3067,Z4534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4552,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,(R (R Z5369 u56 56) u120 120),Z1042,Z1042⟩,⟨(R Z2096 u120 120),(R Z6412 u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u1 Z213 1),(R (R Z4845 u56 56) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1310,(R Z5578 u87 87),Z1310,Z1310⟩,⟨(R u45 Z2300 45),Z6887,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3498⟩,⟨⟨Z455,Z5035,Z455,Z455⟩,⟨(R (R Z1540 u22 22) u32 32),(R (R Z5747 u56 56) u120 120),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R u113 Z2517 113),Z7261,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩,⟨⟨(R Z697 u16 16),(R Z5206 u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1913,Z6020,Z1913,Z1913⟩,⟨(R (R Z2757 u22 22) u56 56),Z7507,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4694 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1137 86),(R (R (R Z5413 u56 56) u120 120) u126 126),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2201,Z6484,Z2201,Z2201⟩,(R u64 Z3160 64)⟩,⟨⟨(R u86 Z285 86),(R (R Z4898 u56 56) u120 120),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1326,(R Z5623 u126 126),Z1326,Z1326⟩,⟨(R u109 Z2325 109),(R Z6994 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3574⟩,⟨⟨(R Z510 u78 78),(R (R Z5071 u78 78) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u96 (R (R Z1677 u80 80) u92 92) 96) u128 128),(R Z5814 u126 126),(R (R u96 (R (R Z1677 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u80 80) u92 92) 96) u128 128)⟩,⟨(R u113 Z2550 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3854⟩,⟨⟨(R Z905 u22 22),Z5252,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1969,(R (R Z6108 u16 16) u80 80),Z1969,Z1969⟩,⟨(R (R Z2838 u87 87) u120 120),Z7602,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R Z4308 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4747 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1158,Z1158⟩,⟨(R u107 Z2229 107),Z6596,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z350 u87 87),Z4939,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1369,(R Z5650 u126 126),Z1369,Z1369⟩,⟨(R u109 Z2357 109),Z7073,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3641⟩,⟨⟨Z565,(R (R Z5114 u78 78) u87 87),Z565,Z565⟩,⟨Z1778,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2612 113),(R (R Z7363 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3986⟩,⟨⟨(R Z988 u87 87),(R (R Z5294 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2020,(R (R Z6236 u16 16) u80 80),Z2020,Z2020⟩,⟨Z2976,Z7783,Z2976,Z2976⟩,(R Z4404 u87 87)⟩⟩,⟨⟨⟨Z178,Z4794,Z178,Z178⟩,⟨(R u96 (R u86 Z1241 86) 96),(R (R Z5557 u87 87) u126 126),(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨(R u43 Z2248 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3452⟩,⟨⟨(R Z378 u16 16),Z4990,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1428,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1428,Z1428⟩,⟨(R (R Z2486 u80 80) u128 128),Z7142,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3710⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5166 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1859,(R (R (R Z5871 u56 56) u120 120) u126 126),Z1859,Z1859⟩,⟨Z2681,(R Z7424 u92 92),Z2681,Z2681⟩,(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z1004,(R Z5328 u87 87),Z1004,Z1004⟩,⟨Z2056,Z6316,Z2056,Z2056⟩,(R u107 Z3035 107),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1076 86),(R Z5395 u126 126),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R Z2101 u120 120),Z6432,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u65 Z232 65),(R (R Z4855 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1314,(R (R (R (R Z5582 u56 56) u87 87) u120 120) u126 126),Z1314,Z1314⟩,⟨(R u45 Z2312 45),(R (R Z6918 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3519⟩,⟨⟨Z475,(R (R Z5047 u56 56) u120 120),Z475,Z475⟩,⟨(R u96 (R u86 Z1547 86) 96),Z5751,(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,⟨Z2522,(R (R (R Z7297 u16 16) u80 80) u92 92),Z2522,Z2522⟩,Z3761⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R (R Z5231 u56 56) u87 87) u120 120),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u109 Z1931 109),(R (R Z6040 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7522 u92 92),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4702 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1141 86),(R Z5512 u87 87),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2205,Z6516,Z2205,Z2205⟩,(R u64 Z3173 64)⟩,⟨⟨Z308,(R Z4903 u126 126),Z308,Z308⟩,⟨Z1342,Z5631,Z1342,Z1342⟩,⟨Z2329,Z7004,Z2329,Z2329⟩,Z3591⟩,⟨⟨(R u43 Z519 43),(R Z5083 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5825,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),(R (R (R Z7333 u16 16) u80 80) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3868⟩,⟨⟨(R u86 Z921 86),(R Z5256 u126 126),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1988,Z6124,Z1988,Z1988⟩,⟨(R u113 Z2924 113),Z7655,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4374 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4755 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z5533 u87 87),Z1167,Z1167⟩,⟨(R u107 Z2236 107),Z6676,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3327⟩,⟨⟨Z354,Z4946,Z354,Z354⟩,⟨(R Z1385 u31 31),(R Z5661 u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7091,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3656⟩,⟨⟨(R Z587 u16 16),(R (R Z5125 u78 78) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1782,(R (R Z5857 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2628,(R (R Z7367 u16 16) u80 80),Z2628,Z2628⟩,Z4032⟩,⟨⟨Z992,(R (R Z5299 u56 56) u120 120),Z992,Z992⟩,⟨Z2032,(R (R Z6244 u16 16) u80 80),Z2032,Z2032⟩,(R Z2993 u126 126),(R (R Z4414 u87 87) u126 126)⟩⟩,⟨⟨⟨Z185,(R Z4815 u87 87),Z185,Z185⟩,⟨Z1281,(R (R Z5564 u87 87) u126 126),Z1281,Z1281⟩,⟨(R u43 Z2252 43),Z6788,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3458⟩,⟨⟨Z386,Z5004,Z386,Z386⟩,⟨Z1471,Z5720,Z1471,Z1471⟩,⟨(R u49 Z2505 49),(R (R Z7179 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩,⟨⟨(R u45 Z627 45),(R Z5171 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1873,(R (R Z5968 u16 16) u80 80),Z1873,Z1873⟩,⟨(R u113 Z2708 113),(R Z7434 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4134 u78 78) u87 87)⟩,⟨⟨Z1008,(R Z5334 u87 87),Z1008,Z1008⟩,⟨Z2064,Z6352,Z2064,Z2064⟩,(R u107 Z3045 107),(R (R Z4497 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4636 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1122 86),Z5402,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6452,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z249,(R (R Z4879 u56 56) u120 120),Z249,Z249⟩,⟨Z1318,(R (R Z5586 u87 87) u126 126),Z1318,Z1318⟩,⟨(R u109 Z2316 109),(R (R Z6925 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3525⟩,⟨⟨Z495,(R (R Z5051 u56 56) u120 120),Z495,Z495⟩,⟨(R u96 (R u95 Z1601 95) 96),(R (R Z5798 u56 56) u120 120),(R u96 (R u95 Z1601 95) 96),(R u96 (R u95 Z1601 95) 96)⟩,⟨(R u49 Z2526 49),(R (R Z7307 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5239,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1955,(R Z6064 u92 92),Z1955,Z1955⟩,⟨Z2804,Z7533,Z2804,Z2804⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4716 u56 56) u120 120) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1145 86),(R Z5516 u87 87),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u43 Z2214 43),(R Z6556 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3211⟩,⟨⟨Z328,(R Z4918 u78 78),Z328,Z328⟩,⟨Z1353,(R Z5641 u126 126),Z1353,Z1353⟩,⟨(R u45 Z2333 45),(R (R Z7054 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3596⟩,⟨⟨(R u107 Z542 107),(R (R Z5103 u78 78) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1754,(R (R Z5834 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2575,(R (R Z7347 u16 16) u80 80),Z2575,Z2575⟩,Z3880⟩,⟨⟨Z936,(R (R Z5264 u56 56) u120 120),Z936,Z936⟩,⟨Z1992,Z6148,Z1992,Z1992⟩,⟨Z2942,(R Z7695 u92 92),Z2942,Z2942⟩,(R Z4388 u87 87)⟩⟩,⟨⟨⟨Z152,(R Z4763 u78 78),Z152,Z152⟩,⟨Z1207,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1207,Z1207⟩,⟨(R u107 Z2240 107),(R (R Z6715 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3392⟩,⟨⟨Z360,Z4951,Z360,Z360⟩,⟨(R Z1410 u92 92),(R Z5685 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7109,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3675⟩,⟨⟨(R Z591 u16 16),(R Z5135 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5863 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2663,(R (R Z7393 u16 16) u80 80),Z2663,Z2663⟩,Z4056⟩,⟨⟨Z996,Z5304,Z996,Z996⟩,⟨Z2046,(R (R Z6260 u16 16) u80 80),Z2046,Z2046⟩,(R Z2998 u126 126),Z4428⟩⟩,⟨⟨⟨Z189,Z4831,Z189,Z189⟩,⟨Z1301,(R (R Z5570 u87 87) u126 126),Z1301,Z1301⟩,⟨(R u107 Z2272 107),Z6809,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3464⟩,⟨⟨(R Z400 u80 80),(R Z5010 u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u95 Z1504 95),Z5731,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u113 Z2509 113),(R Z7192 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3722⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1880,Z5984,Z1880,Z1880⟩,⟨(R u113 Z2719 113),(R Z7448 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4160 u78 78)⟩,⟨⟨Z1022,(R (R Z5348 u56 56) u120 120),Z1022,Z1022⟩,⟨Z2079,Z6368,Z2079,Z2079⟩,Z3061,(R Z4508 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4677 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1128 86),(R (R Z5408 u56 56) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2176,Z6466,Z2176,Z2176⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z270 u22 22),(R (R Z4890 u56 56) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1322,(R (R Z5604 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u109 Z2321 109),Z6952,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3547⟩,⟨⟨Z505,(R Z5056 u126 126),Z505,Z505⟩,⟨(R u96 (R u95 Z1608 95) 96),Z5808,(R u96 (R u95 Z1608 95) 96),(R u96 (R u95 Z1608 95) 96)⟩,⟨(R u49 Z2530 49),(R (R Z7311 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5244,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1964,Z6084,Z1964,Z1964⟩,⟨(R Z2834 u120 120),Z7537,(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z4294⟩⟩,⟨⟨⟨Z87,Z4734,Z87,Z87⟩,⟨Z1151,(R Z5521 u87 87),Z1151,Z1151⟩,⟨(R u43 Z2224 43),Z6584,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3258 u128 128)⟩,⟨⟨Z344,Z4930,Z344,Z344⟩,⟨(R Z1359 u92 92),Z5646,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2337 45),(R (R Z7064 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3613⟩,⟨⟨(R u107 Z554 107),(R (R Z5108 u78 78) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1771,(R Z5841 u126 126),Z1771,Z1771⟩,⟨(R u113 Z2602 113),(R (R (R Z7356 u16 16) u80 80) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3884⟩,⟨⟨(R Z983 u87 87),(R (R Z5281 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1999,Z6184,Z1999,Z1999⟩,⟨Z2962,(R Z7738 u92 92),Z2962,Z2962⟩,(R Z4396 u87 87)⟩⟩,⟨⟨⟨Z161,Z4773,Z161,Z161⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),(R Z5553 u87 87),(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨(R u43 Z2244 43),Z6739,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3432⟩,⟨⟨Z372,Z4983,Z372,Z372⟩,⟨Z1421,(R (R Z5698 u56 56) u120 120),Z1421,Z1421⟩,⟨(R Z2482 u128 128),(R Z7131 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3684⟩,⟨⟨(R Z613 u80 80),(R Z5145 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1833,Z5867,Z1833,Z1833⟩,⟨(R Z2676 u120 120),Z7402,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z4088⟩,⟨⟨Z1000,(R (R Z5309 u56 56) u120 120),Z1000,Z1000⟩,⟨Z2050,(R (R Z6287 u16 16) u80 80),Z2050,Z2050⟩,(R u43 Z3018 43),(R (R Z4456 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4836 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1306,(R Z5574 u87 87),Z1306,Z1306⟩,⟨(R u107 Z2276 107),Z6851,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3489⟩,⟨⟨(R u65 Z434 65),(R Z5027 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1525,(R (R Z5743 u56 56) u120 120),Z1525,Z1525⟩,⟨(R u113 Z2513 113),(R Z7238 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3737⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1887,Z5996,Z1887,Z1887⟩,⟨Z2731,Z7492,Z2731,Z2731⟩,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨Z1034,Z5357,Z1034,Z1034⟩,⟨Z2086,Z6388,Z2086,Z2086⟩,(R u64 Z3070 64),Z4536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22582 ok22582)
