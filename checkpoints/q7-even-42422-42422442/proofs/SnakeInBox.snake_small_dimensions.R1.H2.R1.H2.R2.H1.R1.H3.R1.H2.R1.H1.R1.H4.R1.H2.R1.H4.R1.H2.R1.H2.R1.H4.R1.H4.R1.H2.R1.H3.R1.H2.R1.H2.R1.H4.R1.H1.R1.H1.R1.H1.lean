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
private def s32660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 1071944681372106760) (lf 57349)) (node (lf 10773348923200854310916) (lf 878301994438541356) (lf 8560226102284798001212) (lf 10773348923200854310916)) (node (lf 12685107373) (lf 9371954879332323426328) (lf 12685107373) (lf 12685107373)) (node (lf 2089183) (lf 95662612414510) (lf 2089183) (lf 2089183))) (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 6936741460621285212172) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 1116999922454822970) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 1144016568389681180) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 837769591349788726) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394254614662) (lf 3309923) (lf 747687708834709540) (lf 927828394254614662)) (node (lf 61026184060943) (lf 819741997224149008) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967751) (lf 7379535385880762466334) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 9371900862525073948744) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520954929289) (lf 107212584484888) (lf 1099008062188847212) (lf 88520954929289)) (node (lf 837769598262853778) (lf 136347495530512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1630359) (lf 8264925065921484406828) (lf 1630359) (lf 1630359)) (node (lf 16712114409) (lf 122607493185586) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1335435) (lf 3408153) (lf 7231970428395444469768) (lf 1335435)) (node (lf 127005338443943) (lf 878301994572759086) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705583) (lf 837761893560287260) (lf 69823216705583) (lf 69823216705583)) (node (lf 106994141370981130044981282) (lf 9371900848231422787630) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3227973) (lf 8781496932788888633356) (lf 1006739467)) (node (lf 59926672416811) (lf 1117002666804314179) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874249) (lf 136347495530524) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257833) (lf 9371873831031705026614) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389090457605750796) (lf 3285391) (lf 855775199403425830) (lf 10035389090457605750796)) (node (lf 97318524477583) (lf 783720896249823248) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412305) (lf 9150512888952648220702) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040730801) (lf 630578720192692232) (lf 16040730801) (lf 16040730801))) (node (node (lf 3959676955) (lf 107212987154460) (lf 7674692301558441803812) (lf 3959676955)) (node (lf 16577388711) (lf 6346391613663047041048) (lf 16577388711) (lf 16577388711)) (node (lf 16711885013) (lf 8264961094718503436332) (lf 16711885013) (lf 16711885013)) (node (lf 16846315707) (lf 950356289807319082) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 6493893502061884063756) (lf 9463472261)) (node (lf 57727649128485) (lf 13423108168) (lf 57727649128485) (lf 57727649128485)) (node (lf 860289795624386718) (lf 900815587817930780) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7315726437) (lf 116560715481146) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217674763) (lf 3539277) (lf 1062937482520002574) (lf 42334217674763)) (node (lf 59927477723149) (lf 1117009268907638868) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107668906121) (lf 774706002426953758) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 1144016568389828666) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 3359103) (lf 846773497706807344) (lf 46731190542357)) (node (lf 8781442908838841073806) (lf 1144009971319816208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 679955) (lf 11274911784) (lf 679955) (lf 679955)) (node (lf 2007157) (lf 950349690724188172) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 123158389325852) (lf 8560136018197622521894) (lf 10551960982613777399830)) (node (lf 34638710399027) (lf 7822203197156533583896) (lf 34638710399027) (lf 34638710399027)) (node (lf 614427) (lf 8265042159511796252716) (lf 614427) (lf 614427)) (node (lf 8523735103) (lf 1062972120223285308) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 936836692819181580) (lf 9597689991)) (node (lf 128104984289445) (lf 900827140072210486) (lf 128104984289445) (lf 128104984289445)) (node (lf 1613893) (lf 17046683676) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 13825065036) (lf 15906676901) (lf 15906676901))) (node (node (lf 43431850270731) (lf 3473751) (lf 747685509006147604) (lf 43431850270731)) (node (lf 130304812884133) (lf 92361661317136) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 10603724830) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941739) (lf 136347495530560) (lf 1941739) (lf 1941739))) (node (node (lf 3691192343) (lf 1335312) (lf 1044938478381236284) (lf 3691192343)) (node (lf 11215841098488869093392) (lf 102258876825616) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 974937) (lf 7822320299542938452008) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 1062965519932293132) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805821592) (lf 1008913529518686238) (lf 7010609521500759752752) (lf 10805821592)) (node (lf 138001528610987) (lf 9371783742546483036184) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810525) (lf 9372062976718496792620) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 6936615357632695353352) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 6936723444023752441864) (lf 155659)) (node (lf 1026915284316102818) (lf 107213927055404) (lf 8781695117560772362300) (lf 1026915284316102818)) (node (lf 35738356244527) (lf 783713199668314140) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709890896033) (lf 1116988373153087534) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 79791760605869320014209028) (lf 3178813) (lf 6936768482219049484300) (lf 79791760605869320014209028)) (node (lf 129204361732267) (lf 10939367488) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893181639) (lf 116553870213148) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 9371783759039157452854) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574514024582) (lf 3228009) (lf 846766900637040676) (lf 7600842271574514024582)) (node (lf 34637770743823) (lf 1116979577059786768) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532684431) (lf 900806791725056030) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718415) (lf 1117005965339246668) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780629) (lf 13087473688) (lf 6936741473815424745508) (lf 10805780629)) (node (lf 1499191) (lf 1144027563506122768) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 102266124582956) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 129756533358700) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 8781496930589865377800) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 1008901984982138926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823216672799) (lf 954855485616750620) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 102266795671606) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3293511) (lf 7674728317161321299980) (lf 9597722763)) (node (lf 33538124898317) (lf 116559171977292) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614661) (lf 1117009263874179100) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241449) (lf 9150593966940080570422) (lf 15638241449) (lf 15638241449))) (node (node (lf 1543675923) (lf 3228021) (lf 1071947981517602854) (lf 1543675923)) (node (lf 105015105904807) (lf 900814488306286608) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750363153) (lf 9371900839435329765406) (lf 53331750363153) (lf 53331750363153)) (node (lf 15638077617) (lf 792708307583631368) (lf 15638077617) (lf 15638077617))) (node (node (lf 12550627475) (lf 1597468) (lf 9002857874867945439268) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 7822176175558769311768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 837764093791649836) (lf 15101272217) (lf 15101272217)) (node (lf 16443613373) (lf 1004406082405629994) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 6493920523659648335884) (lf 10000375941)) (node (lf 97318121824421) (lf 14228676692) (lf 97318121824421) (lf 97318121824421)) (node (lf 1144019320927797406) (lf 1008901980485435420) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7852630117) (lf 13422362688) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 3457359) (lf 6936723447322287325198) (lf 42334217805837)) (node (lf 130304007577771) (lf 1144037461594194016) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 9150359766565317345310) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 8265096210403906191418) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182981046451145187332) (lf 3244417) (lf 1044931881311469616) (lf 10182981046451145187332)) (node (lf 1450033) (lf 13422362640) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 139649252048936) (lf 1728659) (lf 1728659)) (node (lf 16712114419) (lf 950356287794053132) (lf 16712114419) (lf 16712114419))) (node (node (lf 105014166282395) (lf 774708756708950046) (lf 6936768498711723900970) (lf 105014166282395)) (node (lf 34638576115755) (lf 102264782405656) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 1008900880974053420) (lf 1810643) (lf 1810643)) (node (lf 1148555360443547838) (lf 6272523563778688778248) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 1098966279404814348) (lf 11208351879)) (node (lf 11879653513) (lf 1008906383028650038) (lf 11879653513) (lf 11879653513)) (node (lf 55531042086981) (lf 100060658843676) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 17046683724) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 3440987) (lf 846764700808478740) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 102258473926672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 116558836432926) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941677) (lf 1144027563506122816) (lf 1941677) (lf 1941677))) (node (node (lf 10268893319) (lf 107214866432016) (lf 882809991307231294) (lf 10268893319)) (node (lf 11879702701) (lf 1144016568389681168) (lf 11879702701) (lf 11879702701)) (node (lf 581655) (lf 1116985074618302504) (lf 581655) (lf 581655)) (node (lf 16712130743) (lf 792711605313208334) (lf 16712130743) (lf 16712130743))) (node (node (lf 15033704600) (lf 1116999920575774750) (lf 8707709976285125509168) (lf 15033704600)) (node (lf 9224227824150619963546) (lf 1116976278525181976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 116559910174766) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 720657313366704136) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 6936741458422261956616) (lf 1204357)) (node (lf 1368103) (lf 1008913530458210348) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 86865713807388) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714698912) (lf 8265042160611307880494) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 110512261111941) (lf 3408193) (lf 8560081960708442816524) (lf 110512261111941)) (node (lf 8633913991695816810658) (lf 123158389325888) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893165191) (lf 109956263641116) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757368004680) (lf 7600959378354602573878) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 26939175854089) (lf 3178861) (lf 1044925284241702948) (lf 26939175854089)) (node (lf 61026049777679) (lf 92363272028176) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125265038) (lf 1116979577060065310) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452463) (lf 9150539936938691559502) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14563942553) (lf 900827138058944536) (lf 8707628904894762926116) (lf 14563942553)) (node (lf 11437512784544503480342) (lf 756688302966538264) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288969) (lf 113261241024556) (lf 6510288969) (lf 6510288969)) (node (lf 8255266875) (lf 134155385176180) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 8560172030501967134728) (lf 2483101701)) (node (lf 1384489) (lf 1144009973803499566) (lf 1384489) (lf 1384489)) (node (lf 140200551866551) (lf 11543085084) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892547) (lf 116560447045686) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3424585) (lf 738678309348737038) (lf 10403045515)) (node (lf 26941055082509) (lf 136352529055820) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 92369580261406) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 900822185156345914) (lf 15638012073) (lf 15638012073))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 846770199171924010) (lf 82814444134824463330082835)) (node (lf 131404458746027) (lf 1008900880973791248) (lf 131404458746027) (lf 131404458746027)) (node (lf 123709085573321) (lf 94569274638376) (lf 123709085573321) (lf 123709085573321)) (node (lf 130857723101360) (lf 950367282642059272) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 33537050976269) (lf 10939269148) (lf 6494019617145101828134) (lf 33537050976269)) (node (lf 16711491737) (lf 7379472332187444281368) (lf 16711491737) (lf 16711491737)) (node (lf 9150593986187708924056) (lf 9150422824656682041388) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 137455329968316) (lf 1044951123436044330) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 8781316788803793485836) (lf 13221666949)) (node (lf 11879653543) (lf 15033983072) (lf 11879653543) (lf 11879653543)) (node (lf 4362575921) (lf 12482723868) (lf 4362575921) (lf 4362575921)) (node (lf 7852564517) (lf 15033172032) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 3293521) (lf 7010609502809062080526) (lf 81000834017453136196747268)) (node (lf 103915460059277) (lf 83564762955792) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231115) (lf 6862972508620426952734) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 9372062984415078187066) (lf 15772246187) (lf 15772246187))) (node (node (lf 954846693886673028) (lf 10938974224) (lf 855781796473192498) (lf 954846693886673028)) (node (lf 26941189333009) (lf 15033171984) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762089264516544363790356) (lf 900812289283194920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114389) (lf 855760900584882188) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014032031887) (lf 10940039198) (lf 7010609518202224869418) (lf 105014032031887)) (node (lf 105016045559987) (lf 113259898847256) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056415) (lf 8265069181109560524844) (lf 2056415) (lf 2056415)) (node (lf 8523817057) (lf 7010393326728413020168) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 7305658333200028598407) (lf 3244337) (lf 7010501415318493364236) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 102265520652346) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115943859833552900) (lf 1144014369366392860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 139651802185806) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370651179753903570950) (lf 3408225) (lf 1062937482922655764) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 113254932381712) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 6863008537417445982238) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 954873077803089992) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282224791) (lf 13086851088) (lf 1062957274937262148) (lf 12282224791)) (node (lf 1466419) (lf 123151745286160) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 9371873823335123632168) (lf 1827033) (lf 1827033)) (node (lf 17114783927) (lf 950362885400789012) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 107213658521640) (lf 7674701321951836094524) (lf 417827)) (node (lf 35738222026797) (lf 1116976278525280280) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843421) (lf 6863008546213539004462) (lf 1843421) (lf 1843421)) (node (lf 3449251) (lf 765699906710355976) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 6936768480020026228744) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1144021519279570988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956063) (lf 954849988058529820) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 8265069182209072152622) (lf 876647) (lf 876647))) (node (node (lf 900812293645844612) (lf 3522881) (lf 7231970430594467725324) (lf 900812293645844612)) (node (lf 1417261) (lf 927851487487967304) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 1144024264971190300) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282196222757367775272) (lf 954863182198439990) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 44531361882121) (lf 3342701) (lf 765703206855852070) (lf 44531361882121)) (node (lf 105015240155307) (lf 954855485616750608) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 9371846796239801221150) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960209) (lf 9371954912317672259668) (lf 16040960209) (lf 16040960209))) (node (node (lf 2080612379) (lf 1008913529116033048) (lf 8707655926492527198244) (lf 2080612379)) (node (lf 12819292327) (lf 83567984214040) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 139649520484396) (lf 5973286937) (lf 5973286937)) (node (lf 2056379) (lf 950362886474530852) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 9002947931467330224136) (lf 4630618117)) (node (lf 26940786663433) (lf 524323) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015642808479) (lf 11677319196) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990851) (lf 12482773050) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3391821) (lf 846764700405825550) (lf 13624500363)) (node (lf 59926672416781) (lf 1117005965339246659) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 6715389548831227346974) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 9371846811632964010042) (lf 7315742763) (lf 7315742763))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 1062942981286101034) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 819750793317302288) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329751240) (lf 9150368779262130241576) (lf 123159329751240) (lf 123159329751240)) (node (lf 8255348851) (lf 1004417075240370184) (lf 8255348851) (lf 8255348851))) (node (node (lf 10478164998020038606860) (lf 13086851100) (lf 7674638259462424887334) (lf 10478164998020038606860)) (node (lf 136351657033880) (lf 9150359763266782461976) (lf 136351657033880) (lf 136351657033880)) (node (lf 778267) (lf 1144008871808335916) (lf 778267) (lf 778267)) (node (lf 134156258083004) (lf 950362887279837232) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 792721504743063564) (lf 1006706695)) (node (lf 15637749927) (lf 17047249022) (lf 15637749927) (lf 15637749927)) (node (lf 581699) (lf 13825064988) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 116561655005256) (lf 15638241477) (lf 15638241477))) (node (node (lf 11543879818) (lf 3473749) (lf 8707709957593427836942) (lf 11543879818)) (node (lf 130304007577765) (lf 954846689523597328) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 8264925058224903012382) (lf 15772246155) (lf 15772246155)) (node (lf 1639370194860933164) (lf 1008916274136809536) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1237015) (lf 92369915805712) (lf 1071954578587369522) (lf 1237015)) (node (lf 35737416605713) (lf 100060658843664) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117540287063797563540) (lf 1008898681950699560) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 950367282910494732) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104910) (lf 107212987432990) (lf 8707709972986590625834) (lf 8191210140627843104910)) (node (lf 103916399583387) (lf 139648178307096) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056395) (lf 9150539918246993887276) (lf 2056395) (lf 2056395)) (node (lf 211114689232960) (lf 8707493781512778776584) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 9002749775282748817420) (lf 22541666230281)) (node (lf 32438747488267) (lf 954865386523361338) (lf 32438747488267) (lf 32438747488267)) (node (lf 954873085387358340) (lf 927843783054671900) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 136354475212896) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3514795) (lf 7231970434992514236436) (lf 96217938911367)) (node (lf 34637904994343) (lf 756691601501437968) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 7822239229252087496734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538449985582) (lf 9150512912042392404040) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10330573011789929414664) (lf 136347495456784) (lf 1062963872007028816) (lf 10330573011789929414664)) (node (lf 11289920813158002606098) (lf 954873077803057168) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728711) (lf 9372062974519473537064) (lf 1728711) (lf 1728711)) (node (lf 8121131113) (lf 122606956314666) (lf 8121131113) (lf 8121131113))) (node (node (lf 1466531) (lf 1116985077504344104) (lf 7674728343549600366652) (lf 1466531)) (node (lf 11658630518499585654812) (lf 9371873814539030609944) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1040479) (lf 837765192497971246) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 855771899257929736) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 1098966279136378888) (lf 90119)) (node (lf 95119098552453) (lf 837764099630121004) (lf 8707800054874742849596) (lf 95119098552453)) (node (lf 12685099180) (lf 9372062965723380514840) (lf 12685099180) (lf 12685099180)) (node (lf 1826975) (lf 927837185984954414) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 7010528436916257636364) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 1144016570873266234) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302198343) (lf 109955995140124) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 7600896327959819272246) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837190347636870) (lf 3342691) (lf 765702107344224292) (lf 927837190347636870)) (node (lf 34637770743847) (lf 86865713807376) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967695) (lf 7822257243650597011486) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 9150593976835685220424) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780631) (lf 878288798956634136) (lf 6936723459416915230756) (lf 10805780631)) (node (lf 1089973376620322978) (lf 139646433067024) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2023575) (lf 9150368781461153497132) (lf 2023575) (lf 2023575)) (node (lf 16712114393) (lf 116011094507580) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1597579) (lf 3424537) (lf 7674692286165279014920) (lf 1597579)) (node (lf 127005875364007) (lf 878304193596047406) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705567) (lf 92363272028188) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892581) (lf 9150593962542034059310) (lf 1892581) (lf 1892581))) (node (node (lf 2885787659) (lf 3260741) (lf 9002857861673805905932) (lf 2885787659)) (node (lf 33538124898341) (lf 1117002671837872200) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877828) (lf 139646433067036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915945) (lf 8265096208204882935862) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10035389090457605750792) (lf 3342703) (lf 882796797167697958) (lf 10035389090457605750792)) (node (lf 131403519221927) (lf 11543085072) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395977) (lf 9371873817837565493278) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906709713) (lf 950336496316022792) (lf 15906709713) (lf 15906709713))) (node (node (lf 10671579283) (lf 92369915805724) (lf 8560136017098110894116) (lf 10671579283)) (node (lf 105015642841255) (lf 86871619387416) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 9150404810258172526636) (lf 14564368537) (lf 14564368537)) (node (lf 16846250171) (lf 1004399485335765034) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 6936615359831718608908) (lf 10000343173)) (node (lf 57727112224777) (lf 13825761358) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144019321196298414) (lf 95662612267036) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7852597349) (lf 123157785346106) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 3359055) (lf 1071944681774759950) (lf 24740957921293)) (node (lf 97318390292645) (lf 1144030866671910996) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 7600833264370896437278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 7822347331036307374138) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190509573) (lf 3383707) (lf 855780696961564720) (lf 46731190509573)) (node (lf 8781505959783715651726) (lf 12214255632) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1745107) (lf 116559507521576) (lf 1745107) (lf 1745107)) (node (lf 1675405039932162148) (lf 1004392886252634124) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10551960982613777399822) (lf 136352529055772) (lf 8707709970787567370278) (lf 10551960982613777399822)) (node (lf 34638710399019) (lf 9150368770466037219352) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007643) (lf 9150485875051465343020) (lf 1007643) (lf 1007643)) (node (lf 115457101795695841518534718) (lf 5239505895649074839560) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 1044923083876270092) (lf 10134560903)) (node (lf 11342749833) (lf 107214598144054) (lf 11342749833) (lf 11342749833)) (node (lf 46734412161093) (lf 837769590141796380) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 14227767372) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 3539287) (lf 765699907515662356) (lf 17043571204103)) (node (lf 130303739076749) (lf 95660598853648) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 109961766567966) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 139646433067072) (lf 15906726061) (lf 15906726061))) (node (node (lf 3691241495) (lf 548880) (lf 1062952876890751036) (lf 3691241495)) (node (lf 11215908654132681342992) (lf 900822184887795728) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 729111) (lf 8265042157312772997160) (lf 729111) (lf 729111)) (node (lf 16712130803) (lf 1071972719187050508) (lf 16712130803) (lf 16712130803))) (node (node (lf 123156108132504) (lf 1116979577059827742) (lf 7231970450385677025328) (lf 123156108132504)) (node (lf 7010609527555859234970) (lf 900803493190172696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321749) (lf 102266258800686) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 7010402333927667777544) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 7674593206973476683784) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 954857689941966892) (lf 8781713131959281877052) (lf 8412490009117514285188)) (node (lf 35738356244511) (lf 10603446300) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622460577) (lf 1144009971319963694) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110511187370119) (lf 3244349) (lf 7010555458514021908492) (lf 110511187370119)) (node (lf 129205167038635) (lf 13086851136) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503794375) (lf 123151745286172) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 100060658925622) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 3260777) (lf 855774099891798052) (lf 9346855575561)) (node (lf 61027123585067) (lf 1144001175226662928) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125297862) (lf 86866519392286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718383) (lf 1144027563506122828) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268876937) (lf 878301993096364056) (lf 7010528450110397169700) (lf 10268876937)) (node (lf 34638307680295) (lf 1117015860944044048) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 11543248940) (lf 5973385289) (lf 5973385289)) (node (lf 8523833451) (lf 129757338665068) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1089541) (lf 3391773) (lf 7674701293364533772296) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1008913530592428078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216607263) (lf 1008898681950502940) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876131) (lf 12214337590) (lf 1876131) (lf 1876131))) (node (node (lf 10403029131) (lf 3342663) (lf 8707908114877520871436) (lf 10403029131)) (node (lf 59927477723179) (lf 116561319460940) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147973) (lf 1117015860944044060) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 9371954895824997842998) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812111379) (lf 3277173) (lf 1098969579281874982) (lf 1812111379)) (node (lf 96218744414351) (lf 94563100622864) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396576851988690042896) (lf 9150593953745941037086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 130857723298000) (lf 950362884595482632) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12550627467) (lf 100066497314844) (lf 8707718976887310499876) (lf 12550627467)) (node (lf 12282306713) (lf 6420241640352802766872) (lf 12282306713) (lf 12282306713)) (node (lf 16711885001) (lf 7600896322462261133356) (lf 16711885001) (lf 16711885001)) (node (lf 16443482301) (lf 950363986388828202) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 6936642381429482881036) (lf 11074117765)) (node (lf 11342766245) (lf 15033172003) (lf 11342766245) (lf 11342766245)) (node (lf 35738356260913) (lf 1116988373152940060) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693637) (lf 622656) (lf 7315693637) (lf 7315693637))) (node (node (lf 80999653353768227677749252) (lf 3490127) (lf 6936741461720796839950) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 1144037463741677664) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769480) (lf 9371720695450234617886) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 9150539925943575281722) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 13086752803) (lf 1062946279820984368) (lf 117108257235091)) (node (lf 35737416622125) (lf 622608) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 837761893963087912) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 1004399483322499084) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88521357582479) (lf 878296495940796446) (lf 7674638261661448142890) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 10201071640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810635) (lf 1116987273641558060) (lf 1810635) (lf 1810635)) (node (lf 1148555359906676926) (lf 6493884492663606050824) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 6272631652368769122316) (lf 13355835527)) (node (lf 15637815465) (lf 1008913531129298998) (lf 15637815465) (lf 15637815465)) (node (lf 46734412128261) (lf 927841584031383580) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 116562057658446) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863553039) (lf 3539291) (lf 855771900063236116) (lf 43433863553039)) (node (lf 8707709976289488486540) (lf 4295196688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 123155906297886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 1008922871206674496) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282175639) (lf 10939269136) (lf 936853186835775550) (lf 12282175639)) (node (lf 11879702697) (lf 109955995140112) (lf 11879702697) (lf 11879702697)) (node (lf 974871) (lf 1144006672785178664) (lf 974871) (lf 974871)) (node (lf 17114783987) (lf 116009215361044) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 1144021518340046878) (lf 8781496952580097933360) (lf 303139)) (node (lf 9224218816401005428890) (lf 7822320290746845429784) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820701) (lf 123156980039726) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 6936642379230459625480) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 7010528434717234380808) (lf 1335429)) (node (lf 30239724216359) (lf 1116987276527599660) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956087) (lf 900806791724777500) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976446263456) (lf 9150485876150976970798) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 110512261243017) (lf 3440961) (lf 8707655913298387664908) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 136352529055808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486430125394151096454) (lf 927851479636181020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004648) (lf 7822320307239519846454) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44531361898505) (lf 3195245) (lf 1062939682751217700) (lf 44531361898505)) (node (lf 61027123585039) (lf 900812289282998288) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092016033906830) (lf 7822320294045380313118) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773255855) (lf 9371954909019137376334) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14563877001) (lf 107212584878104) (lf 6936768495413189017636) (lf 14563877001)) (node (lf 12819292339) (lf 819738698689249304) (lf 12819292339) (lf 12819292339)) (node (lf 8120967257) (lf 116559775957036) (lf 8120967257) (lf 8120967257)) (node (lf 2089211) (lf 950352990869733412) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 8560226073697495678984) (lf 4630585349)) (node (lf 26940786663461) (lf 1144021519413788718) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911243935) (lf 819749693805658140) (lf 105015911243935) (lf 105015911243935)) (node (lf 1990891) (lf 123157516910646) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3457353) (lf 765699907113009166) (lf 11476787339)) (node (lf 59926672416805) (lf 139648916504652) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013061) (lf 8264898036627138740254) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835670185) (lf 7822320309438543102010) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 3408249) (lf 855777398426681386) (lf 10134659219)) (node (lf 131403384971407) (lf 1116987273641295888) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448521) (lf 783718698434543656) (lf 14027448521) (lf 14027448521)) (node (lf 130857454665904) (lf 936823494854443016) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10478020865789331144716) (lf 13086752796) (lf 6936741474914936373286) (lf 10478020865789331144716)) (node (lf 12215189656) (lf 774702703892070424) (lf 12215189656) (lf 12215189656)) (node (lf 761931) (lf 9371783753541599313964) (lf 761931) (lf 761931)) (node (lf 137455329837244) (lf 1062965521945559082) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 738678309214519308) (lf 13221798021)) (node (lf 97318121824393) (lf 16644333688) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441187619047702576) (lf 524316) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 16643981376) (lf 6778560549) (lf 6778560549))) (node (node (lf 94567463469188) (lf 3375445) (lf 7231970431693979353102) (lf 94567463469188)) (node (lf 130303739125901) (lf 774702701744422928) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167996939) (lf 783713200876404766) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 109956263641152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 116558434312338) (lf 13086457872) (lf 882803394237464626) (lf 116558434312338)) (node (lf 35737416622097) (lf 16643981328) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632852) (lf 92364077531176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205973) (lf 950363984375562252) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 105014031999119) (lf 13087522846) (lf 7231970447087142141994) (lf 105014031999119)) (node (lf 105016045559979) (lf 116558433779736) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728715) (lf 9150512896649229615148) (lf 1728715) (lf 1728715)) (node (lf 8523817025) (lf 7231754255613330292744) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1122313) (lf 3162419) (lf 7674584201973245181964) (lf 1122313)) (node (lf 1400875) (lf 107214866481210) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 102258876825628) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 123159530176596) (lf 7449927751) (lf 7449927751))) (node (node (lf 81605370723237347941498886) (lf 3440993) (lf 1071944682177413140) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 123151744991248) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028331806735) (lf 7379517371482252951582) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 1008916274136842312) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6715326495144419672198) (lf 123158389325840) (lf 1071964474192019524) (lf 6715326495144419672198)) (node (lf 63225610002451) (lf 136347495432208) (lf 63225610002451) (lf 63225610002451)) (node (lf 1777863) (lf 8265096200508301541416) (lf 1777863) (lf 1777863)) (node (lf 16577781943) (lf 116009483894820) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 92369916100648) (lf 8560145037491505184828) (lf 1351843)) (node (lf 35738222026781) (lf 1143997876692156440) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810645) (lf 7600878309163263246382) (lf 1810645) (lf 1810645)) (node (lf 3514795) (lf 792721504474628104) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 7674638242969750470664) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 11677491246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 1116979577059786780) (lf 34638576148511) (lf 34638576148511)) (node (lf 942187) (lf 9150512897748741242926) (lf 942187) (lf 942187))) (node (node (lf 900812294652502150) (lf 3547567) (lf 7674692288364302270476) (lf 900812294652502150)) (node (lf 26941055131685) (lf 954873085252239432) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 113254932774940) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757233557544) (lf 1008906378532192310) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 44533509398541) (lf 3162479) (lf 792724804620124198) (lf 44533509398541)) (node (lf 97318524510351) (lf 1008898681950502928) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523155985) (lf 927828389892030494) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960177) (lf 9372062998708729348180) (lf 16040960177) (lf 16040960177))) (node (node (lf 1946378259) (lf 1116999920173121560) (lf 9002803831672416895012) (lf 1946378259)) (node (lf 12819292311) (lf 927825091356753944) (lf 12819292311) (lf 12819292311)) (node (lf 8120901657) (lf 7379517379178834346028) (lf 8120901657) (lf 8120901657)) (node (lf 17114816755) (lf 1004406082002976804) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 8781695088973470040072) (lf 2483200005)) (node (lf 57727649128487) (lf 1335360) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551833775) (lf 819750793317302300) (lf 140200551833775) (lf 140200551833775)) (node (lf 1597603) (lf 109963645616186) (lf 1597603) (lf 1597603))) (node (node (lf 1155085) (lf 3440973) (lf 855771899660582926) (lf 1155085)) (node (lf 33538124849165) (lf 1144027565989544014) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668971721) (lf 6862963501421172195358) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960523) (lf 927843783054819386) (lf 7449960523) (lf 7449960523))) (node (node (lf 1220629) (lf 3187075) (lf 1071950180540858410) (lf 1220629)) (node (lf 131404458745999) (lf 95661806960656) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 9371729708147047514152) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 950337596096102412) (lf 7852679219) (lf 7852679219))) (node (node (lf 10478164998020038557708) (lf 113260637044764) (lf 7010609516003201613862) (lf 10478164998020038557708)) (node (lf 136351657033880) (lf 9371720692151699734552) (lf 136351657033880) (lf 136351657033880)) (node (lf 680011) (lf 900814488574951468) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 1004406082808283184) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 846764700271607820) (lf 2617319431)) (node (lf 128104447402121) (lf 837769597188259894) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 14227767324) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 123158724870216) (lf 15638241445) (lf 15638241445))) (node (node (lf 94567463469188) (lf 3539285) (lf 8781496933888400261134) (lf 94567463469188)) (node (lf 103915728511117) (lf 1116976278524854288) (lf 103915728511117) (lf 103915728511117)) (node (lf 1053955576127045770) (lf 9150368773764572102686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429720636300764741676) (lf 1144024264971190336) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1677910035) (lf 107213926793232) (lf 855787294031331388) (lf 1677910035)) (node (lf 35737416572945) (lf 1008906378532012048) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834406036) (lf 1116985074618204200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 950373879980359692) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140627843072142) (lf 900827138461597726) (lf 8781496949281563050026) (lf 8191210140627843072142)) (node (lf 138001394393259) (lf 6863008534118911098904) (lf 138001394393259) (lf 138001394393259)) (node (lf 1663131) (lf 9371900847131911159852) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 8781280757807751200776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 6494001588452941152268) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 954870335869190202) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1026930679425286276) (lf 954865381221548060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 139653010145376) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955783) (lf 3539297) (lf 7674692292762348781588) (lf 113810124955783)) (node (lf 26941189316623) (lf 774706000279355408) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 8264961087021922041886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584176538181550126) (lf 9371873840927309676616) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1261056275853262868) (lf 136352529055760) (lf 1071971071261786192) (lf 1261056275853262868)) (node (lf 11289920815357025861650) (lf 1117002666804314128) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2023635) (lf 95669054717996) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466164312) (lf 116010289201200) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 11544059948) (lf 8560172059089269456956) (lf 1351717)) (node (lf 1423172670715281452) (lf 8265096191712208519192) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778271) (lf 8264979110216524578862) (lf 778271) (lf 778271)) (node (lf 3358987) (lf 882793497022201864) (lf 3358987) (lf 3358987)))))) (node (node (node (node (node (lf 155655) (lf 3211535) (lf 6936714436824497684488) (lf 155655)) (node (lf 125905692598437) (lf 878304193461829676) (lf 8781587031169715273788) (lf 125905692598437)) (node (lf 1564735) (lf 756691601501437980) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 954858784151830574) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 7674611223571009454092) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 1144021520219095098) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302181895) (lf 5100797980) (lf 5302181895) (lf 5302181895)) (node (lf 16040911015) (lf 8264979114614571089974) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837191354310794) (lf 3178857) (lf 792723705108496420) (lf 927837191354310794)) (node (lf 25841409253391) (lf 86866519113744) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 8264979101420431556638) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 9371954905720602493000) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893321) (lf 878297595049787416) (lf 7674593222366639472676) (lf 10268893321)) (node (lf 1089971177395601554) (lf 1008919572671741968) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002143725928598) (lf 9371729710346070769708) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712016089) (lf 116011228725310) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1335443) (lf 3473689) (lf 8560136001704948105224) (lf 1335443)) (node (lf 127005875298439) (lf 95668450885678) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638307647519) (lf 92364077334556) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 9371954891426951331886) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3293509) (lf 8707718963693170966540) (lf 2885804043)) (node (lf 24741897609229) (lf 1144024269602144328) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 954876376337989660) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712016101) (lf 9150539923744552026166) (lf 16712016101) (lf 16712016101))) (node (node (lf 10035389090457605734408) (lf 3482023) (lf 936839992696242214) (lf 10035389090457605734408)) (node (lf 105015240155279) (lf 819749693805658128) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388905489) (lf 8265096195010743402526) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906709681) (lf 950352988990685192) (lf 15906709681) (lf 15906709681))) (node (node (lf 10671579275) (lf 107213926793244) (lf 8707709969688055742500) (lf 10671579275)) (node (lf 105015642742935) (lf 7822131139562495524888) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 9371765739143089799212) (lf 15101272265) (lf 15101272265)) (node (lf 16846332093) (lf 950357389318963242) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 7674485122781442850828) (lf 11074084997)) (node (lf 57727649128457) (lf 13826023502) (lf 57727649128457) (lf 57727649128457)) (node (lf 1144019321196298398) (lf 927837185984806940) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7047258181) (lf 136351925076026) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3408207) (lf 1098966279539032078) (lf 42333143965709)) (node (lf 103915728511147) (lf 1117015863829921888) (lf 103915728511147) (lf 103915728511147)) (node (lf 7969930299079227113608) (lf 7822194193255813709854) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 9150512904345811009594) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981044251920580612) (lf 3473791) (lf 882802294725836848) (lf 10182981044251920580612)) (node (lf 8781505959783715618958) (lf 12482723856) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728707) (lf 123156577386536) (lf 1728707) (lf 1728707)) (node (lf 13724918087124272316500) (lf 950350790235832332) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10551960982613777367054) (lf 139651063988252) (lf 8781496947082539794470) (lf 10551960982613777367054)) (node (lf 33539064487979) (lf 9371729699350954491928) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 9371846803936382615596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310388927) (lf 720652915320127496) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 1062937482385784844) (lf 11208302727)) (node (lf 15637749925) (lf 954863187500105782) (lf 15637749925) (lf 15637749925)) (node (lf 55530505183301) (lf 100059853537308) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443547813) (lf 15033172044) (lf 16443547813) (lf 16443547813))) (node (node (lf 43431850270727) (lf 3359067) (lf 792721505279934484) (lf 43431850270727)) (node (lf 6936768500368374268044) (lf 229392) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 10603823134) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941733) (lf 954876376337989696) (lf 1941733) (lf 1941733))) (node (node (lf 10268893331) (lf 1597456) (lf 1071960076145508412) (lf 10268893331)) (node (lf 11215908654132681310224) (lf 102259682131984) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 680007) (lf 9371846801737359360040) (lf 680007) (lf 680007)) (node (lf 17114800375) (lf 122606285078542) (lf 17114800375) (lf 17114800375))) (node (node (lf 15033704606) (lf 1116982328389730334) (lf 7674692308155511570480) (lf 15033704606)) (node (lf 9224227824150620029098) (lf 83567984508952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321741) (lf 11677466670) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 7674485120582419595272) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 8781397851398063046664) (lf 1106053)) (node (lf 1026913085091496068) (lf 954870334929666092) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823350956091) (lf 819741997224149020) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764496) (lf 900815588086579246) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110512261111943) (lf 3350935) (lf 7231916387398939181068) (lf 110512261111943)) (node (lf 129205167055019) (lf 116559171977280) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512007) (lf 136347495432220) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 954863182198341686) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 3309929) (lf 882795697656070180) (lf 26939175854093)) (node (lf 61026049810447) (lf 783718697226534928) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191291231262545068174) (lf 927828389891932190) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 1117015860944044108) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805780617) (lf 878304192119652376) (lf 7674611236765148987428) (lf 10805780617)) (node (lf 11437512784544503578646) (lf 1144037459110920208) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901717) (lf 109962706092076) (lf 8120901717) (lf 8120901717)) (node (lf 8523833403) (lf 130856850292846) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 872488965) (lf 3440925) (lf 8781505937789120135176) (lf 872488965)) (node (lf 8486322021408760414342) (lf 1116988376039227438) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015911309487) (lf 1116985074618007580) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925351) (lf 12214435894) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3375433) (lf 720657313769357326) (lf 11476770955)) (node (lf 59926403964941) (lf 123156241842252) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 1144037459110920220) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016073) (lf 900822184887844922) (lf 16712016073) (lf 16712016073))) (node (node (lf 3422724115) (lf 3309941) (lf 792727003643379754) (lf 3422724115)) (node (lf 131403384971431) (lf 927836086473162768) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396644407632502259728) (lf 9371954882630858309662) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 130857723297968) (lf 1004406080123928584) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 837756402512576650) (lf 107214597963804) (lf 8560226089090658467876) (lf 837756402512576650)) (node (lf 16711606441) (lf 94568200896536) (lf 16711606441) (lf 16711606441)) (node (lf 14564270233) (lf 7822257251347178405932) (lf 14564270233) (lf 14564270233)) (node (lf 15906611389) (lf 950367284923760682) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 7010429357724455305228) (lf 13221601413)) (node (lf 92919941079177) (lf 15033720928) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592317) (lf 1144009971319816220) (lf 4362592317) (lf 4362592317)) (node (lf 7315693605) (lf 13825065024) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000833945388945089052676) (lf 3539279) (lf 6936768483318561112078) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 1144050655733727352) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 95668115193886) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 9371900854828492554298) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 136352529055779) (lf 1071953479075741744) (lf 117108257235077)) (node (lf 26941189365777) (lf 13825064976) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 8264979106917989695528) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 950362884863918092) (lf 16443662549) (lf 16443662549))) (node (node (lf 105014166282391) (lf 783715955963707422) (lf 8560081977201117233194) (lf 105014166282391)) (node (lf 94905178124558541550600218) (lf 109961363914776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056413) (lf 1144008871808434220) (lf 2056413) (lf 2056413)) (node (lf 1148553160883421374) (lf 6567671468958578475016) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11208417415) (lf 3178801) (lf 6493992581253686394892) (lf 11208417415)) (node (lf 128104984289417) (lf 1116999922186387510) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681079912863791333380) (lf 954863182198259740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 123159127523406) (lf 7986815079) (lf 7986815079))) (node (node (lf 43432789794823) (lf 3318163) (lf 882793497827508244) (lf 43432789794823)) (node (lf 8707709974640019669132) (lf 109955994845200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 136350046027806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1117009263874179136) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 13086752784) (lf 1062953976402378814) (lf 10671546515)) (node (lf 11879686313) (lf 5100797968) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038938879508502) (lf 8265069178910537269288) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880247) (lf 122606285127700) (lf 16577880247) (lf 16577880247))) (node (node (lf 319523) (lf 783718705078321192) (lf 9002857881465015205936) (lf 319523)) (node (lf 9224227823600260169882) (lf 9150485864056349065240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241755165) (lf 136351119769646) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 7674512142180183867400) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3358995) (lf 7674611221371986198536) (lf 1597573)) (node (lf 56628540203047) (lf 1116999921515298860) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356146207) (lf 86866519113756) (lf 35738356146207) (lf 35738356146207)) (node (lf 843877) (lf 1116988373153185838) (lf 843877) (lf 843877))) (node (node (lf 756688309476966532) (lf 3473729) (lf 9002803818478277361676) (lf 756688309476966532)) (node (lf 8633913990596238000266) (lf 139651063988288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 954873077803057180) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 8265042165009354391606) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398543) (lf 3244397) (lf 1071946882005975076) (lf 44533509398543)) (node (lf 91277957943850287122137102) (lf 92364077334544) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 8265042151815214858270) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 9372062995410194464846) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7969714099905612644488) (lf 954852741401444376) (lf 7674638258362913259556) (lf 7969714099905612644488)) (node (lf 12282388647) (lf 837753097467166744) (lf 12282388647) (lf 12282388647)) (node (lf 6510288921) (lf 123156845821996) (lf 6510288921) (lf 6510288921)) (node (lf 2056435) (lf 1004396186398179364) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 8707800026287440527368) (lf 1409392645)) (node (lf 22542605918217) (lf 12483584058) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866543) (lf 837764092583575580) (lf 140200551866543) (lf 140200551866543)) (node (lf 1925315) (lf 136351656640566) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3539273) (lf 792721504877281294) (lf 13624270987)) (node (lf 33538393350157) (lf 139651063988300) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035269) (lf 6420241643651337650206) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150634525732254580904) (lf 8265042167208377647162) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403094675) (lf 3424633) (lf 882798996190953514) (lf 10403094675)) (node (lf 105015105872015) (lf 1144008871808172048) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206735) (lf 7822203205952626606120) (lf 15101206735) (lf 15101206735)) (node (lf 129757943038128) (lf 950373879711924232) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10478164980977407000588) (lf 109964249595932) (lf 6936768496512700645414) (lf 10478164980977407000588)) (node (lf 16644489384) (lf 7600833261072361553944) (lf 16644489384) (lf 16644489384)) (node (lf 1007709) (lf 1008900880973955116) (lf 1007709) (lf 1007709)) (node (lf 137454792966332) (lf 1071972721200316458) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 747685508469276684) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 16644595832) (lf 128104984289447) (lf 128104984289447)) (node (lf 1597507) (lf 13422362652) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 17046683712) (lf 15906709733) (lf 15906709733))) (node (node (lf 9463480452) (lf 3391829) (lf 7674692289463813898254) (lf 9463480452)) (node (lf 103915728511141) (lf 10200743952) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772278987) (lf 783713201681711134) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 927851479636181056) (lf 1941613) (lf 1941613))) (node (node (lf 116558232961156) (lf 89620801110032) (lf 936846589766008882) (lf 116558232961156)) (node (lf 35737416605737) (lf 17046683664) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470204565) (lf 927833887450071080) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 1004407179904008204) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191075032088930599054) (lf 837759151492251678) (lf 7674692304856976687146) (lf 8191075032088930599054)) (node (lf 105016045559963) (lf 123155503644696) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056403) (lf 9371873825534146887724) (lf 2056403) (lf 2056403)) (node (lf 8523620417) (lf 7674476113383164837896) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13745036271623) (lf 3195187) (lf 8560027917512914272268) (lf 13745036271623)) (node (lf 32438747504683) (lf 900827140340645946) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111478853765) (lf 900822184887795740) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 136353669906516) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 3473761) (lf 1098966279941685268) (lf 96217938911371)) (node (lf 26941189349391) (lf 136347495137296) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 819741998700740638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584176538450182190) (lf 1117002666804346952) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1253401) (lf 136347495194640) (lf 1098986071956291652) (lf 1253401)) (node (lf 11289668611578869858322) (lf 139646432968720) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2023641) (lf 9150593959243499175976) (lf 2023641) (lf 2023641)) (node (lf 9372063017957968363702) (lf 122606553661476) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1368227) (lf 1008898686447255592) (lf 8707718990081450033212) (lf 1368227)) (node (lf 33539064438813) (lf 7822347312344609701912) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 8264961095818015064110) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 801728703729385480) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 7674647250169005228040) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 13087653934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705591) (lf 783718697226534940) (lf 69823216705591) (lf 69823216705591)) (node (lf 876611) (lf 9371873826633658515502) (lf 876611) (lf 876611))) (node (node (lf 900812294652502148) (lf 3178821) (lf 8560136003903971360780) (lf 900812294652502148)) (node (lf 33538393350187) (lf 1008916280780783688) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535120437257) (lf 116553870311452) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 1144014369366573110) (lf 16712016103) (lf 16712016103))) (node (node (lf 44533509398537) (lf 3211631) (lf 801732003874881574) (lf 44533509398537)) (node (lf 131403519221931) (lf 1116985074618007568) (lf 131403519221931) (lf 131403519221931)) (node (lf 53331750412361) (lf 1116979577060163614) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040927441) (lf 9372063005305799114848) (lf 16040927441) (lf 16040927441))) (node (node (lf 1946378251) (lf 1144021517937393688) (lf 7010609514903689986084) (lf 1946378251)) (node (lf 16577454263) (lf 954846689523630104) (lf 16577454263) (lf 16577454263)) (node (lf 15101272277) (lf 819749695282135084) (lf 15101272277) (lf 15101272277)) (node (lf 17114816747) (lf 1062965521542905892) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 5460875833932270125068) (lf 4630683653)) (node (lf 57727112241161) (lf 548928) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551833759) (lf 837765192095219740) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 12482871354) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888523) (lf 3457357) (lf 882793497424855054) (lf 24740957888523)) (node (lf 59927477723173) (lf 1008922875703066708) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013001) (lf 774706001621647390) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960491) (lf 1008908577555447866) (lf 7449960491) (lf 7449960491))) (node (node (lf 46730922074131) (lf 3219847) (lf 1098971778305130538) (lf 46730922074131)) (node (lf 7010555477762724118670) (lf 95662612267024) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 696403) (lf 102265856147496) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 950340894631034892) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 116559171977244) (lf 7231970444888118886438) (lf 1302559)) (node (lf 16644374680) (lf 95667712540696) (lf 16644374680) (lf 16644374680)) (node (lf 679963) (lf 7600959372857044434988) (lf 679963) (lf 679963)) (node (lf 8523833455) (lf 855787288863948860) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 2617368583) (lf 3244331) (lf 855771899526365196) (lf 2617368583)) (node (lf 11879653541) (lf 878304194132918326) (lf 11879653541) (lf 11879653541)) (node (lf 1630403) (lf 15033171996) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 136352864600136) (lf 16443613413) (lf 16443613413))) (node (node (lf 11543879812) (lf 3359063) (lf 8781505941087655018510) (lf 11543879812)) (node (lf 130304007577741) (lf 1143997876691730448) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 100066161770526) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429720636300764741676) (lf 113254932774976) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080579607) (lf 107214061027344) (lf 882808891795603516) (lf 2080579607)) (node (lf 91880723694654925561987088) (lf 1116992771199516688) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002017000365523092) (lf 1144006672785080360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896951) (lf 1044951121422778380) (lf 7986896951) (lf 7986896951))) (node (node (lf 8191210140077751713934) (lf 107212987531294) (lf 8707718980185845383210) (lf 8191210140077751713934)) (node (lf 105015911276715) (lf 9371765728147973521432) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 9150593961442522431532) (lf 2056347) (lf 2056347)) (node (lf 3187075) (lf 720654014831771656) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926016521) (lf 3326259) (lf 6936723446222775697420) (lf 40134926016521)) (node (lf 90068884532267570048622626) (lf 1008913531397734458) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 1008908577555300380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 139654620758136) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198828687) (lf 3162467) (lf 8560136008302017871892) (lf 113811198828687)) (node (lf 61026184060967) (lf 783713199668314128) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 9150404802561591132190) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718443) (lf 8265096218100487585864) (lf 17114718443) (lf 17114718443))) (node (node (lf 1261056275853262856) (lf 139648916504592) (lf 1098992669026058320) (lf 1261056275853262856)) (node (lf 102816619585683) (lf 1144024264971190288) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728663) (lf 6715398563727063498796) (lf 1728663) (lf 1728663)) (node (lf 16712130805) (lf 122607358967856) (lf 16712130805) (lf 16712130805))) (node (node (lf 88255274378863047984037892) (lf 13087637548) (lf 8707746011679214305340) (lf 88255274378863047984037892)) (node (lf 1423171021246398492) (lf 9150539907251877609496) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1843423) (lf 9150422825756193669166) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 936836692550746120) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548871) (lf 3293455) (lf 8781388844198808289288) (lf 548871)) (node (lf 774711505958748292) (lf 94568939356204) (lf 8707908141265799938108) (lf 774711505958748292)) (node (lf 35738356244535) (lf 774706000279355420) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 1008901980485582894) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209030) (lf 3522875) (lf 8707628891700623392780) (lf 79791760605869320014209030)) (node (lf 96218878664843) (lf 109964249595968) (lf 96218878664843) (lf 96218878664843)) (node (lf 98531217785703672605851654) (lf 113254932676636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 9150422830154240180278) (lf 16577781927) (lf 16577781927))) (node (node (lf 927837191354310790) (lf 3211625) (lf 801730904363253796) (lf 927837191354310790)) (node (lf 61026049810471) (lf 927828389891653648) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717199) (lf 9150422816960100646942) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 9372062992111659581512) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954912905) (lf 10939990040) (lf 6494019616045590200356) (lf 88520954912905)) (node (lf 1089973376418857106) (lf 1117005965339246608) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777753) (lf 100067101294636) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 122608298491966) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597587) (lf 3522841) (lf 8707709954294892953608) (lf 1597587)) (node (lf 6715398561535624495238) (lf 107214061174830) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216672815) (lf 927833887449874460) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990885) (lf 9372062977818008420398) (lf 1990885) (lf 1990885))) (node (node (lf 80396297311661228071944203) (lf 3342661) (lf 8781505939988143390732) (lf 80396297311661228071944203)) (node (lf 59926403964965) (lf 113262784528460) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877768) (lf 1117005965339246620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241481) (lf 9371900852629469298742) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 3178869) (lf 1062940782262845478) (lf 1204243)) (node (lf 131403519221903) (lf 837764092583575568) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395921) (lf 9150539910550412492830) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906513073) (lf 950356287525617672) (lf 15906513073) (lf 15906513073))) (node (node (lf 12550660251) (lf 1335324) (lf 8781496945983028166692) (lf 12550660251)) (node (lf 135802505322663) (lf 9150296712871999160344) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 7379535393577343860780) (lf 16711950553) (lf 16711950553)) (node (lf 16443613405) (lf 950362886877184042) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 720657313635139596) (lf 13221568645)) (node (lf 10920940892388331929608) (lf 14228414548) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1144019321196232862) (lf 954858784151683100) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7047258149) (lf 139650460008506) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 3440975) (lf 6936714440123032567822) (lf 42334217707533)) (node (lf 97318390292621) (lf 1117015865977405536) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 8264916051025648255006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 9371873833230728282170) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 936845490254381104) (lf 10182981046450943836164)) (node (lf 8781505959233624260750) (lf 524304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990867) (lf 136350717116456) (lf 1990867) (lf 1990867)) (node (lf 1675403390463279188) (lf 950352989259120652) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 86441664369572064459407374) (lf 878294296917508126) (lf 8560226090190170095654) (lf 86441664369572064459407374)) (node (lf 67624059232299) (lf 100065759117336) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827037) (lf 927836086473424940) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678942) (lf 6051162634893771505672) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 1071944681640542220) (lf 13355786375)) (node (lf 128104447385737) (lf 954870335600754742) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336097181701) (lf 900819985864507420) (lf 42336097181701) (lf 42336097181701)) (node (lf 15369543845) (lf 16643981388) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 3391835) (lf 801728704534691860) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 100059182235664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 113260301500446) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 1117005965339246656) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671562903) (lf 107214597963792) (lf 1098981673909780540) (lf 10671562903)) (node (lf 11215908654132547092496) (lf 1116994970222805008) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679959) (lf 1008898681950797864) (lf 679959) (lf 679959)) (node (lf 16712130791) (lf 950352989393338382) (lf 16712130791) (lf 16712130791))) (node (node (lf 123156108132504) (lf 1116979577060089886) (lf 8560136023695180660784) (lf 123156108132504)) (node (lf 9224227824150620029082) (lf 954846689523925016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 113261375242286) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 8781289765007005958152) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 6494019600652427411464) (lf 1138821)) (node (lf 1026915284114751620) (lf 1008900885470511148) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356211759) (lf 837756396002066460) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764448) (lf 7600959373956556062766) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 110511187370117) (lf 3375425) (lf 7674638245168773726220) (lf 110511187370117)) (node (lf 6862972516324592599178) (lf 116561319460928) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15503843527) (lf 139646432968732) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 900819986133090358) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898509) (lf 3342697) (lf 936838893184614436) (lf 44531361898509)) (node (lf 61027123585063) (lf 837761893560287248) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297806) (lf 954849988058808350) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 1144050653250650188) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119307817394313) (lf 107212584779800) (lf 8560054952304818077732) (lf 119307817394313)) (node (lf 11437512780695877238806) (lf 1144050653250650128) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973385241) (lf 11543347244) (lf 5973385241) (lf 5973385241)) (node (lf 8255332411) (lf 134154579869812) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 7674728314962298044424) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1116999921649516590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911309471) (lf 1144006672784883740) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 113261912113206) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3408201) (lf 6936642382528994508814) (lf 13624254603)) (node (lf 33538393350181) (lf 123158389325900) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614601) (lf 1144050653250650140) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016041) (lf 1144016568389730362) (lf 16712016041) (lf 16712016041))) (node (node (lf 3422773267) (lf 3342709) (lf 801734202898137130) (lf 3422773267)) (node (lf 105015105904783) (lf 954857684640038928) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396644407632368042000) (lf 9372062969021915398174) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1071986469257216176) (lf 950363984107126792) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 33537051025429) (lf 107214866432028) (lf 8707908128071660404772) (lf 33537051025429)) (node (lf 16711606425) (lf 6862963498122637312024) (lf 16711606425) (lf 16711606425)) (node (lf 16711884953) (lf 8264979109117012951084) (lf 16711884953) (lf 16711884953)) (node (lf 137455329968348) (lf 950373881993625642) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 7231790286609372577804) (lf 11074183301)) (node (lf 128104447402149) (lf 15033172035) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592305) (lf 12214255644) (lf 4362592305) (lf 4362592305)) (node (lf 7852564549) (lf 14227767360) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 7010555459613533536270) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 1144050657881211000) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 6715398556030482104350) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 9371954898024021098554) (lf 16846250155) (lf 16846250155))) (node (node (lf 83572884127876) (lf 107212584452112) (lf 1098975076840013872) (lf 83572884127876)) (node (lf 35737416622121) (lf 14227767312) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632900) (lf 9371783751342576058408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114405) (lf 1004406080392364044) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282383) (lf 878297595452440606) (lf 8707655929791062081578) (lf 105014166282383)) (node (lf 94905178124557991190806554) (lf 10201169944) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810587) (lf 7822347323339725979692) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 6936606350433440595976) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 6936714439023520940044) (lf 13356032135)) (node (lf 15637749897) (lf 1144021519950659638) (lf 15637749897) (lf 15637749897)) (node (lf 97926681115941660810297348) (lf 1116992771199516700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 136353267253326) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863667727) (lf 3375457) (lf 936836693356052500) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 5100503056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 139648580960286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438324303) (lf 1144030862041055296) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546503) (lf 109964249595920) (lf 1098982773421408318) (lf 10671546503)) (node (lf 97318457409704) (lf 113254932676624) (lf 97318457409704) (lf 97318457409704)) (node (lf 1777875) (lf 9150512894450206359592) (lf 1777875) (lf 1777875)) (node (lf 17114783975) (lf 950352989795991572) (lf 17114783975) (lf 17114783975))) (node (node (lf 352291) (lf 92369916002344) (lf 8560226095687728234544) (lf 352291)) (node (lf 1548349) (lf 9371846792941266337816) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 139649654702126) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 738678308946083848) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 8781415865796572561416) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 1144008874291871788) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956079) (lf 927828389891653660) (lf 69823350956079) (lf 69823350956079)) (node (lf 942181) (lf 1144009971320061998) (lf 942181) (lf 942181))) (node (node (lf 900803497552822404) (lf 3506497) (lf 7010609501709550452748) (lf 900803497552822404)) (node (lf 8633913991695749628042) (lf 109964249628744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 40136939708425) (lf 1117002666804314140) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 9371846809433940754486) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 26939175837705) (lf 3309933) (lf 1098968479770247204) (lf 26939175837705)) (node (lf 97318524510375) (lf 927833887449874448) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523156041) (lf 9150485867354883948574) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960233) (lf 9150593983432754987092) (lf 16040960233) (lf 16040960233))) (node (node (lf 1269787) (lf 954870333587488792) (lf 8560081973902582349860) (lf 1269787)) (node (lf 16577388723) (lf 900803493189877784) (lf 16577388723) (lf 16577388723)) (node (lf 8120901705) (lf 136350985551916) (lf 8120901705) (lf 8120901705)) (node (lf 2056427) (lf 1004399484933111844) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 8781587002582412951560) (lf 2483134469)) (node (lf 57727112241189) (lf 13087752250) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551866527) (lf 1008900880973791260) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925283) (lf 139650191573046) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3375437) (lf 801728704132038670) (lf 11476885643)) (node (lf 59927477755949) (lf 1117005968225271886) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107668906181) (lf 94568603549726) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 9150485882748046737466) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3449251) (lf 1044928582776586282) (lf 12013707411)) (node (lf 131404458746023) (lf 11677319184) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206729) (lf 8264925063722461151272) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 936823495659749384) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606868) (lf 10939367452) (lf 7010555472807673069606) (lf 10478164998020038606868)) (node (lf 16644489368) (lf 8264916047727113371672) (lf 16644489368) (lf 16644489368)) (node (lf 761883) (lf 1116987273641459756) (lf 761883) (lf 761883)) (node (lf 1126034063100707004) (lf 1098994318964588586) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 1105927) (lf 3457321) (lf 765699906978791436) (lf 1105927)) (node (lf 11342766217) (lf 17046986878) (lf 11342766217) (lf 11342766217)) (node (lf 565315) (lf 622620) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 13422395464) (lf 16443580645) (lf 16443580645))) (node (node (lf 94567463469188) (lf 3424597) (lf 8560136005003482988558) (lf 94567463469188)) (node (lf 97318390243469) (lf 83567984181264) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 7822203200455068467230) (lf 13893197963) (lf 13893197963)) (node (lf 1639370194860933196) (lf 954873077803057216) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 116558434312324) (lf 107212987154448) (lf 1062947379332612146) (lf 116558434312324)) (node (lf 26941055115281) (lf 837769590141796368) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834406084) (lf 954855485616947240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117027414004498644) (lf 882782498349154316) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8191210140627843104918) (lf 878304192522305566) (lf 8560136020396645777450) (lf 8191210140627843104918)) (node (lf 103916399648939) (lf 136349643374616) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728667) (lf 8265096202707324796972) (lf 1728667) (lf 1728667)) (node (lf 8120967233) (lf 8559919828922833928200) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13745036271621) (lf 3227955) (lf 8707601870102859120652) (lf 13745036271621)) (node (lf 25841543503883) (lf 107214866579514) (lf 25841543503883) (lf 25841543503883)) (node (lf 1026937276696404162) (lf 102259682131996) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6912794663) (lf 139652204838996) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124955787) (lf 3490145) (lf 6936768486617095995412) (lf 113810124955787)) (node (lf 61026184060971) (lf 139646432673808) (lf 61026184060971) (lf 61026184060971)) (node (lf 100948774286038799349235726) (lf 7600878300367170224158) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503516619794991923246) (lf 1144024264971223112) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1261021641035644936) (lf 136350381572112) (lf 1044949473497514064) (lf 1261021641035644936)) (node (lf 11289920815357227327522) (lf 109956263641104) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1777815) (lf 9371954888128416448552) (lf 1777815) (lf 1777815)) (node (lf 2039929) (lf 116009886548010) (lf 2039929) (lf 2039929))) (node (node (lf 1400995) (lf 1008913530189774888) (lf 8781505966376422457404) (lf 1400995)) (node (lf 35738221912093) (lf 9150512885654113337368) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 9150404811357684154414) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 846764700003172360) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 7010609499510527197192) (lf 1204363)) (node (lf 100617059377319) (lf 819750800632234030) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576082975) (lf 11274616860) (lf 34638576082975) (lf 34638576082975)) (node (lf 942147) (lf 9150539919346505515054) (lf 942147) (lf 942147))) (node (node (lf 1138699) (lf 3195205) (lf 8707709956493916209164) (lf 1138699)) (node (lf 26941055131661) (lf 1117002666804314147) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 123151745384476) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 7822347328837284118582) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389073414974177288) (lf 3244399) (lf 846768000148668454) (lf 10035389073414974177288)) (node (lf 105015240155303) (lf 1144006672784883728) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523123217) (lf 7822347315643144585246) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040927409) (lf 116009886015530) (lf 16040927409) (lf 16040927409))) (node (node (lf 3959660571) (lf 89620801110044) (lf 7231970443788607258660) (lf 3959660571)) (node (lf 12282290327) (lf 1116976278524887064) (lf 12282290327) (lf 12282290327)) (node (lf 14564368585) (lf 7600878308063751618604) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 950352991003951142) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 720654015100207116) (lf 4630814725)) (node (lf 26940786647049) (lf 1597504) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551768223) (lf 95661806960668) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876069) (lf 113262180548666) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932939) (lf 3490125) (lf 936836692953399310) (lf 42333143932939)) (node (lf 59926403915789) (lf 1008922877850550356) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 7379472335485979164702) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 1116994970222952506) (lf 7181262891) (lf 7181262891))) (node (node (lf 46731190509587) (lf 3416479) (lf 801737501433020464) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 1116988373152940048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 942163) (lf 11274813480) (lf 942163) (lf 942163)) (node (lf 9224480056519836713138) (lf 87970326142988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 116561319460892) (lf 7674692302657953431590) (lf 10551960965571011592206)) (node (lf 1531963) (lf 783709902341521432) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 7822320301741961707564) (lf 1007691) (lf 1007691)) (node (lf 8523800639) (lf 1062965523153518652) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 4765048839) (lf 3260715) (lf 882793497290637324) (lf 4765048839)) (node (lf 97318121808009) (lf 107214598045750) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663171) (lf 16643981340) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 139651399532616) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3424599) (lf 738678309751390228) (lf 1171471)) (node (lf 103915460010125) (lf 86863432089616) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 102265185058846) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639370194458083372) (lf 123151745384512) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1677910023) (lf 286736) (lf 936852087324147772) (lf 1677910023)) (node (lf 11215908654132681343016) (lf 1144014369366392848) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 729159) (lf 900812289551695912) (lf 729159) (lf 729159)) (node (lf 8523800679) (lf 1062926485121818636) (lf 8523800679) (lf 8523800679))) (node (node (lf 123705863954585) (lf 954870333990141982) (lf 6936777509209513541680) (lf 123705863954585)) (node (lf 105015911211163) (lf 9150422813661565763608) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 9371954890327439704108) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 6272532570977943535624) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 6494019602851450667020) (lf 40134926082057)) (node (lf 90068884478223274941366282) (lf 1116994973108994106) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026937276495052932) (lf 1116994970222805020) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 7379535399074901999670) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 3228003) (lf 7674728321559367811092) (lf 783713206178758790)) (node (lf 61027123601455) (lf 10603446288) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912858300559) (lf 9371765731446508404766) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 9150539933640156676168) (lf 16040943823) (lf 16040943823))) (node (node (lf 1261056275853246472) (lf 139651063988240) (lf 1071986464424575084) (lf 1261056275853246472)) (node (lf 133603213631667) (lf 123151745384464) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023623) (lf 7822203208151649861676) (lf 2023623) (lf 2023623)) (node (lf 16712130793) (lf 116010423418930) (lf 16712130793) (lf 16712130793))) (node (node (lf 10773348921001831055364) (lf 819749701120606252) (lf 8781532987974186729532) (lf 10773348921001831055364)) (node (lf 1423172670715166748) (lf 9371900836136794882072) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1827023) (lf 900815587818078254) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 1062937482117349384) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p32660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a40a3814908de11c43a381290256166427384df0e72171447592d982fa1fd63fa8826a5af1d1c0a3892d8fd624b296ac1f30cc20832969c877126221723dcc1f3041a198495e92bb0f631ec42e687b8a5a3116c23f52cf80de1612966c45708e21d1c451892b924224aa961c6d906be4b2448952bba57a40e495a902f0c9e4b0c3309035040e3f542748d8f0596405495d9260840f07cc02582df040d498635c81ef014613a493052c3a57a40e495a902f0c9e115c0f98209041a0b2c16f82e10056013c80a92bb1faa40d47f681ef01461ae4274854d04fe11c442c893b11394af60f98665257a4b0c81182cb04114b2e034822aa59324f443752c785e2087480d81f305fa0bec81b8fe5016648b2962c2270452005c3168296a5874af496082cd0cca0b3c0f9820d1faa40d4029804f205e3fb427481b118ad4b0633292bf83e6082295ec66503e60824332821d03e64af495f82eb0096083295fd015257a40d435c92bb03de0b7c95a8fd5205e028c274864b24c3498413f52bda02a19940f982e120464af41df83c5203a49f4008820ca577405410e901b24a20bd495d80691fc94af61718fd505c2408c80a81ef0cca087480d81f3041a00340278fed257611441fc52bba02a087480d81f305e2494417b822b0d0a40da95cc3bf080549760f9925ca53b4a7413f5295a02a08c410e824b04ca402c92890330ce2085c94a827e92331fbc48c52b79276213295ac1f300a6199c10652b1859e4ac2959c84d0fba244436c52b184ca087439a46c5920a1b1292dc0ad01a521463f18850940f07cc1078667205e198481a821d20363f542748a0724b54abe95386b910c6240e31087ef12054ab63d490388aab1b6c2748555205d4aae14982cf0e694aa622e806b0a121a0c249526b85420adc9359014a54f1ae413e52a5872640aa362c6930eee3ff40c483b68d871b0c36285dea4d30a6410e926920354a6680a82990462087494c901aa5470d7c950c84d127621b240ec04b1faa003c10e901b03e60ad415c9023206a0f5c40e529f8cc2083a94ec8590fba2444912529b90b21f74436845106bd4a661258265201649448198671042e213c3f0885b24d349a413e8fd50d720b8c81a529784e608c410e901b03e6092c132900b24a240cc3388217109e1f8442d92691faa012c1078661206a1ae4150827ca4d3028c14f827a843b49a410e5295909e4a4e49e885aa50b09240f983172526082c311862525094a4e006800f045618b414947458e8a21cc49d892690f304b41ba47e78fce21e21fcc1b101460aa41fc827b251622223fed28b0ff9497e0f9925ea523116c029866708f54a3e26884f6a51b116c029866708f9207636382948fd71fac40e528b92762162944c21706ee4a1e427893d10e94a16115927f802e0a4a934c1f305b20b5416b82c3206a408c7ea901524fe49a4817866704ba0832941c917100323b440047ff8ffe4a0649888a0a4d30b5c7ea803905b240d4274864b08ae0b5481182c3202a49fc05186b903de0a640f9825d041a189c33290390dba244448a87dd0fc62164450828108e20efc1e2854d203a49a47f6527f81461ae40f7829903e600440158053009e40bc7f684570c9613a40d880d10ffa1ffc3ee87e310b222841408471077e0f142a6901d207249f639e8386843b09740f99275205e49e410e8208a4f70c64147421d809e3fb40258fd500560044007845703e61894313863f0cb619843329033206a40e4274854d08e2227445087dd0fc6213447e8915043a405435c82ad0db9087614982f1063a0c6c18b90371fca402c35b866b00ba07b4310821d0e760e241c2901ca4f3097493bc1f3040d49d60f980530cce082a939c91524e324c4422526f8c9a00ec100526d8da202e414a526b87ae408a934c137070d281e05983490d1a281c10786250cc20a4c199872ea4cf0bec17e8fe5206e499605992638d9a0a4a930c6db10b224ec488525f87a249761c083830022189c107525b9faa3f940868b2aa4b307bc02e83050431495e4049255928620d2816c65f0f5d041e2b68839126e237a082c105002e041a80bc73d0ead404e5a98bd700f639727f3c05b0ce208627f1c7050c793f7e7f18fdf1fce0c2480b4fdf86260c2c7ef4fe3a0263f8c186902c8c1717f430587c70bb2142a929c92511654946805901b05e64052927c5fd0a8616742c2524d8bfe48d2925c0ad24930b1c06944ab896e12ac2c24f559ea63d542c252478f461e8431e5245834a00a2266c6710435131e2668573098d155622d85550cc611fa365c6cb0d92177a34dc93f11a91a6634d86150d31490e2f58551036a490646b8937105948fe2f381b50c0e48f6415893f11e148ee26884eaa473443412e91449197414c12e90588fe71fcc46552378f320a1420083e8a46b122428852338f3e1f2a918c6010ee21e7c3e7833307d148be80c900905f2407a916c6cd052d48ae2fd859b02ba07140be9229906a250c40f5227907a23e44a343e58da2177a1f1c3e50bba0f8a912c6b90db1488e0b681a303b931f619c822e986f488c63e83f1186d488e1f983f71b5d48862fd819924311bae37186eb0c79487e0d381d6a43b024c264521b94aa294c31e52198822485e0b181c0a42b179429384eaa42702ac05785dea423013c107520f826e0e12906c1eb03f9) (ReplayFast.packedGroup 6 0x2474003827b867640dc37b84f1099a0402004d00b02560994819867103a60874928901507fe08c41438009077e0f142019022841f074c80a81f30d721af481a90370cc2083a004c1ef04fa09ec30d800300120864943837a850f074c80a81ef24d211fc1e280a320460b7c7ea420f841e0cec02582868c2f07bc42688590432000c13f4555801600d47f640078c2e155480e8007003e003c0e9821d24a2402c80a81ef025608c40f982652066083c3388627042e0e241c24617800e027c00781d3043a494480a81ef07fe07cc30b4555800e027c00781d3043a494480a81ef07fe07cc2aa8617909e1f8442d827f0d724a7c81a4555813e21cc0038555001e074c10e9251201640540f783ff025608c40f98217043249641c4838b000a3f9481580f5067640dc35e827f10b621743f087e3123a21dc37a87bb088a0efc1bd873b041e199481c4007a01604ac36281d3043a494404f8007203a11fc42e87e310ee216c3f0891d109e21643ee890510da1554805901503de0ffc09582312036085c10c925907120e2c0028fe5205603d4132833b206640dc35e86f506be1eec22283bf06f6185c3e9869288ff074c80a81ef07fe49a413f83c50d72408c1709034816321744289258800f21cc40b9023025608142aa809f0046007c00781d3043a4944805901503de0ffc11881f31e6a3ce443a8217043249641c480071fca0e041c280b501620efc3d083e90e6e1cf42ef827b067640e442e90370fc61af447f86210c9e40bc2f9847e90eb074c80a81ef03e6213c3f0885b10e921ce80586c50255205e095809f003e074c10e9251202a07bc1ff82e1206a1ae413f885b0fc2213c40b83892529205e17090350256074c10e9251201640541ff823103e60e041c283bf0e6e1cf481c86490d8a07bc10c8007255d155604f801f03a60874928900b202a07bc1ff812b03e6155450d8265206619c440b887320460b8481a86b90c8209fc94a885d07121f8c1c288ff0e6e1882439c8170aaa007c0e9821d24a240540f781f310e621d693483bf07864a941c048738256074c10e925107fe08c494d901a902f15540e9821d24a2405480e872f20460f146f181ab0fb71e641f5472f8256099410e82e10e691b163388265206515560e9821d24a20f5a1fdc7db00150f5e1ff8d7a86ef0cac03482930c5a08ba1aec2ff06bd0a1e7ea83ff043a406c7f2810d1645074e1ff812b0462087480d81f304960994805903303da19c40e983bf258e0ddc36683d705960b348118fd5050e0a5c198833320563f94225805d021a0864426893b10da0d72143c3d7059a04ac125900b050e02cc2aa43d786ee1b340e983bf0256099481983ff03e60a5400780ad140d0dde0958265043a074c1df81f306ee1cbc33086c7041e003c14a4377859e1b120e9c12b04ca087439981d3203a04ac13290330496402c33881ed07fe08c410e901b102e3f9402e82fb043221343ee888906ee0cc481588731b120f5c811844b07f521ce7f2821d20360b341428fd5021a2d121bbc377059a155240bc6cd0256099410e81f301660ccc95546c5843a04ac132872e8aab3f5410e901b1fca043417d8b36899b073c7fe437787fe087480d81f324ce35ea0e9c12b0496402c0e9838b2056099410e81f306ee133402580ad041e1894330829306621cba266cfd520660ffc5038d89009e0f4c7f69023036230c21bbd2b10255074e0e9812b04ca40cc125900b0ce207b41ff823103e60ddc43c83750c2e186c39d8fed000a40e4027821b0cca083c42682cf059a1f7481a8fd5122215520e9c12b04ca40cc125900b0ce207b4118821d203621d43f0884f03a640ac17c838b042d074e09582310496402c13290330ce221d43f0884f102e07b410e901b03a60e2410b84cd258e0bec02b842f1fca02cc07f41d3825608c4125900b04ca40cc33888750fc2213c40b88730fba244448283ff043a406c0f981d305f60bf47f2903701661b3414982cf059a40d47ea86410d2a125436f84e9252240ba0e9c12b0462092c8058265206619c443a87e1109e205c43987dd06e207b41ff81f31e6a086402b805d1fca02cc6f18a1d1af60f7c10182cf005240d432086c50272074c07f481783da0bc410b821907160174815832f1fc90ffe0958231043a406c0f9829907fe189432d86610cca40cc81a903905720a8415b8fd5202a408c0568293052a0bc41df926b07a6407481581f10e76092c805867107164a221ffc299043a406c0f983ff20460ad440b481d90e61f74493874687ff0a640f983ff0056083a1ffc299043a406c0f983ff206a0ae440b4819926224521ffc29903e60ffc40bcfd50096083a3dcc04b0e7307cc1074365a5420d92273c4570c9e153423843ff8532137c7f683ff2559137e0f9921087ff0a6410e901b053e40540f986c7041e087480d829f202a0a640f9800f00a6207414a902f203a0efc22b864f0a9a07c439d812d06f621cc3ee8817113a051c0648470825707cc0958299041204ac10e901b0cc240d415c82b71faa081c811412ba576408c95e90390f720044015804b1faa014c817804f02563fb21fec93b10e504ae2a6864f0362087480d81f31e6e3ccc09583ff07fa112c1df902b09be4b5c096901d07260e0226fc1f30e6e1cec80e8393070904ae2a6864f08ae222c3f188191142)) (q (ReplayFast.packedGroup 6 0x6d2990c7410f614c7e3a6863ca63b17ac0a0815d20694c6e3b89296a63317342e783e6a4c7180c93153178bfa4c2a98ac50302094c4e49f8884a62314f4231854ea61f010406b530d928621fa985c5a90c1d4c26387930691bb250c46e856ca60f1dac3b7863ca60b0dc41c653038bfa14dc2d2860c9133226c44c5301928a4bfe49288c8a5fb01ec0be52fb8afe132297cc14102f54bde2fe8fe4a5eb180c21b921ea4cf491c21683e707d20dfc93352f38d4a18f4978c6e10f2e1eba977c65b04114bb62c885290c0d4bae2f9855a8fbf150c3ef483f913620fa974c93711014b9e49b8822a5cb1d9c3b1863c926303142cc807b09063c840be856d103e250c46e4929926224a2971c7090a1549fe2fa81a10c0e23bc4a1815d083e49fa943d28710694b863ce879b0c794b7e2a3879b0e7d4b7618691eaa5b718043cf84370f9d4b5e2a1855aa593058c907500b912e402c0e152c78a86155a95ec8f911ed4aee0ae858f02f504de09b8380a573067c1f981b6a56306dc957cfed10413cd60cc815d1e6a0702956d22902f54aae0ae920e813b180421f870b0f99026e04d800d01394a963c9929f8be21eca80dc6a520354a6e38787110c794a563b286010e921d3c3c99294a057050429e902aa5331d9494bc6010f261f2294ac7c725131bf4381863ca50f250c477527f906a070293ec60303be3f9281ac58f0a7a40d293dc8f724d723e444b52698d8e0a4a4a0c9431281499e146863ca4c710bc0b8921ea4bf10c449752518bfa40ba908c4890995483e2fd840b0342070281cc0c500f63f1281bc8d5115f24fc45748d7926e235a81ac55302f640ce46a893f104140be2d38fe4a057154c80ec8d7126e20b40db501b8eca180434e863d0f3a1bf43e350158e921d3c31e500b91f220f27f6c93f10553f962f8860e9e7320d44a1888e9e6f06649108f35836e3cce41a8943105134f60b3921e83fb00fc0fe4a1d8b3605f250dc0ad065a498a426c083109a24ec3fb4a078d121a1c2c2492f8f3e24263b887c88fbb190c3bc869283a707d434481d2825707d409583a10b0a1a243ee412b83ea08a41da8767025523fe31b862d00ca08aa452c04901b5222e05680d49113113c1af436386c621bc49e89130db121de32c84ab0d6921164228931122a1b6243ac1f7015a0b4414a487383d60f2415392a690b71b1c05682d305292166964884281bb02b493d40d981b2003c06e48178d0a1b3493f822e8fc707e43f147f18d7a0c34052827e8fdf0c8433f82552595182e2b985750c151f8e09b927c8fc30294182827e8fbf17bc2ad47dd80de08aa1ffc0b307fd1b7635b86dc8e5f186436d46c588ae13a4238461da426036a30bd28b1081155600680fe899b07e439e838488ff23b445243ff86360a4a1fcd2b7108108060f5820087af06241de438b9a7e34f41f98c1e850f1f0437a427d8532100a13dc67b0c79087622b854d08dd085e35b86d8841f167c2c241d380de08b2095c6890b09001e095824b000d06a63f7892e824f24c44844009835606a4014400783a640540f783ff025608c410e901b1e6e402c9288265206619c40048371024e083c811827b089640ac1c980071af6361c92e83bf086610d413e8cb71b32216c0b187610fc20e34427888124b21fc441c81c4800f04ac11883ff03a64054805821d24a209948198671024e185c3ee8911000e0b8c81a86410db1001e1079023043a406c13d8ffd089640ac095823107fe074c80a900b24a209948198671024e001c0f78fd5014609fc42d87e1109e247410c925900ae3f940e78217206e1bdc2788100842f402c0958265206619c411881d3202a087492881ef07fe049c7ea80a304fe216c3f0884f24b23f9480d820f204609ec225902b0676085a13dc12b04620ffc0e99015201608749288265206619c409386170fba21b41af901a841f04ac11883ff03a64054805821d24a209948198671024e185c3ee886d203609ec107835e84f704ac11883ff03a64054805821d24a209948198671024e185c3ee890505c20b7c81a8fd50c82498434a902f092a4a42107c009041e0e4c92f420f83a6087492883ff1af640540f7812b20560cfc10792b9252d083e209870b1b31049e0e9821d24a20ffc80d81271af6083c815844f1b15049e0e990150d7a40dc35c90350c3a0024805812b04ca40cc338821d24a207bc11882e105c6408c7ea80a3042e09ec815833b1fca017492c884f10ea1f8409381370fbe155213dc12b040600248058265206619c400381d3043a494480a81ef0462406c0f983c3089649a494c83f910b60e247f687e1026e483c42786390432015c0144217a046074c10e9251203611446f24009a01604ac13290330ce2074c10e9251202a07bc118901d0012216c42e87e10fc6213c43b8217043249641c580051fca40ac13d861b0d7a0dec81b83c50676408c39783d684f7402c80e812b0462074c80a81ef043a494413290330ce2002442d87e1109e085c1c5902b24b23f9410c8057123a001c143827b0256080c0e9821d24a240540f7900b046209948198671203a002442d87e1109e086402b800703e61cbc50e902300520f146f181a90fb50a1e0e9821d24a20ffc6bd900b025608c40e9901503de08749288265206619c4004885b0fc2213c10b838b205649647f2821900ae) (ReplayFast.packedGroup 6 0x3a424184d125f24d3a590c0d906ee17c498182091b1617f40cc81bd1a622c841ad8f691b8a36f46dd9041a5c603a4062836f020a41027b4c35b00fa371c4a1883524423da4074925fa69a048c4588937101936d61bb85f1260617f46da8dc49ed3375492f8d9e9b8f01f44568809269a04940628dc6964317ec0de8d31166a2cb4594925f25c6120c592836f236e2c8408292190eb6058c0778f69020d4d761048d8b06ee34c420c85f10bfa18340cc85fb0a6a1f4c9adcb331ba6372c9acc35b01d2070c92b934ea6af0d6c074900ba016114a9aac3ef036d4d2e2fe81e10c1d4c8e24184a6a5f313dc2b0d33f1011156e2f6932286ef08240cc879906ee362c2b0934b176e05749aa88351286207c41492f90b0e163c6eb85430ea237242f6855aa6ab06642fd92210382368420c8db91bbd4be697c817b1bae04ec9a9c5a1142d4d2e6c5934b1b723d229a5c3b30ac315846ca530b8bda37222b0c3771b1616bc98587d50f3227ec4fe85611b314d2623184a2a61727ec4fe87d5252a36622b0c6010eca4cf43e3878726721c5c1e887b086ef34c4104819906ee15846ee85fb0fa6377c30092e324be36046d08415042648643ad816325b720e49748390a4d321ec3f4c00b11da1fa22b0d2690bce08241bb81990bf61e6469892db1bc2180492f8da3243210440b188351072250c49b88ef11024b8c6c1821307221d642b087c70c0e372c38485191ba54b8e3cc903aa5b71f541bb52698fae0dda81dc435265d40be3008405082a4b6c6be500d966a03146e65007964a03146ce455b8be61ecc2ad83ef027606da794c5fb0852485a6dcc60124bd36de3008db5a4be0ed21bbcdb51b6e36e430083769b7336dc3e883b524be36e2793c5fb084a485a18dc48925c5082618d8209196d32f67f6880a925f332465e85fd1a6216a43068afb06b614549818535197e330c660807d269a031445a81251027226c4094209a4d217f481781df1b16069c3cc930b085e4c940b8892f0411230e973880c841334c42f885a70bfa1da4591835b01be183428a93030a6a026c5d880d9024620244078943124a230c44a8f2706de1c84394872706421e1c3da83a90e9e0fbc0fc820908a63ca43e08d989e5340ec803823720193c9e7948f271f96177c2c280c5099e120427b8dc6a67f250c461530ba4d217f481781df076549a64e483bc976301e403e8bb082ff07dc934417782fe158c0bb5231884e4cb24e4c5f10b8717f40ef930a86371e642e18cbd198e48c44e485c30636331c65e87d5199610c41d9431b8f32170c6639231197a0c6c4e4d33d267d0c6e2e18cc7197a0c6c21a933e86370c6c1e885c3198e48c465e89c908624cfe3ea8cca939316bc4e589c908924ce63b29295266b1e1c96f901aa46348c465e532f8c024b6a2e1c31b0b864d227a4c7d51b31170e2e19343076521fe0b08213268e0e44986888e8b8721fc6c581a70c060fbc3cc8167266a3d240ee45b58b8616d40db4f49875e4cf46ef8d3116620d6c06f8da10826114c44a8925101e3d2407e8dd1269e37227a4cda1141e4cbc7a4533582ce21fc6988d8b0c0610bc2198da11b020d3c109933890ff4cd46c5887f07654bae973889290ff0fbc43f51b786b60d3c5904a178a864baa43fc1670bce34c40d386030f321f5443f933d03ba4cfc06f8b35142e03f46ea8dcd1b0b14842f385f509a24d3c404880f1286249446188f509ee157c3034a17942e369499791b690ff1f542fa8d31080a10dc2198da5267e36142298213111e225c4a188f910fe23dc59a934b0c0e4d462b1856107214d2e2938dcca6930ed43018d8b085e4d249a58ddca69f031428d8120a69b1a3c2cb807d0906147c253534b8fa624bc6ef5349885e180c3eb87d5125e37829a3c34f081e114a9a2c7d31bbd4d063eb93338faa3782994c7670d3a1e1a65ac6a50dca1cb22abc5850f0e1ab424943778fa236e218dc31b0c020ddc65e8cc70aae078c92f8cbd0f324ca465c8cbd1a62272c4e486010f3210d465a834f04261f5c66487650f8e4a5438187b104521c6c88d5329a67a48c63eb8cc88aaf272c4e486010f321f5c66487650b5e1f1c94a933286ef1e6421b81a707ce07e4918933d07761e6421b9341034e0f9c0fc92311b42362c1f4860102ce0774059837726523d22239c4730aad3d266988b3106b63d246c053419b161e6421b933d034e0f9c0fc92310fae0eec3cc8437267a069c1f381f92462368c1f4860102ce07740598377265234c4599835b1e92360a99ec6010eca1f2296dc70b0f9548c63b8923125b54ca6199923286374ca499e8de119960c6c9a0934383d2498a9a0c3b306370ebc18d51b79b7234c46c28f4986de103c8db431b9a6236e499f8167034e180c3cc8dcd1e9210cc0ee83e906362cd406c80c5211211348454f499b9a34c46d285af02ce180c6c28213166a0dbc7a4533f86b62cd299ed33d1b154bae3a892eaa36f084c8db533d8faa365299dc58f25f14ce6598836f0b5e37247a4c0d9018a3d24095907aa66f470c272907ca66b498c1d781e8a6671ec4998c7170f0d4cbe0348226a6534ca46dc87d71bbd4ca63e99328a65b084c1c8532b8a664932434c92510d14ca63e88db4a64f05040db52658e321ed2918c79f0862069c99283e924624992992c60302e2069c0ee5323818a))) (q (q (ReplayFast.packedGroup 6 0x223c4a18835128e100c84b4947818a401c90c8cc0910b2cb45928afb165648642f684d1106e3cdc49f813b11ce285c2e2853d165d220620685f907e6067c66383af1b42220490c8349107b20f493584529103331c206878d0bf211146d087612432058c41b8839107a24fc49b88f9110a22044a383cd07221f0c13982110dda0cfa61bcd31088e46dc1b7840323c12ee66c58d31041221fc47b89c91b2924be6d98daf197617e42fe85f10c1a066420c8535164e36ac9ac8da891ef22b447b840d080e410247bd36b07e6179c3ea8b350bea0d6c976927b08a522b63ea8db290ff362c1048d31115a15c42ba892f0f261f243e384050e1623dc2d285ad0b3e2ee46d78c371bba067c43f890916612ee62f387d7177236c46ec8d8307e605041a792b917572c8422948f79a6208246c588ad125e1e4c2ba85710f8e1c2438587c9080a161c47b8cc91b861674413819f07e636045d08bb500fe40bc5d58dd8976b36fc6de8cbf0bd605042fb8f34975740bc6628d7f1b9e03bc9154ba197562ed45d0834f0bee402a413c709175e369c6d68dab00fe05042418da902ee145c2318827094a226c45a4dc38e16370c61b8ddd033e21fc9ba8909198d33263c985750ae21f1c38486ed0b0e16a42d18dc11bba375c6e8868f0bee120c6e4851709a2118c27a935d094524be66485a5125d20ce44d88329b8736c43eb8dae999333249a0936d26d216746ed87d31772370c90b8dd89bb72eec6e28ddb242f01fc817c5eb0282371e0bb92af257133262d4892e915b362c1048d31115a33246cf8dc70f263f5c6d78c371bba067c598890926e621fa7ebc7d71b2d372e1f787b2999334c46c588ad041233246e588f71b4637046d78cc7176e166403f815d02fa48a49074dcba6824da46d1c5f1269533264568cc91b031e4c9b1487f976e36046d084090eb621fa664cd310412362c45693410c064db49b485f10c1a026c06c8cc91666372c5dc8de106b601e4062840d1f963f441b784390775332606c87d31776371459a900d00fe1a3c1ad8fd70e523f2a509cb3506b62cd42298895124a203c94748ad9b16082469888ad1b8e40bc5098d9f1b5e30dc0cf8b319b3e36bc663840b0bf61e4c30093750f8e1dc46d092191662485c41a4a138f2617d43eb8a15142636c46649235033e0fcc2058cc90f26497c997843b1b46486441a8b33242f250c1ad9216a5931b8431e525fa6e2360c41a834f1286485e4478452a05f27246ca82091b1622b46e393730f26242469885e70fae36c46d18d83033e0fcc9a38891127e20ac0dc8b33018a372a6e9c70d2069371e4978d9f8be24c0a497c92f26663772497c7d7268922b66c582091a62485c9ad8601115a37046d385f10c1a27240cf83f30a6a32fc5948dbd0bf6102c9ab48ada6b618046c582091a624ddc2f8860d139214d449785fb033222b46d88b331ba6372c2059358915b06642fd85150d1e165c9bc87590ee240bc4568d9f243220d44a1888f1b8e114c1f98b269b3f367c92f8b24915b0d6c5938b2d164a120c9648163106a20e44a18937115a22042538239072140be3c98411205d4de63c986010f8e1c6420187b4a6ef34c41048d8b242e36529bac5fb0e161c246c08dd1069e402e077900aa6e71e4c9b7c43f265d4d6e69882091b16485c9ad8dc30fa637129adcd310412362c9b6819f26d217f42f8860d1392145429a892f0bf6102c9ad87d3166a37541ad925f81d2497a9b6cdb10fa636ca9b4d3451bb932ee6d789c91975485e9a088f78f2623dc3eb8dc291ef1f5c9b4819f07e64dcc3b885e70bea368c20388f71992485c41a894311de4dd247bc60126de1f2c2f385f5087e4db444b88f911ee4dd69768b32a6df1c2c384936d24f64dba9b9c6010bea1f243e384050e161c249b788ef11ee250c47c8835112e4db448487d726e333246c18dd301de070a9b7c5910bce17d43eb86070a3a374a9b6c7d71b064d1c6d1536b8faa37129b4c7d71b614d9e41692e702ed4d962d786010f261d9494a87c70f0e1c5c20187b0a6c724241dd525f80fa497a91ac6010e12122429987c70f9648d428587710882135419293070d4e1cca9b0c6d50f694d7e346877a9213180c21e8908a6bb4cfc45650358c0603f491a48c98a7a15421bbc0c50371082610481bd06ee17c446490350b4e4d2a81acd311b16232410483770be217f40de9303269615d481a935f082a4d729afc7991b2e2eb46cc8d8d26ba1f1c03f8709245603bc6c8535d9b324be69718d7aa06b36d46c54f69828240d26dac7d31b2d23266c58377041223246da8f691a614a3e6e2900d207701f40924f698bfa16a42f8860d0a6a40ec59187991ed21014208933d20830ebc6d2503b8f320d6c8db903b166936d66988d8b06ee232410484190b5217c42fe860d0a6a36d45918f69833217ec7b48943106a48840e180e9075e367a7b4c8091b22363c074934e9b6b0d6c5914b219fda2242464c20903320ddc2f88d8b0b5217f43068b21119206f4698853501b236d45998de11ba6372c1ad90409b6b0ddc2d485f10bfa183410481991b162c8446485971b6923262b185fb0832070441d89251192157c28a85fb0a6a1f4c5998dd31b9603a49474b2186ee16a42f885fd0c1a4d7428a82091b160ddc2f885fb1a624c0c29a8b211666370c6e98dcb06b6) (ReplayFast.packedGroup 6 0xab4930431b8a660c6a487c5f525d907f632981fc920307dc96248fd8c82085a06ec2c701b91f860f687e08d8b192c362481783ee205a43cc1f110f123e611e8fe691db07bc95348eb83d649ba0e1c5fb0385226e0fa8c7c86f307c41bc437b83e20dea1bac1f106e908660f6821884ff07bc13f428183de0a02141c1ef050511b622b846c88df115c237447188ae11c227bc5f709ed154e29e85528a9f14f42a741c78bf6071a0dfc5fb037d07162fd81c48f8717e43e144fd8bee13f227dc5f709f513d62fb84f489f317dc27c41ff83d607fa443c89b110d204647c8810906323e4418489f927a227a421c93d108523a649e8912917b249445e480f924a203a42bc92510ad1fee49b87fa917324dc49a48a9927e22a2455c93f117122364a188aa8263250c09840a79286029a441c943110521964a188648fdb22343f648e7911a248a472c88d121d229e44688a6890f23b424348d191da2342403c8ed100d1fe647687f89037248440d4621927618821fdc93b07f5238e49d891a900724ec401462191fa1882470c9010c41171647585c491bf23a42e248ab91ca1712454c8e70b8915b6470856c902b238c2b647fb91be15b2243c8a9090d1fb645584868263205409840a78ff6029a005c7ed00151f963f2800a9b570aac35c81ef2539369e338821b83da086a6c0c163038317ec0e04d7f8b2a181e2fa86069a7b0f741488633051e007c1c34cc982ce075a663c5fb243111ce2f98472998b14cc6e94cbb8f264cba09bc1f9026d30de3008fe489cf00f427347f183de1fc21ffc1f707fd2ee60fa92ca943707dc50d4bb78cca405a5dac60124652ece0fb922c841b07cc106447788b611da23ec45b08f91cfe2a3873e8273152409c420b83e6082a116c1f5045908be0fa822e851f07dc14746118bfa1842307c5fd0c1d18362fe860c845707d4115422983ea08a2113c1f5044d15762a1855c8ab3150c2ac44db88be136a23cc45b08f111ee22d847a8a1b17fc28646138bfa184a249c45d09250a5e0fb8296852307dc148429583ee0a52149c1f70525143e2ff850e8a1717fc28545118bfe1442289c5ff0a251f3e30087ce8f8f18043e347cb8c021f2a1c3c1f9070d0e160fc8384870307e41c0438383f20e0a0edc60303b5075630181d49763180c90f41d78c06075a0ecc60303b11f2630087c88f9b18043e64baf885e4c925d0c76b25bd216e0fb885a8fdf07d43f74b3183ee49b2597c2c325092cb6301922283bb180c0ee4b2b89161612594c1bf0b8213da569c5ab142f1ab43c34a1380820252239c5430eaa11ca506c7550e9a4a22505c793121128163709306940719ec35a49478bfe12242c2492fa62620da04ec76501392286258858490331b6c40c88a0916722cc492882502ed235646a893f104205da45fc8f9117d22be241923b094a22bc45c48f782ce4bd2458d2b102ed22160ef9262910317f40ef8d3c90ff17ec0ae81c0904f17ac0a092b88b0f07cc9774571895e026a104c7970f2a18f20d7cd310412362c0d7858710fe16bc2d085ab0b4e221444087930aea15c43e387090e164cf420285e7104e067c1f988b112122e845da807f205e35fc6e78cc50a3a49fa458c87f035e16bc1d948ad926e22c22a8c53d02824ae49208550910b37046d78dd7242e2eda440c8ad0faa376a0d7c87f1b16082469881af0c021e4c3b2933d0f8e10143858709110a1ab43c387410ea2220449783b3033e0fcc484839316622e842f3859520562834505933891031d9420187930c021f1c385933d075e110444083f30f261d9430087c70e1623dc22e89fb26c922166988d8b10fe06bc3c9933d080a1d9430087c70412280c442892f033e0fcc4a389091b464dd46634a039b1618140d7887f0f261d9430087c70e121c0c99e82091a62221449783f3128e24240f184031f060e6c1c9858508ba124c00d9338928f082443f81af1a62362c44283b2925f1e4c99e8a03140a4ce41c983b2910b1e4c3b286010f8e1c2c99e888107e6100c44288f7075e110247bc1670b0a17243da871b236e3ee2442c7930eca18043e387090e061174249801b26c922065018a0526c920d631e90150ec61e1a415c45325d605f2411c6e5259106be0d78d9f101b362c7a48d94835f21fc6c582091a6220d444081af07e620346e28bbb00fe026c06c900d08063f3a406cd8b10fe34c4206880d1b4617c46c583f31a6221fc10486030c1a145404d8823080620ac5918bb1203e406421c836e90570d6c8db8ad3165210e403f901e90470fcc415835b1762114c4498895126e2494411880f024a03148038bb31b7605842cc817c90572b4c5948b2b164a166403f85ed02c240bc0be8b2f1042285c49f813b10564ae2406cdc1176e01fc8178dd7142e04ec0bb8821127e20ac98592b8835f362c43f88351a6208244408db3175e369c6d785f900fe17f42f8860d0a2a14d404d8b271b5636a406c835b0bda13440628f211f9604943908809101a203c7ed8943126e24943e087bd11ca208c44a85c502ee06bc2294881915a179c3ea8dc51776376c03f8a170276371a41acd310412362c43f88f7125e0fcc41a8ddf0bfa17c430689c90a2a332c2058a12906b34c41048d8b10fe23dc49783f3033e17e43c6840d177230dc44085fd0be2183429a83af01b21114442835b08a6)) (q (ReplayFast.packedGroup 6 0x5176a2e82a905764642a2ed087054641da6d4c2370476464a61ac023002a036a593cb27186a03146d4545b8036007498354598cc2082aa2bd3db0f61401e8038c32a8ab204c47d5453865a08a20abc58902ad5146062812498ef31dc06480c316c931de57480c718ed513e06480c316b1513615f9188a897012c93b53c9a79220daa24d359037d40b62f98755205a4b1aa23cfed0365511691e81b894b7296c52e9288a8870c74a20c6cd052150fe12f9276a427484ca0580d2a87b198495f489b8026005498341bb8d0a226a0d9c1b30b6e06eaa1dc4c304de1312a1cc5f30dca1d543d75437829e1562a1ac4f90b66181aa19c49f247550c635893cca85f0134a16c0a901a950ae4868694a8531cd4281872ca84f07d40f98270a84b013c2ae4cdd99da1d6c66e5423809e014c2ac5421845e1dbc34287cea83f1e4ca0ed2970f961bf4983438f83da07c41c753d7a7ae23c2a0dc83b25fe20e42fd80e909061fec2ddc5bb09ed50662ce85ef282f4b1c96b8051029d50562e685cf07d1504e0628525023d50460628e6489af135c01445818a22143c2c085db03b9503e3cc85dea81b1e4c3da8dcf0f65502e024804d0ab1487e379848309a2487c3e14dcf8f2628146e752458be615620ecc16d03b607640b79244a8134c1c3e653d380964f4aa03c0a902054c263e493090f95501629987090e65500e34a940191ca212a251c4630906178c25153ff834e07629fec5cf246d201644f88049f97339428c8ce682db068c0b681d68273068c09c4285850a0baa490c5890bd6149c0628607124223c42e088ab0d3613b47e58552a7f71a5404187f912193f8e1b3864d1fc621c29fcc0ad27ef010406a53f589a213e29f9c34d2111413e0628463209d4fc637487b4a73708149835389a52e1e4c3b587b327361ed2956c1410b1e066495648bb8be24f3a251d23b271222ec456877909453da62f581611ed14fbe37487b0a7db166c03d9234820f120c08353eb81de4ed69da81c6a7d303bc86652ad82c64ab46c053e3a7c64fac9f491c9057641fa9f5c29b05620abc84053e985460a9484453e3a7c6464c83682a9230d4f8e9f1906b056a46229f3c29b05660abc8ec53e585460a9c8f453e3853e0a7483753e1809e4f7e3328738a7bb0574956887e8977014496844ad897612b42c2467d8cfa19ec2c253db8cca1d5a9ecd3bb04114f5e45584eca777195c9dd53d58dd2035a9e9c66105c61ce20bdc16102f54f4623188c8a79f14d430842d385a605fa949d29310dd4f36244853309954f2e38587cca7933fb40dc53c787de1ec20abd287274d054e0ab801102a54f1629380c512414f0e2d586ad09854f0626893bf911a20a27e5c7411f954ef602580d2a77719543d8490381fa144a03ac90300ea002a9dcc6cd065a0a4a9dbc7270c194ed693f84faa767172c30653b1815a0a4a9d7c06514254eb694487c6a757117c2ef53a980fa048a9cfc42b273d4e9e2f18606a74b1c2428553a388c647e29d0c425273f039c0e2539d883e070a9cdc65d0ead4e66360863ca72f1e7c1f3471181d21c4427c428d851a0fa29cac0e9023d4e4e07481bea7234b5c96387af029a4de29c2c75b0ef506963e387c90dda10149c284fa81ef069407b81d49e530664794538f833207029c6c4930b094e2e0749232a71317a491d92190a9d4e1e44688b6a70b233441f81c2a70720a492a933f27034c4c0df537fa4aa070a9bec06b09254dee3318476a6f31b9423d53778912142a9bac199036d28163728a04a6e31344446536d809a11e29b5c04d26d3198c23e536581d2070a9b1c4831b914d860ee935b81ea03e4014489b80d2226a9acd2870c0d4d5e3c993458eca1f1a9a0c6d50f5d0dfe1bf873ea67b031485446ab8d5618f299cc66725a14cce2938606a2ef45dc8928237221d4cbe97f88f4a64b232434d88f10c0d4c4e2b484f6a61714646e45301a6c213b2979c41b03423602388c5c1037d1c3e388870f20294bbe2f892caa4f7031493d52ed887a075a96fc46109d54b36026847a9bbf377c2a952cb8b4a183a964c461027615620bec17d09494b1627692b1917a20ba953c061012d4a7621b9284a51f025c00c814ea50b1e7c3e4527fa5fe20ea93dc5ed1fda22ac0da926f8b8213aa936c4d50dfe142a474c8e9120d49ae0d381dca4c3007c0a7493d9072231c49e417d8ad205f292fd3070f8d141e365850709b5490e994923f84121eca91ac16102f948ce24184f6a46302a406d522d8b4e1832915c15d033206fa911c8ef24aa06fa90fd30109e9486645e88d8a36f167497b504183aa069c221502b8cc611ea80bc5a70c254036906885906cd402e2418fe789a213da7f2c5c109ed04e60b681389fc749c49064fcb8daa1ec27c1c7930f9537062f681411b8123863f488e09e93196423d4f358d62131a6efd03302f1377610f83449bb717bc2ce860c9bb3014c6ebc6670e71374e3848dd18f261f1a6e7ca0d0f8d372626884f49b8f179c6bf4dc380a211ea6e0c4631192236c3fa933a9b7b058499d4db18bd635fc4798dafa5ce4cea359c6b3098d36b632c847698fb12242614b298086011c2ac494380ce161249fc69d25e524f62fb8b2892771b047f149378bf63cd249ac5eb2055249632792cc924714f492149218bea48fa48dc76124610a1e33582869227) (q (ReplayFast.packedGroup 6 0x4b5aaa6c415082237d2aa5c7550dca1edaaa4c79327e11bae3da87b30e9a1baaaa3d2ff11b11596268933f111a15946e44ba9809650aa3bac6310c721dd4a8d4ad9975201f456c533980a64ce2aa2c7190f8d550e8e684769187230c0915541809e08321e7c1ef03e20f3aa9fc04f2a5554f605480feaa77089c114806d140d54e62ce87df205623d2246c0791fbd083e246820eaa6f1b1c14a4f49896a3d2227fc4ff0bbd0236246808d099154d65ff846317dd534e33282d729a554ce3319531809a4b42a97c7710f9954b63638290aa57198439c542b8cca0832215d42b084610ac6fd542b9d9e107c712525f8e12497aa02c0b30689121e243942aa4bf0c6ca0285d909aa1a9c92f524d8a664932a2fd45f0e5954a650287b48977197c25d552780ca0262a92c0e70385548e5948194aa43003400780fea453134407481bf143b49fc27b487f8816057443f92291439547e21d931aaa3b46649d091ceaa3711742a28584aa330c8c18f87cea12b42542a69048aa2f189431686b4aa2b50f495f86650f5d544e8f191ed0a9a43da038c48d00e1544620c840d19bd543e26584c50cb24b42a86c06100820262a85c7930e161f1a4dfc5ad032a024c1da49ab8a7a17a44544089937a26fc0144087935a26ac0144001810e0004044550982d2022c0ca550588664ffa5d8c43317614936386924ca94b1e4c3e493090aea40b29f2c7710ed60e12638c40d080e31c29e8c5e927a14a860fa94a498ef08ec9504b2798ee2c9a1bbc5ed06ed4e8614d93e4a6eb058c9d052358b3648d23f6c5e726e904c62a0813088b311643f6448788b2121aa3fc6012a094ebe12993aea8a71a14a29546b815a51aaa1fc045287d4bb60b892ec8637180418d41fd83d607f206ec1f701b91b1601c86c4902f0cb440b53258b12178c99248f58b3a51fa26bc5f1245911ce2cf847289231444287849109ad083e2a1820e8a0f177c05a850689df149c27788f5274d541e0d381d4a8fb1344a3e55058a8a11742d787650b09540e2ce85ef258d54060648970a9ff097c10550858bba1ed22d8c5b10b0941ce8399084a9fb1ac439654fb83f6513415e945c87bf0f7c2ef521d8b5a116c22e86b1243953ce300854508ba4d963b894f2954f108c9b24a998a2a4f0c55385190a462a62553caa70a3a2a5a9ebc5e50a3213449eb93a691eb22f447a54f9a9f21f5c3ea8acea9f32a4ca7bc7d115294e9622f845d27494f0e22d845d278551162f19445274d53d62d7854508ba1da4a79c16b0b09055e0ab81c0a9e3116ca3b54ef9756209aa76ca8b08c62a3aa6ccab5154a118c5614c7d8a6631f2a3fc5ef0ab11aae06180c519811a8e35186aa926b163c49a4fa38cf21b2431e4f9781661b34a3f4f959f2e3e8c7d482af1f293e8e14e94d89f2f3eec7cb82a31f4553ae42d834281af003400b80d6a9d30134a73c65f25a1539638387010c79538e54a8a910fa22a4aa70ceef1dd61f447764f4f854a3d3aa6fc67f0492196c105800d0455535e1478291001e535a169c0ad05a553760fc81f707d523e6369863c83db07b447c54db80ca0252a00d4010d25536614d8f9aa8b3012ca2c54d78c4a082aa6ac65b29a7012c10554d1864a0412a67c3991e9719fc1144f43a99e3d2c7a782af1e85533ea678f97056a3e6aa67c2b105763eea6bac7d51ae9533632b86b490ff068443f44a38b2e128aa65c65b04ce011410554bb84b652eaa64c8e31209531e04187f9109136ee2748dbaa98b1a1411654c3897e0262a60cc8b191a1f4464754bf8cfe08b2938c7f110ba49c447549138c96244aa5ec73b025a0de2a5dc67f00ca08b2705c6b904fd38267038e0b0fa23822a5cc685045152de03482269c07380c0748b3aa94b19fca5254b580ca08aaa59c065044d52c633f822a8103042c02c8080a44f489c3e154af8ba2171c9f854ad87f2525aa55c5911dad52a632894a78e761d0aa52c22b003a18f2a51cc2b0faa30baa50cb1116361f5458f410986560422a4fc05b29295276342822a8437016c10d549b89421a52a49c32d292552663358694a92f017418894958cea0862a49c5ff0c021b343428714a92302cc5d953a78b124e9aa47cd591aaa14646a9548d8432522e34a948991ca215258ac5191629521e3428bb8821317fc30180b300d204223ffc0b306560a4a066c03908da1ffc0665485806248321ffc06f00d21432164c6c705920ffaa41c66b0c8e500ca40c03724194a8602e92a0a8ff0ccc14952a18ce20bec1b092a104311cbe30a872ea8fb120c28e84f695532aac5548028a8f703f45d75479808250b2a3bc5a10be61d44963547589721964023847ca72b146c9ca54738caa19743c3547180d25082943c55f0ad2181c94381c0a8df42248c982bf23d151b61488297015a0bba23dc0470cb212e423d546b859a4ef2a34c2cf2879519e535899913823da455f54658be64b42a31c0130042034a8e6c65f0cc61ec2251c5230945465e8cd82bb212915562aa80d4a31f463c8eb91a30536479a8c7d197053a0abc8c75197a32e0a8c8e654618d9a4ec2848d0912346427415891e6a123518484882af20e9518615d82b5232d517e38485390e6941ce83991a1054a426a839c2a9054641ca842d1d5210a0aec8c6544da8be513484082a720dd5136156944ca8bf427c8d282a523b1) (ReplayFast.packedGroup 6 0x41540c99118a99b4384a66871f225153363bf867b0972448c39291270c9600f4a664217857a085cb1fd273040153361b787250e520a6489391250d6e138436d8915250211b42738495299a44aab18c26b04b2446a25cc4b92c6152b6a5681fea0834104224563d854e23aa492c03d225e249489e563b89d22492a2ec017001e0262a26c39d0efe09bc1da524b859e532a453d1410466447a451c017001e02523f2d44d28ba0b04155906a83d70e84a5d41938082492a060c1930982026a05ec54d03d6193c22b963b040202f400587e5114e206c27380c9028d02f605e80c11146051ab1dc54d08ae2104423884907f6206c23f8147017e139a0a2c12d028958e639d8378ac6f194401d81feac6b19fc3c083a110ed201e05287f101e6201c4305479a85e51e426256338bba07720e2c0ef02c60712b18c6590d694bf62cc92fcac5f17942938d7eac5b0184a03562b8346075246ac8d527a1570e99f92550332570a275c5ed0fbe540c09d846109d606ca943c0ef082a070c9438a1c925b04b42a6873b028a24b43a348a3914611c2492c54d0e762492b14c48b0991589e33192ccac4b006400f8102826b04d40d6562381660a5aa24c1990b26179ca245455a8aa0482b10c437034e4a145da85831f2e0772b0fd2d505d649dab0ec2131a89586e059828eac3315242a18154aa47168c0a69522ac2f1cf41c1531f8be650e498f87aea9371904338949aac2b09a40c68094abaf045c7fb5471801e040aa37d46f2bad5016148940505295086a10947102de0772b09c213062958463849356ac1f0114b06c65b0419582e02e82fb043151beb05946f055e0ac484f546fac16424c15d946eac170af415f82b32111575eb0595d720da0b04a3755d7856e575ab05d19920ee0ad48d25609a22e437c2a6910cac0f281c9c65605885a0edab01c76107211b3e3678290ac030da4a72872cabff4cfc92a9380abfb17dc2f29370abf7134428d80eb09f257e62b0934eabef17cc3c987aeaa6b54d45f955f5826a053a9bac52726b24dd2aeecdb90ee20a5c36787c6ab8b16f40e354358a425774a1a88ef2b8957ce3cf87c6abe3004400683850c5e08b2af5c3992bd557be016864109d257b624f846c91db0aac47655eb866a092c11346d18da20a4aaf4c14127b9579e0a08936abcb068420581c2ab8b07140e185632b89572e99f92552b954ea61ad93a8a86b20eca1a92ff0abe13ea388c0e924aa4cfc7f284050f9a1bb438845e38b12178a1bfc76d06fd4f462c593d0aa1316b4a844557a652155a909c54324254e462f99390a837147ca0d521f8a2e487a6e0c58f1b81377e2c78dde915f145c45755e381d2039c70d55e1882210546fb55df882a2ce2aeec5211fc9576e07785b6abb30bac96a82e4abaf0ae48374b19963201ec6b055d58a92151c1c25599ab321d0aae9c76524cf1e1c35783b29fcb4cfc92a80e9038a070c2b48fe4844710b41119266aacb039cab2469f8d4e1a7c31e53ab8a8a4eaaae8c3590241573e2a387569147206c45145e38bc6153aab6c35906b634c21a2c0df2ad9088e1118344ab9b227c48355cb81d21c46388856909f54e760d0939cab9301f425345b78f8e1f243768405286a070c2db85c10c0e4cbc27c55c78a42179430388ef24aa4cfcae153338bca4ccaae2c5b70c0d570e268938181d24e02ae0d33f11de35faa1ac83b24aa4bfc4779434a73b039c9ce55bf8dda0d02adec48f0b0956ee21281991b0156e63c99439141a4a265d09288ab6f0fd46c545538282154a012c013004a053aa0ec79328725072adac3f52aad157696b855d0b3e4a426eec0df1bb9121624288e0ab6735643e88d5cab63013c0aa55af88c62abaacac4112b2921564738854a057156481592d6ab5b013c93b53418e824d02ac5c5ad029a562aad5c1f903ea0ea2ad4c2b709d9569e3748402ab4b30dc2ba9296ab471d341bf55a18472527aacfc3f72aad4cb6241851709494b6e0b1842526593c9e0b184251e4e084c96d446788ce2382acec5cd2ae54b7e26892de925f24bc1e6559b80c200a22d9c5b3037156663108926aaaf17b406481b8a507555c0e140cf819e4a0c36d559788761f22acac4151be12a9e0d08aa6ab27030c0dc4c6b98ce145c6355591882a104461d558f80d203faaa3c4632a8e4d8aac6d40b01a9562e23a8b292816508c02a55898c161c2429a85cb0b9a142c2bf87c6a6c7145c9b144eb89a24ac4275558780b62144a4a491d913e24723e7c70b0f9d4dfe9bf888eab0b177c36584daaab71184aad538381d213449c181b8983b30741ad8ae2ab071fcc44b4fe78a323f9aac0c4832ad5551eaa3957aaaff118cabd557d9026236aab0c4d12ac155ee2c685e90a9d3866384870b1c3150c6216821f06d60d12049c093286155e63b98b2aaad703a4268956aaaef197c23b55758f2655cea8584410f9155c638685350a1d55be29a8ddaaadb1c34287556b838a49fcab055698da2136aab3c51b247555961a98120aac747e4274909aaac3146c27b538b8a4a13449c5555f8af61f1a3efc59d0fbd55762928124aab704ec47a55598b3a502ca9c46eb84121baa3e7c77108761f3aaabd2570241182e3848535279e182c30655558ee21f1a934d26906f1554e26889aa909b07b402d884caaa31fe404155298f2654a4a85554f8eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec32480bd045208aca678389073e003400b963910f621f41fe847f035221041408283007623ac14c82bf05261894a8b8495043a1d1c2a592d101b6417a141cf751ee621dcb04910d0d8a492482942818e7604b41b882812c7a42c4885830905050a068818f791eee0a0443b9131079244d205ec6490e760f143f7867f025a0bc418f8317050609fc7bc8f770c2e21dc89a854d017a0e241dc40bd9eee3de433f861710ee44d401d812d297e003400b8057017a035482b46178aee0e7c25c43c9924a13a482b82db01b109feb1e86b9054e2104945887304fe029485d4283a162442c88186b905050f1633f87770f021e143a282f1063e0c5c30a83c90712074ca5f806d0789185688b916f227a58f430b8872879304b439d861b2c710f1609686f70fce1cec30d861507920f14881461b8c92186a3f3cf8f1f2216123a2c7850f0219fc114822b073e01bc36a87450b0a1f662e385d10f5d1d1636a85c90baa1eba37bcf871f0a161236bc31307c713cc36b4145828a0f8a30ac37b06ea1cec1c48f8f1f2212e20a2c7ef0cfe04b431f86590cae19548b891812226430439d814505e20c7c18b832322da44e48bf86bd050702941e4828325a60dea0a2c54d007a04b4114822b07120194b1c8fff10f60ff423f87eb108211bc0a2807f2c6d0f8e3f7867f025a1c9486083e30d6a1c7c39492ef265645fc8bc84f30c2a533c8b687cd06261b5e3e08e1c8c2b0c7c9e5916d0f82123678a8ee90fae3c4a1f1c7ef21823e2c7c4867f0f021e148c084b907120e7c1cc9639025645b43f382f1062e0c8c42f913922fe1af405283c905050f1689e8f791eee52a425c892707120ff4b1c40dd83d603741e1c725224d03760f5963103260f0c88f80d122020dc41e283e32256195c1da83bd071205d40b583a9091a58f44759119057e0f4c06e9054891b00ec0968841108e0ff440d8379028a1cdc2a5875687c758c40f5819301a244041e2871f22521adc32683c3223e123442589190db20afc153905507c64462246c0d122020f1438f864d0786447cb1e88eb22320afc82a83e38e7604b41f183bf06f621f40d487470a96153489186592a610f8e894887501ba545c36b9120878b193409687770f0244ac39d8743124e24ac49483fd108e2524b1c837b2c7a23ac1df911905320afca2190552252037489087c1080e1f621e1c0d1220200ec38f91290e4a085c8934281857a23aa10bc64d042d0346246828121c20f0c06842818cb60a0406890e7072a57c41064281965e12341f190e3078a1fbc85680a50e4a43c438f87290d720aac87990ef05020c342798dab10c6185447386f687c712341e1c3c307c5123632d8745091a447a3a2c2d5257d123633f87ef165e1c7c24694df045208ac16b82d500ca416c85c913122ca3fdc08594cf2a5e456c18487c11681123632d8369257d0f8e1b8865b07de1d1433f8725165e1ad4246820b29aa537c00682f1063e52fc1f187fd071221e459387e720ca415c42f88ec891b1c7c59787ef0cfe0fbc1b8829905ae0da4114822b299e0e24032950907c61ff443c848d0fce06c442f903f20ae1fc4833448d891a2e523fec3c1078a44ca246cc3d15d2123461047458ffa0ed41c488790fce217c2c3829905ae0b0c16c90552232449c05186b905010f0e3c083c30e891ff61df83c1078a448488c83190586535a3a2c65b041a4ad495f800d0056012c16c94bf0e890f0e3c0865b041a4ad495f800d0056012c16182d505b20f0c3a2d12b22464154b1d912687870dc433f87ef073e0e6411581db07c60bc419187cd0e8a0f0c8ae91632262244c82d4745a2da44cc82e891322d10f0e1e08e472a2238e2068c65b01a21e0495f82d505b21ec2068c3b50cb61d1488e83932242083495a92bf0056012c891829905860b5416c90552232447c89381b109d2028c35c83c301a21ff414047458cb619fc3f78725165e0e7c1cc83950d6a44bc8a88f811efe42dc8ab84950e3e1ca418486b910ee45648aa91530f8213cc270803d0c961be448e846c83d7064cb1890e5223607ac3a2867f0cb608b4006820c8e8b196c33f87450d6a3df47bd839f10ee12b440e84c1114120767f99147228a083402590590232138c5a547458cfe3df47bd87770f021e148a784b907120e5489f92b5025a1cec8a296390c9e15343a241eba23619fc7be8f7b21ca064cb18910503d61ddc3c08785229e194425c8389072a44fc096873b2c72186e43e81a90e8512e60e9822d00da16120f5d0e5220a446c0c9963103d619fc7be8f7b07120e7c1cc839510ee450c89f91450972453c32b86b5092a12b48a3861b22961c5c8a686d78f9a4bbc33dc7c10c4f39f472a87d71cf5186e329812d00761384236889d08fe0ff448b83790c361b5a25cc653025a153439d83b9903a58e20f5d0e5007619fc7be8f7b045a0ee400c806d02ea542443b86b5228a189c31f8657070a453c496913e832758c42ba85830efe064c1d081eb032a0ee20c9c77f0b0615d4b188193032a0ef224cc49d09c211b4123c47f122e1b5a0c9d63122364384a66871f2c6219ec3bf911b0e4a449c89486b7289a448417884b9224600f432580730eb21a343948369224a532c27087c12202064c36e8d311222245412388e32502215c37c846d09ce24e428f84990ef62cca0c9c2bf054e) (ReplayFast.packedGroup 6 0x114a7bcc14111913db62f993530ea251dc3d7805126f13dae469933f26c53d963b292848aa717ac2a94ee9818a570c40493949bbf10cc9354daf802e03520dac5eb028206d26d5c4010f6533c637987c299a317b40629566984317e42f5853d033e209c3c693be90fb1d4443e4b7986ae40ea5a0c5f10c192ca65d581b8964f24b492b956496330664062851b27052b66ae1882892934e74293935892870ae4813470f8e1e4d5a49cc0c3024924b620a95248d471b2c3514929ab0613e2408c811112d249632c8786923b36bc41649138b56132a47cc6652a8123b632295ec91d7069c3cf843707d1239e8eb91c1060a435a467c21929121a4a450c4d12bf213da05fc6e9017d221e21b929890fb46dc0c487de90f70d44b094879828201fc46a4877821605e23fec40527964a143fe40ab8156035243ac41108163a1a439c01b0042040a438c1f903ee0fb2430cce308c633a242fc269032921763ad81630836165c07481a110af506c0e3481d816a040a3fec7fd103a33c42048cce903b101c2078cd0819b127c06648058c024d920b4c16912851ff620595948fd308b40c28a068fcf0ab48c347e183ea07dc1a044ff82d6059c22041d183a213fa3ecc4830bee166429e81410bd6377c0bc8741103e209446e92530eb24c8c34687868e8b14f4413883310291bfe6dc86cf28821f1a37bd3630b2217941e246dd8dba4f9c9d091c88dbb464c8d282a12311098613085868daf1bfc9bb46c58906147c07493b48d2f16bc3b281670c06077c98b85c90b9a173c2c293452552075210bc1df042d19ee2f38f368c3f073ca68461b805e190c24f854d08de573434b46158322060c2c2461385aa50fa095d53b073e04aa2e2c64d057e5202295c16703be541a25bc04302a90f8e24193ea8793281438d8dd086eb069c1ba43c5a65e181a1e1c21f06810ee62fd88c7119a1fec41f95c486f310dc94287cb0b0615ec283926a86eb10cc91b406f80de08aa0e2c43d253104a626b85f10f261d94aa292950f5d03b620784531e72071205fc79908021ed201ac40b09a217b40cc85fb111a17144548829107e221c46281b92572579490783cd26c600d405f812901da1fc43f4886086e33fb4aab428f8b4e1d943c34283907a3602140c5ef165254e213fc17104f307a40eb41eb86be21c4428949683530fccadb40b181621f820c9c7650f990516195867f177103ce2a285470ba6175447c40dd81ba2c6403f807916f1037656c8bea81a3196423e40bd89c21274236409fac62064c0f580d1013e02f406e80f304f20ed413c81450fde19fc1ca839f1f02441c85b872910ee00ec326915522a6138413f822b002e01947fa849d022611b423f92811092233c475963d03520a6489793b922b109fe18b832304fd09e60a287ef0cfe1e043c28745062e0c8c13c84b9072a441c85b827fa25e4564153927084f31b543ec40f381ba02f488e827901e60ecc1c9871f0d5a1ca480b912122521f3489287c104fd03ce13c80d122020ebc38f86ad0e52405c894912501e6447c14093452be61e6c1c1428184fe1f0489083d108860c94222838102ce58aa13fce5f1cf6148c73442798e3e44a439483bd076a0e4ca9791210f82189c10bc5a90c2503ce01d821681bb02f406883c301ba051407987251f1505167bf83952ba903ce3c2867f09720e54392915681bb1fbc33f87252226455c7c48f8b218200ec1ca8617297608a4a5f872910ee3ffc17883170646006402b917922e244e48bf84cd093a044c32980a509e646040798805043902f606890df21ce43841ca80bd0289027eb18819303d6034404f90df21c203740a2c72521e103763f790ad1ed63db433f86170c9a0374115806500de3fa42c280310f0a1ca443b90ef21da127408984e108da4a0446781a90e3e43ca06ec0bd073243ac3268f6b1eda19fc30b82f1062e0c8c87190f3054e21cc42e88631252246406e87770f02529c87a40dd9ed63db4394887721de43b427086dc817b1fbc856867f297608a4a5f8fe905e20c5c191805721c643cc39482a721de044c2798806813f58c40c981eb01a2037433f8145078a027c32b86b5017a52fca8483ba817b0f1433f86570d6a4bbc38f87ef26561ca41c483990f9a02f413c82f104fe42c48859115221e1f04279848c84ff09fc899867b227509e6115805700ca0a0c0178281051e0dc413c90b322660c4c89d4279825a07c4b1e884107fa0dd41bc82790c3e0fea1b8d0b122160c24881428f851e09fc858910b07c64452147d0b322660f8c89d42839fde3fc47ef827e817b0f1433f86570e3e0e643e687ef0d6a4cac39483170456019405e8ff920023ff436b8fdc817b19fc115806f002e0e643e6839f0712195c35a932b092a0a0405e84b705061bdc7b286d71f190a0e1cf867f0cae1ad410795cf2c690a068b590bf22f60c4c3e08dee817b1f3405e916922e61b5c85e40bd805e192c270846d2502233c05e90b1222a044c0d4c4f30a5502f623f8849113a0ff409688eb06ea0a641df828e813f05141e287ef0cfe04b40f880bd1f1e445c8628f910c2e21dc01d864d22ea115c394917d09c206a48018059093a11b444e847f07fa0fec424809f014a23ac89e8299062e0a3c11483bf071221e20d4c67f297601941cc822b05e20c5c30a40bd828a0f143f7867f025a)) (q (ReplayFast.packedGroup 6 0x9de37995fa827b1014118813d0eee0eb41d8827709ae35ec28a8347175a361c0b08d9f0a6a36345918d8f1b221664241807b25fa134440f8825261a4cfc92996031b9213dc99684a70cea017423288ce87f7169c6d1434793fa27ec6cc84350e1e100c9524277827a35ec6ca8d8b0faa062c6cc421d8a3a4e9a0c5c70b26ad04f66bd813d030b365c6c587d71b2905a62ba934a827b362c6da813d2c0a0edc21c843b1bc22eec6658db310fe367c6e2807b166904f62f89317031236642f885a90f2610d420192a50f6a19742f886e11b3e542c3b5889b20561d5a060c3d10705027e32c92cc80c70c8ca4e402f80c600bc15682a1055642cc36a8299013e40ec8ae8fff2281027e1a3809f20be232c93a409f8f72081c3339238810b19ac34a8905256e0c1c0f64063805e0ab415090b3053208740428063013e030482c90bd2291030612e8261040e418a04fc0330c961ae488291110e5212648874063810a087401782ad054242cc14c813d1ee63dd488290531fde4444134804100c603041b7821b013e026c04c8065030a05a204fc6ad0316027a042c21d005e0ab415090b30532021424a849f04ee04f609e820724ee01147e2413d84ba04f213bd10520a63fbc13487a4810b087401782ad054242cc0428277220a081c82c4277810a087413b8207005e0874042827707f60bc432582ad0d721b5414c90ad24ee184c834804f1f8a411c01e889d256e238c0f69055063e0c8c82e828720cd0fee14c836e86e70e64a5c4277a16600bc156900120a507be1c48384810b00bc8598085006607bc13b82691fdd09de12e81ef8542441409ec2631fe5021601782a121660214338837304ba42cc042867103dd021601782a1216604f4042827706e74414125911a84ef0974859813d010a07be1289100827b08c409e802f055a42cc14c925903de09dc124834781b2414a13bc0d920a907be01782a1193904f6325948a810b08c40428347005e0ab415090b3053204f41b98299220a416485a804524610216118802f055a1ae415081ef21660a6413b8305060e021409e8c9d06e7097c82990b104370104918413d85323fbc7e28fdd0263012c91840858c96115c02d84df120a241c48692b70c420fec44f87f9043614fc05e88ed08de0214041816106e61d7426e858f027a0484404880f267e04c427c85b9090e15b226fc64b0d29087601782a1055642cc36a903b2282097410e43478ce2127c325948b03d9087636a90b320761eb4025829924ed00be85986d50532440c01787ad2262012c15b9279225900be26f91350c960d1c85991030daa0a64856864904c609741328ff11ffa44dc0178ff9043a42ea324d13d0c96125493b8207257e0034027804520ae188c32d90e31fe213a489b803d113a0ff489e8d41047a44641168389072a52f4897421d920e438c0258648807b00f410e44dfa166440c02982991bad0d1e859910309be09741a34649913e22921a3c4df2166440c14c834704c244da1a3c3471fe242cc881829924ea44d424f944b20ae13a472b44dfa166440c36a82991ffa3fe40259277053242cc88186d51ffa3fe402593df227a19241a38ff1218a137c32d8667226e44d486088a58066127c237854b02aa007c45250c5a166440c1a38ff121c600bc9489134805f0a6485991030daa3ff47fc804b27be44f4324802f218311fc48690baa17b196c3dc50bb8462092c1329119226e19c424f8694805f00bc14c90b322061b547fe8ff900964f7c89e8649043a127c1329136868f42cc88182630532011493b41858e3e0d1a031c063030a025204fc71f0962027c2c28211068f51341a350b7846e19c402e948c8f4b0104a2e80d28c3b1e943d5861ca1670a9c15f900120ad42b614c92c10cca1ee4856825d1ff942b612e8ff88f5b1eb482d90570556419281dd10322260aac88450178ce2233a0c5c26903160ef2801c04529fd1a4632187790d212e66271811916ed2b5e56b9103057644c256bc2a9054a4422568cad7018e03245684ad795ae030c5cc4fe99fd2030c0638ca09fff097493a47ad8f5a44e415491628f5b0b0415691308c370a647ff9001193a405c81d86612006137c02980450c360a7c87191351fe2045c3d4913d0a9a1eb45a74fe99702032457a461ba002327480b8fff0c361ea4834461ba002327481d9017200601147e2805320be0a647ff866109be411c2a6943d04623fa45a7811d20c21c64391906720c619ac3bc861a9fd31d043d6c7ad1fd140ee81d90570536414a81dc2b1053e440a80bd017056a0a7c8985017a0b60a7482b5003853254ac7ff4c9da0023ffc8969059193a0aa43d69140993b41641529105055245043d482990cc2137c872952b229e3fa402991450a9a2d3c06180c71939400614c80d89fff0a647fe80d91ff13ff67fe82b9055a44b27fed139053e452a7fcd05920ca0a8482b45b381d2066406183590242202440595ff1fda16ca7fad2eb08a535d6190958e80ef35d46bc407580ee01d27b5cf6b27a13fa602994249fbf4bb42ee89089f2307a40f2816724d53e3e20892ac9f1b17ac0a0840b07e624da7c5c07b0a3e047a7c4c40b107a4bca42bc1630ec210a442b44fb8906147c27d4f8781524f527c2c76526693e063ea87d31cf13dfe3e88e529efb10cc4404939869a24e27bdc3f70696) (ReplayFast.packedGroup 6 0x294279fc5f709a217b41bb80c501aa20a479f888ca0cf2664858814f1302253c4c98991132e0fcc0cf837708c62a6641788bd19a129260ef925093bf055c52289e108b642c44ee89db12ae26842f680c507e6067c0dc882f117a3344231898ba8ee277a0abca4913160efc0ab85af0a8a11743ea89eb0eca2014aba41579492262c20581a10faa2a640ab90631585055e0ab815902c651fc1d78a6ea0c711742a285af100a1d941df95749317129c52489830342102c522845b153251dc3ea8997133a16240ab87650f264a640b195db131610ec4c24a498faa2964253845b13522604a3b8a9907e6067c4cb93a711e23fb44c98377129d26a60b3947e894f291425390bb0c0626a40ac856302c2419c5248a6b207e418c2d58abf153a17acad785509493129c52290bb1352058483381590faa29244138fed11e22a649d34a498c062b0c3b2951b0b42282c53349a9935253c452450bd9fda567a833c9c10faa419c4e249a995f626a285dc175029e169c81f90b1104a42cc85aca9b08de2982859d0b502c242ca85aca6712ce248c53150b3833e0fcc00a80270046007457d8b4f15520ddc95792fc904b00540138023003a021c0448953137226d40b0858f25fa01ec231882524a64cb2858c5372785129e85883bf094e42cc2fe85f1035a1e4c5618f8d138942ce85990851f1a2702859d2ab24aa23bc85990691532371a859c1a10816057454c81568933146424c44a7948a42c422d89eb0f2651dc30089df077e26840d688270be23fb44f089dd11e2129a858c1750faa42c41fd89e0a16305d41fd87d51382332c84250ad8bee116c54b947709a226ac54d4ac388b651dc561508588b651dc55f506988b600540138023003a51dc0445067802a009c011801d038a021a0a7c45b002a009c0a788f4a0bb1e6482e50638b421da4a8d505f86a6114a82ec603034e4eaa82bc793035941562fe85a72a35414e133960ea07f1da481dc60302e2546a7ffc5d50ba216127fec6b70c9a1b6493994849ff31b1c3ff4ff59e0e1d7478a4ff3a8aa181a7f8c5cf21093dd63cc8f749fdf38942048ece8df73f745c746f98df2186437d4fdd9a5e3c3c4618f149faf4f643da4f75a6321ed27b9c0c901862e0a79cc32117713ba6321849f00793786131942a9baf172c2894dd582aa0034a384dc98192031c5714db58906118c268932d26ba13da491c19f0b32118c062814112451dbea78876e9b671ba49904d9d8d5e1cb26cdc7b11b2f1ba409e476f8b421dba6c9d0050472460a6c8c94525fe4d8a6c7c199164d36362a98f790c9e56626c4c0df175d361e28d8ee89afb22dc2764bb182ce2ec26bdc8c9243233426a0c58b01d2215a2ded41b0ff616f49c94ad983322b642ad4ccb88321e92661c4150f49330621e952e997f031481f4cb9a8464f7a65bc5ed018a06649e48cc68e1f05843874c9d839e0412619d2cf2c0d301e00980252a711fb60138015029e54e20e0c1990fda3ccc0e04bbba47a0dda1f2c3e507d92cd64099412964b010c9474b238bca4dd257dc91d104d2806466883f2bc927fe062928293fb160c97187932c42069c21b926b0f960fb4384962527c927ee7fa92fc920f114c79c922091db3fb41bb48e3a36a433418291c89103118c457413d827a06bc618480d82c24bf23d2c1990b1e57a23b7d4770ea217cc8e692428c1708a4a5c876f1ba106b60118027035a4eaa218d43d25821ec21cdd37f08a504f609e839b075a362c98d8d970fa636621cec5eb2bcd0e6e40683b11b1636d409e839b101a23b44408d8b0b5217c430685150c163664218839d0f4a4b8c6be4431980e10c497c439d87de362c208839c8d8b066436248c38bda2c621cecbb50dda16a42f8860d25c6367c29a839d1af5182e1cd880d0b5217c4306813d11da22046c583b11186238c665841102c6367c29a860a91db366409e839b101a100c471c5a90be21e4c30692650f95230e50089ff1b4a17c44529388901b0edc09e839b101a4a646cc480d918620323ecc07b0fb1230e5d68d87186205843cc8d9f1b1e36346e08f6d1b2520366c584031b0e30c46c4841307e6363c06c8b23018a425a305cb351b8a3734ac08dd488df36f4957882687373654406813d25323f5c6c5418583c246da09ec18508de0e6c1db85a91b1604f417885f1139218342248515186232dc5918d9f0c160d4c0738d8d1b1e1d746c847a5986632e45928199200e2c9a324c597283510c62f8860d0a2a2bec6cf860b06a632fc66087a519850e766c8864901da0d4c591439b830a362c237813d07560e4c1cd839d1b2e1f4c5d685fd1b1610c42ce924f2a3612046ed85151186367cab78dc51baa2cd46e688cb86a601ec07584d10246158427b48c39ba2376c28085ef26061a0c249801b2b7110c66c98d8b1b3210c421e8d89196e3e34618418588de0612452c5f32819227e29b8dda8f5b0d4c3d2c0eb0ebb120c450470f80f64bf41a980eb118519265928d9d1b360d4c9b18613ab06114a2e6c35301d622822dcc60b0e1215b62e6934488df0ec45d6846f0279137e44c8452894f14646e344998bca181a237c9fd13f611bc6cc93570eca1bb424c8d95252a1c245698d8f1b2236342f285192b824d8a24cc9fb13fa04a2243c19907c511be6c587d51b2a135c29a8b231b1e3644618834786a6))) (q (q (ReplayFast.packedGroup 6 0x4e9c47788f124aa3fb44a981992442567c943896712b6257421693fd017d173603a8969110e25fc3ea896c815703a405544a780ea2a0452284a70c6a1732304c60920b918d64bd899b13860054011801d0e222ac406a8aa3012e031428d807b1faa3f14304905d03c1173603a8a810b9a27a431a80df148a25ec0758a2f2a0a129c0f446358b9a27a44bd84a713362b1c522852100ea2a04011801d0c6a040c82e837513862ac42f98a151b8e03146c28ac111e205049eb8fed056e06ca31ac075150217344f484a7148a1fb40f486348fdb2b1c4e184a7133629144bd85211b8e23bc99f86ed27ea2ac231ad50527fe430c51784370de62b3a2e6c97b094e266c5638a450a4203a40ae89c30332488c6e344a7948a008c00e85cd020218d44f481e5094d18d652285cd13d2007401181010c6a129e4e1897b002a008c2538ab08c6b25ec2e689e9148a03a400e8023020201d454080151526270c55880d50bda2c64062851b07ee411450a8609017d173603a8a81004600742e68ac703be14ac5d881028b9b01d45408167034e008c00e85cd159e10dc0ee92e3020517363ea8a92894f035425345a58bce4c9a044c015003a025c22d8027004646dc0a885a5136a02244a9846300f63fea2d2c5a5169e40e454d45a588b60504876904708c603144b7459f8dd21cb20abd1d523960abc8c640ab81d6273a03ac15700ea02ac3eb86350b9a167c6cf819f07e629ac4cc8407243a27dc4b9835b08a622447f68377155d167e2cf81750b4a11946cf8abe8b4b2bec0b08d9f14d5167e2d685a50b3e1f5c31a8a6b133211bc55f45cd8b9a1f5c31a8d9f0fda1dc430089991296167c55f8f8d141627824a5c59b033e116ca8d903b02b2278457d840b27ba2afc09d92448e23116c00a845d003a169438885371afd1fb66cf868f8fa62b2a31acd9f138117362a2845d0b5a20143e987d71b3e2b2a0abc1570c6a18e431886292435119622d8015004e17cca1b40758156055c522868f129601d44e185cd0bfa0efc2f8879308ca06b448489810fda2092458c9c30b9b1f4c4e2445588c6154203ac07508aa145c24185fd077e17c43c98465035a282c9b987ed2166253c2e6898488ab17f41df85f10f2611940d6899314161fb4859407594da01d465f8a970bda067c1f9845b06ee2c6441788bd0fa633444f594d911ea167409d80e124fa2672070c07b116101d600a802301aa067c1f984830bee116c22a801d129a2ac44bd8acf09a2145c2f680c506ee2c643c6882913d23cfc99f888d0aca077c27b853f0a823d7c7ab86f10dde025c4cd80e10c9601d47904cbf8fa62ad2536c6d5033e0fcc374813d154a29b45584aa589a2145c2f6955701924b1254bc7d312fd29b63e98e6892971a3c0558157148a2a8c4a587d31549252e4da896f07e62a5c2f68b1913b627244c889b514161fb485a468f8156055c522868f12961f5c3e98a9d15964dcc4e08a2b09061f5c4b9851f06a603ac4508aae93e3168c922494b958e2a8c2c8851d13860fcc0cf85e70c0e23c47f681b9156203144bd468f8156055c522868f01561f5c528468f958e27a455194f90b22068428e8ab109a2179424c928711de28bc92a951f198e29b2055c157148a116c00a86310c52007454980ab13e225b465f894b150e026435a868f00fa4d3481888b5115a1fd44798fc31522418c4874fc388b653b48db88f503be04ec0bb898e929732fc05581571f862a444a583b49f87116c00a845d003a169429b82171aff02542624cbf93b206844b681571526291465f8a910b26571c5454cbf815627c44b68a4513662a2c6c3807d1b3e2a1a055c0ab12d9252e50594f88ab717c482b446791ea4f84a8144658c0217c43c989c9035902ae0ab8a4501562a54a7189b3033e1e343888a87090626cc4a585f708b6115400a802315160354268851b018a17b465f88f50276156c414933f0aca223427b86f10dde14fc2a08f5701cb0384072846508cd32fe54585ed09a217dc54794ed0a7a4e1c668471188b6117465f40ab877e1c440558a90997f169429b943a81572a2c6cf8a870c02117c3c985450be2177c5228015004600744d981ad015603144e49373131e025c513810300f603ac7e1471182ae2a4c52285210b26418c65f921d150e181c4779255267e1c4452f92f313b24dcc51380eb28fa2a2a65fd063148a148422d845d131e35fc65f88ef00e601ec99f8a870d6213242ba8a8b09a21e4ca8587c7144e1bb407584f8a0c7179c4d94cbf931e29142908157152635fc47788f325ce48d452f87118ee22914011801d0e22547c4ec8103155310f448481712c65292619c810293bf23bc24c498b827a1f96a7d87e482af055c51f4989a6b24e3a42bc45b1315129e0748cbe82af129c4c4885702ae17f452489df148a116c00a802700460074a7a9477010e299c4b383f30bd62c645314857948a29244ef81570bfa06841df845b002a009c011801d20c651dc2f881ad0f2625c407490b115522ad454b858b10ad418e2fe81a1077e331c83187890be206b2831d0b109a206842fb8837107626ac85692ff20d24e2c1f985ed169e116c47a813b1e6e254a0abca4913be055c2538a451332419c85d9063159542ee842878d09a206842fb89ab106e331c1d78a6aa0cf055c5574a4982ae129c52290671492) (ReplayFast.packedGroup 6 0x254e2d19390929f1db4ad1494d8be24fc24a5c5ef2ab122162f9954a90af0634138483f9e660dda3fec5e713111bde1fb95928383058c0e0468f97b20504630437f8f420dfa312d46f05de04f2304c04124b50d76227835c85a30b4406c406380ca018a19cc339290d1736326920c814b0bd40528e0a89eb0acc09e447188e213d48ca823b235913d611b823323dd11c68e391b9048246121ecc625001e0a521ebc64d2909091e325824708e1040619994908157299453387d50fae3a9c752929526ae1d9474c86ed0e122b4c74f85190dee3a4a044c0ef082a070a043c3530a3627fa03ac087136604040438075015602245228a911516164c2688519093223bc99f83d701de289c97194f687af4c4ca244101815601d40438a45136624c409e8d9f0d1e25b454580e909a217b44a795c31632202445b95a9269d021e03a8799015606f40448777148a116c31c80230c5200742e685f10c12367c0cb80870202184428a8931027a0fdc388897112de1344acf8aa5090620a436a9255267e1ed43d7922109ea13dc1ec89670dda03bc3ab895d11ea50c41eb802e8d1f030ca8046118be218445a085a903c1021e6cf89b9136a254c28b84830c12065c00a802700460074074938b245223340b1883f010e070c6dc84191389173604485cd0fae1a3a2e6c075015602246dc92e30fae27045358a2b2a9a06643ad8cc71e4e20dc92a89f70d36223c7bd8a1108021ba4aa487b10be62abc3a08abf28ce55fc90e8a9c8ab715d46e84075815606f4044807514e6173453e85fd0fa6156c54245cd80ea29cc3eb8088815701d43fe8a730b9a01d43fe80ab14fa02244e98857135e2634301845f0a8a17c40a78793121229ec2ef8a5d0bd605040cb8dbd1ed220843a08fed26aa4a9242bc7d315091ff60558a51129a274a3bac015003a025c01180d5131e2a2c4d9896d20722a1a362c583253917364e9860301121ddc0b385cd0d8a1ff42d488850ee91ff636280ab01121a3c54846c593a617340b38023003a10dc9359373020517364e980ab00ea29f42d481df186e01d454280890fa629ca055c0ab13a5129e3ad816111b9121e2f9905c82b33e449ff40ab81121ddc03a8023003a1f5c53994f9034e4dcc21b929d0b06040c0ee40898b9a056425380ab13422774858801500460354243898303c20222243d0b113ba255c0628015004603541d8895713b6116c00a801d138e026403e8fd308c6215a0acc4a70156291424387fd12962a543b28f652be6415420286ed216205644d98a870d8a25b24a7c51b0a2e25ba4a5c0ab0be2121c05584a70b4e183428a894f151e1ff42fe85cd148a25b4074860907f6065ca7a8a5f02c6252c545494fa9e2129a4a5c4d10bee06fc41b883b13564bfc3de93f48ffb121c03a8a72890f129c05584870b9a17f4a7a83fa8c1317f422f85450be2503a243c4a70156173403a8a450c1229748588a6314c2145c4a58a6f0eca1ff4af992e320aa1bb45108159090e26b24a5ca63216229844b3841901d24e2c466883f135a20960cc81c28c1302ac2538075148a058c2088609216229dc53a958112d1182605584a7148a182491088371fda066441289712b3e04f4498c5f1017d209626b85f1017e145409e871187ee16ca304c411015617f42538a4508be15142f887990bbe254c0cb8d8110764bfc85889b9271626d2214c4290ec2489c79440ab815629422e6c0ab14a2129c03a8a45002a009c2d3903f1296077c0a78151129e173430485a7207e01d452280150046007485880d5104a2964443809d14f61c440818a23028203ac81e4609933a221c4c645cd8b4e40fc0ef894f029e116c00a80230b9a26344c08997216203544c989910a3603142318609215117360a785a7207e17342d3903f129e0054013814f02a2116c011893114ce42c40a080d514c6413c53049318b4e40fc4a781610ec2053c2fb80150046007485880d5012e256c55589311535256e0b087610bee14f42c7933b103e2374241894d14e9253e0a78967169e253c4a9897102c242c46e0896e929b17c482e494ba4a2129a388c9af018a29da2e6d0b11049167e06f9430823f16449b1933f13bd02ae2538711003a008c08085cd0c0a01d4522845b08ba252c29c85ab0d5a1324039811f01d202ac4eb885713ba148400a802301aa268406293a727ae23ec36a881328a20d2414289cb06b22762142c4010509047e290859f13ba215c2f285891342181c06288fb1026047a2cfc45b28ee14844ad93a7129a23bc47d89b92b96204c376811f0246030c1a4859f1411256e8348d87155525366c38521274e23bc47d95cb10261bb49ca8123018e0d242cf89a4929714849e1894b01d242fc30281e49297116c00a802313ba215c4ed846301aa4cf44d04711894e1c4452285cd0a42181422d845d12962a2c2f29477151e26cc2c480c50c0e23c447d88ab10263344a768a870b561ab42648073023e037c0758a2708663e44a82494b894e1c4422d94770b9a252c522852108ba1f545618ab5138a4e9c47888fb1156204c66894d90b561ab4264807328a20d4c1ac8a3306ea28624a5c8870e23173403a8a4514ee1c4404e935714e6288c37689af0fdb0d4cafd471180ea2a143ea8a728c6b16ac26445cd92e2291403a896912da17344ab85190bca134422d9477169e)) (q (ReplayFast.packedGroup 6 0x44c02c85790ba614340018fa1019609ac00080310ca22c5c58d88490a3a554205ecf250196000c7d087ef1f3e08d4018865110824adc2bd884908fe03447d785d50ba6151c2a285430af21c9438f8fb30a161b4c05e88730d3e36b47d640d180063e8439480cb80063e8479280311f62191c12186511092212c3fc88e501a2032c25b807b1e8e02047b386630cd219c417f8f9e81973ec479280310486194442588e50c8e032c7d7815f1001032e0688f250062090c328884b11ca191c0018fa1018204640898f471ece0b747d9949b01950bfe1288f3882bf000c3908fa081a33c9401882430ca2212c47288490ff2191c0018fa101a23ebc0af87211f69057e79280310c8e090c328884b11ca19ac33140d18942020c02c805b1ece032e7cf82511e7219a434a40039e4a00c40608299047e1944420884b10864adc472886f00063ebc08e80cb1f6a14bc1b08f9f05e20bfc7d5894f1f62191c250949881973c940018faf023a00c411f8651108621bc42588e5109223443fc80c105323c7c29d80cb1f6212840af86990fae0d9a065cf2500063ebc08e8031047e194442487f90a8619e406589af03ea004c7cf805b0106125424e80d11f59032e79280031f5e00c411f8651109211fc1a480c103f6150c2bc856f1f660ba405e8fad0cb20134a87847c80073c941a4800301963ec438e8f250692000c0658fb11f6a19b408883351ecd000e7928031047e194442487f9069203040fd89a51ece000c17484bb0e320cd2001cf25047e00c432888490ff226947b380031f621c7419acfb11e4a0cd47da4003847e00c432888490ff226947b3884b11ca191c001452d8ce21a52000cf25006207ec4858fa1047e1944424884b0ff22394296866f1f62191c06589a500023d9c13884bb12d22006a4c8fb48977030414c81fb1e8e0ba438c94831f69032e06081fb096e24ac17440019e4a242c3378fb10c8e3e842968031047e194442588e510921fe44d28f670002000c7a381171625000e34a86710cd63e7c4b48fb48003242c7d08f25047e00c432888490ff226947b3866f0af215bc264942f00623e8411f865110921fe440080c1053207ec2a18f4705d2045c25d808300022d3c7b780030282032a3fdc3391f6919be7d0852d0ff604447b3866f066b00c411f8651108621bc42092b701820a64297835d1f3e3eac19a894e8ff73e84296866d0cdf1c747da466d806208fc328884310de210495b80c1053214bc7cf82590cfe0d84178830117723d9a297c2fd2b4114b62e4856f0c19057e08e823f0062191c25089a50d2a1a642968083000214bc335866f0cda166c268815f0ff6231c27e490b92163c92495c543092a127c4ed46638a8e150c34a86930fba127c3bb8fb71f5a198c3ab490b80621a447d882430ca2212c48c86911f62272c7d980c1053217242b7860d0e4223f47da46918b9215bc394860c8ca3030414c920d0ca2191c7db89ad1f6115ee178832706423ed4a4f8f9e896f150c4d5448d8a86152425b41ffac2a3dda060c9d7139e26d47d389c70e8207fc2ea85d30a8e150c2bc857b0b9215bc3d7871b0e4e1c947da8faf0a163ec43c3866b0ef212343e08fab01823e94a54892b12161a4424a849b13b755dc7d6448d891a3c3c28c8f1c93af271c3a081ff0baa15ec2e487c70e361eba4e7c1ff0b92271c3a085d513961eba4e3cfb7138e1ea47d389b5827a0aec4da49cb8b9215bc9db49c7827a3ecc15f89b581b23d1a4d6c5470a86195c3c0875689eb06347bb41ff9f4226d40ff8fb70f5213d47d941ff9f4204f415882b31e8e3ecc0ff8231048208cc11f8fb11f3e3c940fa867f297652d40c389af07320d0a3a3c54d1edd07fe4d68651136a07fc423892b0a8653a47d6854700923dbc2a687471c9e1cec7d280c1089e3eaa4dacfa7055e04f24ced60b043226747b349af8a8e151432a9398935b150c01f80371f5a53a47a349ab892a127c9b68fac934b0164088808293430ba409e4049809258624cec1cf05e211020a8c1511eed061e02085450a9202a4acd41518a8615240c3815093370cbc64e4999853a427a4c9c993133241fc155908893330b0415691c89327424c8e782a923d126464c882b105720a7c8c84991932241dc14d908693230a84159906a93074a4447c92c681ff007401180fe8c3f187c4c181cf0a6a07924c6c58b2621260e0e7898303c915fe2bf87c50a15262624e8b988a0b17fc2bc85050bbd26163e98f009307073c30845cd8882555422343e183fa17348fe43df87c20f7a031c25300c51db685091a7057e482a13dc76d04f525fe84a908c92f7069c9cb492588ee4dec492496f92f628bc4b78a2b0fae289a4bdca2700ea5844519896f0faa28aa4b7c96f12e701d44b8c53509ad25be03a9589146628bc3e98a2692d302a42818069149123a6320866b11fa23a434a46178b06185a403c30d100d0206016808092cf163c7bc42818b3a0a0237fc7710dfd02f632580bc8daf03a4a1a40a5854202921b9c33706e503061c980c08aa7163c2a944d589aa1b5a01ec64f0079253e12c94ce8f431e844a7495d808a3782171c2e328b102e605c95688da302e436847ffa74a01d21a6c353069a362a3f0c32b177218b43ff455780ea155a111c7e10445256e2cd93dc8acb17dc2b249578a3648a2277c5e509dd) (q (ReplayFast.packedGroup 6 0x3a468c44b7883210342098cf31a020e541f6448d8ce208f434a8905256e07b4178836e88ff191c121920c85530a941548f9888fb3b4c77987d51ded11e61cc822688ef0ab41528f9c88973d847a082a702790fae3a4873e87d300b442643d983320e6a1c3c02f20ca44e4152911286cf0a8408882f5014a4a4c1b043358f361e7494d9408864f0ebc534415182a2402217fc3af1c550be6007926085c3281c1d442df8b420b7a07fc45d00ea03fc384851285bf0b7c3a9878685bf196432b92c685ab179c487426181ce0e6a12fc409081e38a2103c05d0ce20bec46742019e2e077c693415182a247020ffc16703be075a0fdc305061a47120f7c2e527c604f20d8c2e70dba04f20afd019047a479a0a8c243230505262199360828f11e41ec8476825b1934b1f86da81e70cbcb0d40d1839e0792065c18d013503061808360817b1adc4224083865a52d2024c2f9111100fe00b8bb2807b043463b403b849a52d2002c5d52abd00060008f93007601142a1803d1f5a00147a3895d1f6e12341318f6f25aa00fa002c0011f2600ec0028263040d00ee0008f93000a150c01d865b135a09947db82070b0e4ad4aa08f4705c23eb47b7803f9f6613a42a68e62807700047c980051e4a000c7d08fb1048a00ec7a3803f05320b847d98641007a3eb424f95ef09d211fc48b890d0e5e1a5201fcfb1007600047c980051e4a15e42b78dd91f5a132424f80490f5254fc7db803f1edd01267d68f4700063e847d982b91b7500fe79280011f2637647d6849f00063e8412285430a9a3ba46b08dbf113a092c95b8ed71f3e0d2c0f6403b80063e84792824500023e4c002804b05be12dc10380490e724f7c6ec824b1ede18fc7db8fad1f3e3ba433895cd0d2900162a485470baa175c002803b07d500167d380031f42151c2a483871f4a00147d5844b078200fc0418f2500023e4c02580cb1f6202f425b8eac807f15240008f930a8656c47a38fa70a8e15241c38fa5000a3eac1e08f6f03623142002cfa700063e840008f93007e0e240608f47056a0e647cf8005008a013c7928f6f047206c46188203183d00167a380031f4200047c9961f0196098c7d88f25022e00b400240c181063c940008f9327a63ecc025838900063e8406583991f623e7c1228641096e016c338948b1b4d00fe01f8f47010600047c9804b1f4e000c7d080cb08a20302065c2652c19030679280011f263ec425b8e49017b150c2bc856f26721322041c0011f264f4c0008f930baa17244ae87b6807f000c0008f93017600fc792804504c6587a01fc0bb000600047c9803f1f3e092c041804f2bb256b2041c0011f26092c0018fa11f4e0ad405d8f6f036230c460f95d9048a0034a5f8fb0807f00b40018fa1022e000c7d0823900023e4c2a1803f26723ec433880031f4208e402d8fad093e020c3fb8f77256e267201fc0011f26150c32d803d04ca26b4aa08fad1a861d1c7db403d80023e4c2a19338800b000c7d0823900b600047c985431b4e214c3fc8083092a127c9468fac800700047c9825d00023e4c00182d50bae17542a38549000a0e1c01dc38507260fa2002c0011f26000c16a8fa70baa175c1f582d91f660b5c7a392b51f5a13a471e8e4b07e6315a001c0011f26000c960800104ba3e4a001c0011f263edc001825d000256b47c9400380023e4c00182611f61000e7b780011f26097493a8fad0a9a000c79285790ade1a3424f84c9000a512c7a340058a8636fc77880c91929000e0008f93287e00047c9804504be50ac2ea85c905aa0b643db40018002000c7b740019eee00f401d803f1f62191c000818d000a09a404d8495017a3e7c11b86712806194205ec001031a09a404d803f0182175c2bc857d0ade536c02384c306d214dca5981e707320772002c001031a00f47b380051f6e00ec01f8fb1018207ec7d080bd048201043288841256e032c7cf825729b5032e338960a807b00147db803b007e3ec400080c103f6032c7bb818d01a23e8412086511096239405e8041030e4a9c0fa8495007a3e7a068c001031a0304030803f1f620a642b782691146026c50984951e8e034419383211f6a3e7c11b948281a331f408140cb800200147db80610076150c0239369092a07fc01f8fb10c8e00047d082410ca2212c06588e51f3e526412b87fa817b0b943d482e88087011ca73400581820a6401d803f1f62191c100884b11ca00147d68043017a3e7a065c03f1f6219c411b8001008e212c4728841256e03040fd85431f42582c7b380cb08fa125401e40cb8c56197c0c382e8817b00fc7d88671046e1f72021c001008e095c03284f5012900f632382370a5900160608299007600fc7d886470402212423f88471036210495b80010a8e150c2a4854d09ce00f45a78495008608c413482571f423e7c338960b1ece02f495380411e8e03140a38005025a369c0f78fa4817b000412b8269007e07ec42b8f768087150c0218b4e807f000406082990a8609bca3a8fad007e194c0018f6f135a3edc2a68b4f0402212423f87eb09ce00f424a8043813651740ba8149018a4fdc7a340038002010c0a840018af215bc79280cb01a23ebc05e8f670226000432a86591f663eb426284e1093a2dda000c0cb1e4a000411a8f9f0cfe07d40018fa10e4a1c7c079400181a23ebc79280bd1ece) (ReplayFast.packedGroup 6 0x1eba07dc5af0eca18040b3869703be03ec10b85c30a6217242e7858503aa12bc328881c8ff74ae459093468cdf5874719459b87e6390a27ac3f317910f8e0ae8199028217ac48e81b683ff02243fd8836834b17ac5ed8e7f08c6259a07dc43f0b86173c0ff40f781ee03ec01440ab9cea166c72780ab07c62e945e081990fa62ffc3eb8bfb2b121e4c2f88d9f17ea4d2c5f580ef0aea06921f1ce4f07c61f5c73943e39c9e166c05584f50cde0f8c6dc8993126204f47bd888f24aa24ac67443e38cde56244da895b0f26367c0b495550dda398c4cc8e6b1cb205741f14993881e105467c495b88121054681466f99ae06642f8934b0aea4a5c202872f12b5166e73a859b1c9e264c33781e90d8919be727859b0cde264e27a89858be224122cdc59b1ce921fe0628b288b3702ac727859b0b77282c1db412380f6147c091459b93c2264c2cd87d713bd166e6cf8b4f06a6261403d8e630bda0314292945110163fb44fb87d31d99069624181a50a2e398a253c0eb0bee166c9f6851f0906207c99f85bb094d02ae055887f2a3e4b8c9b9816890ff21fc73a482b82c2104c41549839022048243fce4f09eb1f4c73b41698be205a4aba40ab815613d4a7080aba6e602aca7084f589ea19be3e9890d1e3113d678b87d51e3502ae3858b4f14124b8ca8f898301563c5c69384f51cc6149c33740ab81561f5c55f8abd1a4a3b241f9887f2aea3e2403c807b140a0d246b994fd1df9260e4c18bfa94132d3c5f38eeb1a1e398c293866f080a32ea4ffc0eb09f527f60b38dde93ef067c1f981b882b310dc0ac49f3964206ca4f5c3f7027927a60f092ca93c31f4c5ff49df8fa63c62055c0ab1d45277696c88b493b73acc08f8ec293af4e2c93f8aa6939f122c38a49cb801a36ba4e3c0c50bda1344ae18d7c8acb146c2b243e38a2e0f8a4dac199033e340a4d7c2c701b126b62ec85db07cd26ae2e585d90f6526960cf95b4934703a4241851f034904960d98cbd024926760b6935b03b514ee1ac853a93331e4c4848ce893271f4c710498397fa1f5c5f340ab81563a324bdc9fd253913f63e185690b7e13f24b4ce4f0faa39da497c51300e9243649787d5121924be77687d11ddd24ae0ae8415271d245eb1088ea921b3bbc3eb8f1a9217030c0d946c58d8a4bd2482c79f06f12346061904686f3069c3018378858306f46d142bd86a60e6a15dc2bb057a468c1609074857b0af415f909c857742ac8d782bb240d0f7e05c83de919f02e42ef455da846260ca15855c903b16a40ef81670329141603585790bbe141440e48c78dd22eb2172d3e305ca34c245fc04b2c1922766298bcb1c9639447248e4f028218ca3f2c13d08621f92444d0150f610abe5d783b280ef0abc03b479b8f361f5c3ea8e268f3738943e98e228c4f189c7c08f7f1ca11de63ea87d715991b762009462856b56cc6ad42af8fae1f4c6bb42a38f3608cc11a8778853b0a7415182af0562428a151d19723d90a768d4919b056a41e20abc157053a0a8c36e429d853a468243ac6e528ee4b940288ad326f121ce0258853aa564f7c3d8436586ca07b2426c05b0ce24fea3bcd0190546403a321c6430ef2081a424d1db0602432a14ec157053a465236ed1d505364792285c45d08be142c03a42ab827a1b7442482ab053a0adc8c842aba3320aac8c348498dba4f9c15e951c85430a8409e48478086130a41fc8010c7920c62f4898c903707dc2158bb2900317cc3ca874d0f651e6e3cd91b3053646d23cdc2af054646c2215c70d00ea5392210c79b085633642108d2c8ff717dcaa947f98a461ff215cc6a104110a864c982a105720a7c4cc42b98542476415a908685430adc15c82a121011fae17d91b28fcf054c012879c8fbb032475e47b79b221f0a3cec209263d1e6e2158d048e8f438c872829f208d1cbe6f48c3902822ef22ebc9910bad1b6e2f98dd919724b1a2ebc5d70db60afc3f346dba0da0a9c83f467d8a4e35aa069c67d0d69007e00f801101a51a4634e90148cf7068449792f28c67118c291932487070e0c1c08633003e0a522adc55b25ed19be0ae85950ff919b64d18959018a27ca331c6230c5a502232bc83f1e511946b128dd48c7f4a5426245d7932246648e782a52125161e0628831117e49bc1bb457b8bda2ca22a4c64b10320a1a29dcbab0ded14b662f83f31c8913d643a8cfd080e341a0d5c2930da20a440d585de89cf317c73c8ced0cf638d2265c4cb09ce462c156907089cf0afc1539082899742948d582a523b913262f9954e898b16ac3b28a16897705c421c9360896f540c6e187de891b49049e8417d8b3222b4973817c88db10dc4bd444b866601842818146850f192c01c846c828f02cc0814003897649d47a08f230a8604f42468495098a3d7412184a11eb61c9c3908f6108963d8c35b82bd00063d340a38f5506de0bc418b82871e8a561c48f414787a6051a246c4bb24ea17247ff84b7091a1c944d687ae891b3c8c7a08f5d0996191c393848d08960dbc7a28317000512de79184bb24ea3d042628f5d0c8e12da262c5431b5912ee7918fff1eb212ec38f86910e4a1ca47b087c71eb61314270849d08f912ee7918f591eba1324322849f096f12347a285d70ba63ffc1b7831f06420c8c18b95191eaa3cec0ee8513097612dc5b58ed501d2342225dcb7d1df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242a3d2c3f31c8d11363d2844d033217ac0db882d25ce4aea430c13d0f1742f441b46bb90c233921f4c49f07d10dee2c5941a80df1614503806e825f1cec2c785f90bd614f46c687430f16249c3e183fd0d760dec09788de921727ac485813c923b03f44fe48f796be4884585427f887209fa43dcecf18023c1490b8d7690cb40749e8457982c23702043c1a7086609e2001c003010e14b42bc886516a656247378e671186272467640878af221943a3800319da2d4c0cc958925c636e473795e31bda57840438e6690cb000c4328e7919da2d4c0cc887b10ca000c6768e790b122d4c9718db91bda38d45918e66918f10049f748a188024f942364865800639e49b98ded16a60d4c4328e45033e21ee29686e31ccd21965a98e7902b20a3c06f87091cde3614733483d9d8a230c75f451989a21464943481d8e124caa37bc19924423ccc37b47aba442104441e474783be23da397c19f0dc7149c06294448d2f1a5c7c144c5898a3a1c2078dfc8dbb1b741a9835b1a711b7659f834f163913ee27d835306b2360a27dcb3f06962cca091c4fb0ac2048a355ccdb0812341a336c0eb0906147c45045b98282163c0b0817b15f6208475f8eb70b6f1a6c9e8457980062f5c3c985790ee2000c2db87c9080a1e9467645b78f2624242bcc003076d15b604882708a3b17ac99d903312cd13fe0a08bd6898b10242038df688ef43a48ae854d22cd0f566e886e3260d0aae86692dd23910a3e21b8bb481f71f343e585832c65036e94e84370b0649aa017c437034e0fb2001c54b0eca00bc1d8800301f61e4c9a282ab075e55cc06d828f09ae1c8428e40db802600840fb81f30f264d1426280da87a3146c4e3421d8082517406a41cd9c5a38bc4618b4281b71c7c0e64003805e0ec42d787650c0217ac3c99299268a101437687090e161bf41d783730556008400981f303ee000c27f83d50e821e0406d83490e361c841b7847707de1eac2298891112e0f447f692bd08c2136c10e84c3098e15e40c685df032e06e43368a4d148625842909176843b2934521821d148111de06a82ec81b707dc0f980130042036c0fb81f3002600841ee843d81aa0ba21eac01b0f0e155c38b85c90f5d000e3c993450e061bf43849299080a0ec42d787650c024a7421e87410f02147438d87210ada0f543d58401069217ac0d783f7000602ec594819913a1000e0fb81f3070e0fdc1a481f703e6008400d8183031a114c448869b0b6e118426384db0926177c0018477000116de2f18a4c8adb3fc4a6e451d83ee07cc00980210a3a036e37487a901b64f8c0d7451d83ee0f7420082c087bb07dc0f983dc887b07dc0f98793268a1d943c387170e3e1ec420083dda8c6175c0d742ab805e1e4c9a2870900ea1c0c2d78765055605941ee43d191221a6c44788650bc62d447368e331bd60f446a24165875e01d42d787650c021ab43c0901b1f0a151c0b28380855700bc3c993450e1201d41d885af0eca0aac1eed2950f0d0f46075887a85571e4c9a292990e1201d435287810e2e1c7c7c283d107ba10f495f82aa887b0b9c45f82ea82cb00640b2938c85830b9c5d482ea839b03542eb89a0805f00bc2d382c10b4e16dc2b686ab087a1e4c9a287030e161bb494c854b02a616e42d387650c02574c28e83b30f022b5439786dd03991cbe2dc8075080604a46cf836d0036004c04b94268dbb152c3978bd10fda2f3a0e6cf7121d207340e78585215e1b74249853721f6045408990f704d23faa36ec00d002e019c06a8feb0216412a355c7650d5515b62d3856d0b6f07146d1456d8ada1e4c9a2870b0dda16e42d395d30e82154c7b488db1066209c7418df116ae1fb4740456d8b4e1d9494e8da28a3b56749a544c58e461c5c2b6922c805f00bc3c99299080a14742a5815303d216dc6dc8fdf075a2e8c4958793268a1c2403a84c50e824a5449a819f13a913160a08793268a1c24262881d0a723f2c87745b78b6e256a355d29d174516de1d98793268a1c2403a87030dfa152c0a981e90b6e1b740a08793268a1c2403a870b0a96054c0f490e9080624741b68741252a43947b48353143d16de0a08793268a1c2403a87030dfa1d9494e87470282100406c86ab208d00be3c99299080a00bc28ec7a5268a1c2403a870b0eca2f544c385890c7e2f545de8bd1179a03bc28e85b6887b1e4c9a2870900ea0fbc1fb88c7130e4a543d8402fa53200bc21e8afe92570fcc66f402f805e24ac4adc793268a1c2403a895b130e4a524adc793268a131438486ed17aa2f445e6811f179d24ae3c993450e1201d438186fd12561b761f783f307ee04f451a86dc92571e4c1d99345123a1d043a78749126a3da40cf8a5a923b05043578793268a1c24376854b02a61d94262891d08061ba41b687350a2a05042c785eb1256181c6d888ef0ad2058499f8e2f261638b2495ce6d1cb63dac732491d8e161c2487e87b12a861ba438d954521f204f487b90fb09360d2c7088e0f0a323832017c54b02a61d9494e81e3005e05045d1402f8eca4a743c993450e1201d438186fd005e1d1e87483f7027a274436ec6e9111100be3c9934525320f4c1e88401027a00bc878871b0e8e1ea438480750e062e8436e882281ff117c07f481d9a0a32cc90b8d148d2f1c2403a435586aa114a328d46d036114c6a3985f10e9e) (ReplayFast.packedGroup 6 0x1ba414243a984220cfa1c7c52326910c560cd800b00060ebc18a87a516aa261c6774315875e0c5473d893112562d5218ac3af0b1233bc71b8e690822058c3fe852716a9066e0058003062a0e3c1fd819a871f000c00583151996000c005831507f60e2e3ea8cea862b2f64677931d062a1d043b483ad15a60e3c73443159f1e38da0d7c1410899002e001800b062a06bc1c587d50f4a11aa1c5c1af07620ebc18a89c91cf60e2c2cd85eb1a8a390c1ad819f28222ca20d7c3a90faa0c541d881af071a0ea42c483af02ce16bc2f58d491c6e37bc10984fd0e821e047348527018a181c7f988f101be03ac34d95071ce226340c693cd1cbd06be1d4858907620c542f5837513fa2474ab681af01be030c7f985270a423c2a1d4c3b1075e0c544e481670b5e137427683a900aa17ac7198d451bd619bc27e87410efa1e040d285071ef606bc05f8e650b92251c72d898d2afa19da283c88f11224c3434d93510a9e118463e8e5b131a39920d2cdeb1cda03ac0d244fd918e4ca40d7836f04520364061907a89db27241ba89fd123a55b40d780df07ee38cc736841308a62254407934f1cc913764e48e7a89770314246446b9c8e1cbc73443a9882e104c6fa438d86b60d4c69d438b88261034742437d8856117c4818074862b2d544e487d516a106967198e6d1bd606943b086f30cde21ac43388690fe64ba44a284fd072106967368deb0de619bc18a412f857e416a02fceb91a9e3b041ad867680ab0d6c1a98d368017000c02f800b025e135c29a8d9f179e2b5406280550bf217ac29e8bc917a2067c3c693c113ed04be26b85350a2a169c2f88d9f0c0617ac498813d15a204bc3b48171175e006c06f8741179e2b541ac812110161a6c4c68bcc825f04f44f58bcf15aa01545e683590bd6118c2c3889713322f1a02ac5eb0a962fbca9a8bf90d1e162c6bd400b80be135c29a85a70be2367c30180030282002c02a876902e20eb400d87410aa6236c41988271c7a04bc06281b3071621e471d412f96c621e4587401b80ea4ca43c386a50e461ebc2ea82090036155a02ac00300aa135c29a8d9f025e06740d288db1066209c71441a5828206949e88c2109a23a420cec46f071904be0a084d70a6a14542d38d9f0bd604bc0ce8e811d1e067c1f980e0833b05842378eb10fb23aea097cb5908de2d9202acd9f00aa0eb41c784dc80ab05046cf8055033a0314097882d0f4a06ca097c14108d50156760846f1d39002e0a084d70a2a17c46cf86030a961e6449881a713d6036409e815300aa002c2178baf075a04bc0648f3d209a141c3e09050825f2d2cab680c3024a01ec03c8d5e801704f406c89eb0f3205042f885eb025e002c2bc81b31e7a20b441785df11ae22f426781778aa64d04276412f82822d2c10a80c306b2049403d8e8e80ab152c0a98931027a03644f581a70f32050426b853500ea17c46cf85a70c0605dc7b9876902e210bc1d68f3d025e2494ad5809b2a2a30cc1b7805507520df425d46778a4a01f4a2844dd89ba3b022dac6ad18f9123624681b28a3b48048d08237237d0e3e72f88791a910e362fc858f0a7a3da40b08dbd0ec2104c28e881f10424b9c46e84570c9e4c344a0869b2c060e3c4d0838c8af30324803446ba5ce235c6de93d11d2d06765af857916f905de0a085eb02ee3dcc0d9882d25ce235c6de899312cd05de6d28dc50af2373202fc00300be06743ea817717a911662ee879503aa24fc2bb85830f0d06760bb8be11802067c1f98bf30dc62b720bbc19d0faa067422c87a50b1e05042da87410aa624d446d869b033e1fd44788ec108d6126435685ab1d8e05dc319c073279916d63b4858f02820eb4569846b033e137431993c516f913766b592171ded11ae76086331d7111662c781410f4a11640cf846f1d3a4f145af445982823a244ef8ec0833b06742cd84590e8224d40cf8e4288b311642a5815308d61ba43b4858f028217ac56983ad0b6a19dc610855109ba07a487846779d6a21e46a6446b8b361da40a085eb027a11ac41688d70aa61d0456983ad0b6a4f4472d45b59d7a3bcc90b8d6688d74ae43ee81b288b3166c719846f00163af20cececf033e0fcc23789351d561d043b48ad3075a21ea02fc00313aa017c0cdc7d517a9017e00189d50faa4d0c02f412fa092113c826405f8006275402f83f7149e292c719812f1b2a0dd46f5405f82823994005805f0e82154c46d8833036603145ad405f8b1e05042f588c71b4203240d9882d25ce235c0bb88c927a201cc2308e950d5a16ac97d8ad28017163c0a085f90bd614f47b481611b7a1d8420985790a3a207c41087f5102a115c327846b261a25047f6838d2c060e3c0db85b50e76017c33b819d03361f0c00588e10dde11624eacbd9268627541f783f71c6e36646d98f6893ab39ec34789d51c6e277e0b08dbd0a3a36c441084e3288d275674e8e7b1ed205846de87411b624b9c28a889313aa385c04385770b06499a4eac40f08a63dec1a48dcd0dd2100439a89c78f021ec246fc417081a37ea10ac7990be23da446f87411b5504be20b87611b7a3da40b0846f103e2084973851d261a250434d864f2c060e3410a812e936b005c11749a18cee04ba4ccc41308a5264e74e84631d2d261e71b895b996e39a2495c13d139217ac71b86f719dd237e0a08dbd255e)) (q (ReplayFast.packedGroup 6 0x179c9a9813b16aa017c95c8fed11e2243c3a885a1265217cc978947708b64d4c52b8e5f10ea11cc3ce405fa8ee118422d935302761d442f985a115063b041d892f1265221d4293927b263e202c104847300bd0e361e7815a83ff002c9a9947700a204ec3a885f30b4207a41e785e703fe11243d294172bea05b420283fd25723fb444888f108a6115413f83ad071911565ee962f1d390ff69a9802528ee116c3a885f30b420ff4744444980164d4ca3b80510ea217cc2d08389088f505c01295f5026605b40ea83b308860cec1928429a8ee116c9a987510be64bc443a8d9c83ff179c005947708b64d4c09d87510be616845b4897d15ba4ae441692e703fe2d7c1fec76925e24ca443a82df0fcd0f3e0058e7a82b739dc0ad89a91ce60674731415b969e39cc2f38e63018a056c4fb8fed11e2243cb178beb132e265431f415b94f6056a1aac003034e0d543cc83cf07de53743b743cf879e4d4c30185430f32069c2f985df099e51dc230813b07fa10a40629215256206ca214c487110e2acc0dc43fd890e221c4be81b8879f121c4438ac903710f2e01281b880d701ac2848146875303ac6c2438b829605349ad4355910e39da1a2c4cd07d90c561f98e40842b03241d441ff8b2a05ea0dcd3530ea217cc2a18603034e1e643d786c310e90676b0893570dda291c735863f023e39620add61126ae1bb453c863f13b5002e3c987650c06150c2d085f30ea24d4ca3b902d0f0e116c6e184ab02ce002a071c50d00e900d63cc8f6c801700943c989090eca4a7409b87c70b42150c3018787282e2e841d981a30d45000e07180350716002c00186110a2a14d4082815b0336111c18a81cd033a07fc06281b92bc62c9c9418e1b08a2230a0dcc00b006a038c1c580030c2214d4082815b088e0c540cd819d03fe06e466d41ff839a347470a8f092bc60d4c37990cf0e4243720cecb09167e2d9c5c08b870f1a07fa0adc38b01c6002c30885350a2a00d4498813d09f63fa40ad81cd033a08540cc8217abc64a0a10ac00b071624c40718611027a3fa40ce815b0a6a00d40e1ccdb1a3a06e61a38d20833b002c5a9415b8716038c001800b0c22145401a8d2f171e363c71341258bd62192071c38b01c604944e4800b0716367c5eb800b028216e40ce815b00f606e41f988d51d7d056e0058eb715422a7c0ad41b98282002c03d84bb205e3afa0cec58f001617ac5bd8b6708aa2e02092c38b1392002c0018b8f006a389c1a980e31da210241f994ef1805038e1c589c901c600d41c5800b1262367c4f5813d09f603647f4812517da2fc427f848c824b0e2c49889eb0f3217c42f5854b028206cc4168fed11ae22442a989670e8211843d7815312fe1c6c1aa905081c700d41c5800b00062e3c7138e6906a6038c60181df042e14ac97785150a6a037c7fa40e38016000c5c78e69018a0e2c0a089311b3e27ac2468f06806b002c092821503360e2c2f5853d033a17e40dc8d9f0c2214d401a842907e61e341a28377105220b492a8883082e223446b83cf0796348455c8ef909a626349e8865703861cec0a1813f01c649a21a2c00b1ccd00d61c582150c2214d46cf819d001604940cd8b7b12ea25e45b38b8717022c243c68034833b002c092821503360e2c0ce85a900063b446978b8f1cd20fcc20588c306ee3c54414853524aa18340e185cb068908561c589c9033b0e2c005819d03c2049410a81af11762b6c5ef8bf117ee0fcc461419d87fa17e4092838b001617ac29e819d15b62f7c5f8819f07e61e341bb8829111a105c267844917ed06762f5858f033a10a40cf878d081a209c2a8882908ae220c1e7815a885304940058e4487fb04941c5800b00063b446018b8f1cd2248c214403587e617ac29e8417006a20a44d24215842a002c4f389e3174e341c237815b984210343c6819f07e6209c4148883079a1afc49a83cb0e7620b446b89410bd6163c2a8864f0bf21d0c6c689270ebe0ff43e196390ce6056c3a242158016000c7688c031f1a34ba092c38b001604942d48f7d12622d0409e85150a6a2d4c67687111cdd04961c5800b1262367c4f5813d16a62f5c27f8e5d202608541ac80c3035e049471a8ced0a3e51ec737444d8b16145c6da444981fa55c2222c413081a3a1a214cd9f1e0d105e2fb9370875306cc7f688911ef50e2e18a87d5001639e21aac7c108a50c5600580031cf90a16209841919f9073620b841919b506e620684191a0d066e0cc819f1a0d024e2d680928017002c0cd8315050a0d5426b8535075e367c0cc85eb06e20a6449881b907e638ec71f8e291a822d120dcc1cd033217ac29e87612442058c41b8fed03720dec0628b4512be258c5a48b4d0f1a00d21bdce5716960dec7304371827a27ac0e6819924421bdc41b837116950d562f5854b15fe33940628d9f09ae338c35d85350b16339c457807d076232c2142c3150336002c00182850faa0e2c1d78e430f1a166c20c84451c6648840b184290cf620e492a86ed04e64ba444783b11a8a4d1c22996031bd60d241d44285862a000c005819b0faa0ebc5288a4d071610640cc85eb1c661d849108163106e20e492a8fed0d364ba4447828507de0fdc6ca8e650dd2231c3a0874f0e92263472d86ad2c0211249828f74850b38cc2f581b901760ec46a283551236114c6ca8deb0692) (ReplayFast.packedGroup 6 0x14b409b83910b4617cc96b9617027213245408a7f26e61e4ca0e95b91b9e0e2c6e88897260e4af4014890f1d6d04de141800b011614b45b38327032a04dc1c5937307210e2e6fe84c520bd04de09d88911fda06cc0628ebe8117002c313808b032a0a0c1c483270b4617cc96b96170272156422d84c900e2067c1f985e700164dcc3c98a53283a56e46e78dd1260e00a472e890f11e23fb41bb8e668117002c31380710bce04ec95c8fed11e2243c1418327026e0fcc0ca800b26e61e4ca1c838b1bda29545298e5d0ff62294adc8d4708060f54045438b80160c9c71a408b86da53f2038c00b16a500a62d1855902ce180c2a189bf08ea073c0e485df09b200a40458071076a09441e94327832a0a0c0058a0b0722067c0ca8a0b0be60e240b3800b29f21de43ea8b8f0716548c1d58d7906b60c9c2028409133a1e6a1c5c00b032a282c3ea8b8f033e0a0c1c4852d0be6168c1c584090f3606242ac8461079e3c1c6628e691e2a112654c8376879f1f5400585e7121e23c47f683771e1d0e2e005819514161f545c7819f07120c9c1ad83ab1af10c9e005819514161f545c782830a5a179c43f8e68832b0a0c0058327071217cc0f285a307161804aba87930b0606b4a9183cf0f8a112409d81950ab226fc1da826f26f2217c396444985060c9c005852d09cd0f3e529941c864f002c14183cf0712168c141800b089253cca8f87711ba6111c1938dd113ca2adc4bb86ed0dad112600582830a5a1f5400582830336179c1c48d2f171e102c1d58d7906b62ca40628f0e8823039c15e43d3929e1cb21e7ca7f1502111c1c8c7d51da10e3692a84170ace483a141c00b050636e431343878bfe1dccade4283871a002c73e844903ca002c1c483910b4618043cf85f325c650e405f86db09f6484c14185e7027a38d41fb92e301fe002c1e580c30dee416482d89e50792507c1e983868797002c58483cf120d0a0e1c883cb001611247548b8b1a5610440cc828325c60d4c7114449801639f41c881a70f3e10dc438848728390276268809c8723000c0058e74871b1f541c6438987120e2e005862682931d843c6930d110625041c883cd02921f0a1bec6290c720df21c4c003001602ac1c583892a3e03fc52984478ee2374438186fd0f2636e445295a7263d0f261e487270ffd0ff6207841519f90f96200813c879f2d742088b088797002c5628ac707de22921c6c00b1cf10e2e505838980160eda19ac45d08be24ba193c40b0d550c5619a930885a315dc13c4211887e52920ffc75126a617cc978879910ea1eba0a4c21104e656fa005c003001605241fd887d07f60ebc0ff8ce905a20fcc4f589311c810b465a781991cc6195c46189711d3d07fe5a78e63062a07fc69482d12b121e4c9a28cd71a3e1bb43f6431587de27ac2f895491ced0b460c58d2883ff32dc4618ea72b123a7a0ecd24707ca18f20cec41105050526005819d0b4217cc3a8935328ee4bc4994845b00a207643b483af02922b4c9bc87e683b307642f381ff0faa056c9a9813b1c6e295c79b83ef0edd07fe0ec815b0faa33ba0eccceb26a604ec5268e330ede0fbc79b85ed1cc906760018e7312d2398cb088075033907162f68e6282b71d442d0876526ae4cc4afb41498b421d4c3528786813b145c919400b8006002c2d384d70be2272404e875126a651dc0a4805101ba056cab7930326524bc47a484b725224de431591cd08060ecc17c8b2506da10a406a827105d20696196871482b751dc3a885f109ae1da40b8924f05be12a425b40dda6a627240a783ca813b135c28a89c90be22d3c04e81a502b64c0c1d68e6301ba17b40628e4113ee20bc407945106a60d6c69a41a5939206940adc09d169e135c44389310a6a398c09e83591cee37a413b8e6a813b2d3c26b89c90be2169c301809d02b64c0c29a8e63018a06943b48171075a10e418a801b01ba026cad5874f0e9210ac73b8e41081a3f4480f8f2f01b20b4416d8c33067d06965a78e63018a17b42f893031c8227dc41692e717a638c40b092fd1cb1056e04e8b4f09ae27242f885a70c06069c3cc843306ea21c409e8359018606943b4817128f60eb429893030036036473b80dd01361d240ad842b0f823f6a0d2cb4f06ea04f4061835908661e640d3809d09ae17c4301853501b239dc0ad84131c61056e7a9908b0bbe0dac39380b92a2a132a0a4c5ef2606053c2d38765038a0b7c3c995d3180e1d2c9d64133ac4a2cb2012c1df236d002e001800b02921f540ad8025075e38ca012d0850f76180c0f48e730a8616842f9875126a6505c17c80250032068c099816d03aa069422181030ed21614247850505be08220d2d353004a10e40ff415b96a2166c84287bb0712104c739935328ee014419381670296056c22183b1149a01540d2818901ee07620add35302761d442f984130762056c37487af149a0e2c0c4845886ab0e2c2214327a6a651dc02887510be616841c487bb03d2111a0ffc33b064a10a41d9415b827a55b406189f308a50526005800302b605240ff87d5090e0c9c0dc41ff8292056c3ea83af1d4505260ad81490faa1e643a885f31b96059c9a9814b090e1e640a6805f027617cc20980bf0372283c51482151559056e0a4848707964d4a0a4c7d51ce5017e0d3843310e20522005c00306aa056c00581ff071a))) (q (q (ReplayFast.packedGroup 6 0x53c60380b5068e03942f680c506f20fcc0cf808913ee20b472f859d0bde183428a807b01c2556c0be437980061f4c7234347801617bc2ce9303030a55bc30682ef1416053c60380b5077a145427a80e5018a17b41a3837906d60df404489f717de2fe4414848309d64cfc3a687552ac210ac6ee437d830a0bbc50580030fa62f821bcc08917de2fe43d68bc4868f101421c819b06a602245e240e5811239a205ac1712ade16742f793030a8617f40d38799175e10bc3d085df287202d407284db0c5a0e5c9be858485df002c1db4281964a0a02173c59d0bde502c06a82f912950b8628d8ad885b706644ab42878bca2522142c50b09210a0e2be861684e7146cae1421788ba0df2035c33300d500be3cf802e842300c423f420189d20a1a0f5c76307d507762f5896683b301a4af541d1809a3d220e6c53309a9070e3eb800280171ddc00541b78e061bf438480750c7906569ab86fd0e06584403a9014810b08f404241498bfe074209bc2fb03d504d646f8fee8247191c85b40f98bde167417782e7015a563207ac8c31ce103960ec877305c1022e44f95890b3a17bc2fe85431b722014aaa87030926003400b9539026a5612044c7d3000501c6aef8b008053376423340038006002c0148071015616a497b808907e627ac4988eca811301c4001800b0052022c7318ea5015618141008cb7169d01c603880292ade01d46ed81951b3e16740448515236e17bc045800b1c6a03e40ef8c0701ea08440728123033e399c5eb8e7d03360ddc0b081b7069220a40e781488247002c72240f98016022c0ca80711c6a002c6768cb71ccd03d607a819f0016022c04484c50052376c28a85ef0b3a03e40cd837706a620b47098bc325ce203207ccf091dea2fc43878e1481eb002c0458089098a00a46ed85150bde167475f8dfd06a6066a044c0291bb614548db85ef0b3a022c00580f5011203e40ef956f032a24c47ee813d050a0d640cd800b1a3a1c44784408981ea00a46ed8515236e002c09b8b3f171e367cab78b810112077c0914137801600a404580f91efa2d745848931033248844308b8081eb06540148ddb0a2a022c00580f525c604dc3a3956f126204f427d80c303860664af08216838700a46ed85150bde1674045800b19b634741fe819b8bda03140e18452826f1e7c8db85ef06f2078207ac0290116002c07a80f90e8e2d741e5893109f503e6005808b076d03d621a8bb50e2601d44bb94a481cb101c2228ed08117000c00580e50052022ca8f8f1b01ea06f40cc8419169e398c30880c50a2a14d478888c301d2114494140f58006002c0728029015616a4302820125ed0396014808b01ca10e40b885ef0b3a150c2fe81372606066c0d38baf01ea03e43cc85df0172136c1f6862d09260e5c2c2419b8052002c04580e5004a10e4a8f81711cce00a42ce85ef0c1a4c0c00580711cfa03142f68029180e065428a813700ea17bc2ce85430bfa002c2fc819b17be2fb45fb819f0f1a10344fb84d109d620a43aa874d11064cfc44694e5079a02747a88fbd04e6037ca05861d05b60d0a0cdc0c5005204dc00581b7032e067c0ee819b1d8906de06285ed032a00a42f7859d00160ddc41788bd036e48ec230855905f22c94ac68e45202610347e841b7801639ba0cdceb701be02742b08f8a826f03f438685350b01039607281cd026e0654014859d0bde183429a8515001624c409e85b31cdd04de0cc808b085a00a42ce85ef0c1a14d403a951f00162e044bb8b8f170e17b420c819512621e643d080d9027a50e47f4955729ca3d4441490a70f7a105a072c0290b3a17bc30685352606022ca8f91b703c21454005819b032a04dc072840b036e3f741418ef51e1203a47f2880907564ea46b442838f1a102c045800b11860ddc77c8829105e49544418941101e579490783cd01be15ac13987c30dda0a0c33b8d6f06d60f0a141c34906b60d0410f8d6e836f00a42ce85ef0c1a14d403a93030116547c0b585430bfa002c5c08977171e2e1c2f6878d071a20a44d281b7027a04ec37487df09921d341d580d32c01039668e89e313ce2c246978d171a4217b41bb85f90f1a1344414882f0aca223499f88bd0de21bbc29f8541013a039466841cd801633b20e1c891112e3fb42c392c9036504de09b8b668113002c5848b7b170e066424180ef0112134450e408b8052181400580030be2022c0558e1f1b3e16a430692f71dfe145429a82011cc62d3c78895e306a61d72045c0290116061400581c3141639f20e1c08b024700a40058d9f2ade39bc6f6812316a50656014800b0399048e1a9800b068e1bcc0758bf102463bd2045c08b0386002c014819513920a0a193c41504c10a0e47a845b0b3a17c46cf956f2056004c22386fa8117002c014808b039b14b449889ea8117002c01489c9039a1eec6cf956f01162e1c59f83ab161203bc36e83d88387002c2968db91cf9065601481398b3a062497b408b80163f740e681390332578c412883710763fb497f83771c2a3bd40458f088273002c0e14137907a341a014c00b005239e2045c6f313fd00a6141800b0006179c0148ecb169e398c1f9819f018a149c1bb890d105220bc7f69255101e23c448786071dfe158c9078d2726e6387c1a983a902423c4406f881c8053179c141838900160654193808b16ce) (ReplayFast.packedGroup 6 0x1540128b5080ab04d402a951f01e90156070802502fa066409a817b0b36065c3c987712aaa1f24202819b0332022c012839b075601520cdc0e701d238620cbc4210822389209ac17b004a05f471980250b3632dc09a417d804a0384675417b82f600949718e7a82f705ec1fb83ef01c200940f28ceb1cf637ac6ca8db9033224b441c92e9106e1a6c1a9802514a229340018e330eb64b6c6a288c7114a0db43748e650e8239cc8a580c52af61384593417b81c200940be817b06a6065a0bdc02502f6066419381979b7238920bec02502fa0d4c6f5417d81c200940be802501c2065c67d81992a9a09820cbc0e1004a1eac675417d99b21eac6fa417b9b7234b2070c0030fa603820b4d01902164332070c1c301c24dcc07a40e183860382083c21910aa1bd2070c0f501c21e4c14c897b12120fdc0128b511bd6390c732825f033e17b429d40f5804a39ea070c1c301c2282c07a8db9017103860708025020e37d45ad8353004a3a14204819f07e6114c4488fed06ee3a6a083c0251bd60094083816906a62d420b4c02516a2103c012859b08a622447f6819f06ee399209ac0251cc9041e0128e4281eb00947128b8d1d9e04d41a983f3033e114c4488fed06ee39a2070c13d017210dc3cf87cb253a1c2409988a08173009400586268117000c3eb8bd5004b000c3e98024811317ac0e240718a6a1842012c089011602e43c980e10ee255543768071037a18443c98025169e17c40018d9f2b1255143d7874116922d34aa38b4a81c301c40de8d9f2b1255d43ac8003004a2d3c2c6853d00e217ec5a18b49169a48840b1810681732d54045c5f1011602e407083ef2a9227aa070c071037a18443b8951f0a2a367cac4879300e2066407080c511862c9c6f340e19cc2268c72b40b9811201c40de87a50c2214d41a2408b811201c40de808b0c2202e43c985f1004a002c20192a50f6a19743ab876b2a8902e603881bd0116184404480b91c520fcc29a819c81731e4c03880b9196e0fbc4a640b980e2058c91080030eb606f430880251b3e14d41bd8e62811702240388e370f4a256a044c08b011236e45aa4089804a022c5a785eb011216a40388b41126214d41b8408b811216a45a0808b1b7201c449885351cd227ac07a408b811216a45a0851500e200944988535027a0dc438885eb1cd5022603881bd03c2009400580ab0f3206642f889e925ee15d40d78bd9179a4f3c5e889a315a901c60448071011602e44e48aff011601c407083f3033e02e44e480251b3e562467386bb08923392070c08b00e217c40be80b982d202e40cf83f3004a002c07080aa817305a405c8025001602ac56a846f168505a65a280b9804a002c05580b907e6067c17780e18f2617c450595550c221c643d78741126a2e8a05cc79301c205a49b795891b3e02e400140e19416337a05ccbc91bc638a471d84a71c7d022e0458b5500e2009400580ab0bd6367c72f8e470f4a2f64347819f01c101c605c92e3017201c47be8cee817305ec49880b882f701c44e4808b1b3e56246668aff19c6339c3368ce481172724677407180e224c40458db91b3e2f645aa868f1cbe242c03d9366811724c409e85f1011626140f086112b4a30dc2ad856f0bfa562439083df0c35022e038893113d62f6471b808b16a902e609e834b06b22cda038c025001602ac0388b4e816b14dc79a408b800605042c6817b10423fb40d980c51cd101c62d480251cc6367c4e48b411a2634a428a853525c6347c3d68cd6804b000c3e98d9f0bde167405a860f0c1a000c0cb81bd004a066c5aa8b4912c225943c980b90116165c452902d12a611045a184030f521d043a6875b244258040388838833702d40cb802503360fcc10a81bd2ade022c1a2c0f51cd108560cb802503360fcc4c381bd004a000cab795750eb2067465b922102c6395c3248e60833b38b44618e2e8337391c51b8a352ade229471f8e3d07de230a0cbcd9f004a02d42ce85ef0006002c0be83f3033e272467789d113a6338c3c9941d114a165c045902d12a6110420187a919ca33743a0874d2c021a343bd893311da2bfa0bec5c319bd02e63c9941d0f9607d401081f303ee1c6438e872110ae563417483dc81171e4c045407191724d7a012c0030fa616742f7860d0a2a1e6481680b5004a4c0cab7893112a604f43a680711b7239a47b98b550a2a0d6467781990e222c9cacf8abb1df63874417842b101e2de4090859f1ae101c649889eb027a009405c817d0332065c971819b289e01c459c8b59069615ea0cdc199033a48841a58837217a2cf20cbcb830f1623da0bec93113d604f4ab78075004a25545828b0b160e50742f680c925c6101457e8f7b042a224409d88ab25be23d205cc93113d604f4ab78359018602e40cc8711164e067475092e31be502e649889eb027a55bc012859d0bde02e4971817d199e33dc67987ad19e905f61ac807502fa066c202840f139a50720bec0c306b2335468d840f1ef603ac4c140b98006009409e80c306b21d044f587990b3a17bc2a185fd1cd233fc68c8d23033610140be890b2b3e04ec0cb95390bbe004405c834482fb165c2f6882d105e22e440788bd270a50cca28414f869603b2012c025016b06141778a0b016a02245aa40e58b3a17bc96384b72522196413840b58bde4c0c0c282ef1416)) (q (ReplayFast.packedGroup 6 0x1b2c3cc879527b6194221dd4c106a61e6a21cc1b10d9a1942216c1b10c4a0cb40568411a7ee0aca1a7c411183a0d4c1a78ae0884303544da841d80960fcc06a80a905e90f361f083cc882330fc611835115d5102e62587d31899102661687d3185d101e57a83fd95ee1f4c575424183621894056881a84670904119823b234509068c1824123810de60f9837887f31e6c704420fa40246fc8fc8645202d05be2d582632c5102363668333028e0fe438a816f011a180c340820f26710fde1fb91fa87f30ccc98a43f7a1a631dc8de41af835e42e2157c2af03cd0fce166946087db1bfc40b43eb80ea07cc7cb939b020b041494e810085eb0bd486582f321910bd617a87ea87c3047408b909a86c30d8481181151fc10bde17b90b887bf354c6ab8d511ab6551c6aa43cba306431c8d1864323510696366868503490d1602294da842b478c2749088818313a427291e3068a479201cc0c1079608548f491eb0d6e1cc439686af068a478c32d87812a8222fc8f690f70072422210ac72d0e620f2c8f480c107be0d148f188bf211213a41f08c9f0a6e0854829901887c326e465081f30fa2328c6e888a50f621dac9ed43d787ae32821efc0c104ca1cb21eccca1190a0f5e3eb8c9e87ab53e45658a910fa62b1a083c675020d0f2e1e5872c879f10eca97438781660e1a1e5c3cb01820ef64ae87b0848f23e41de403989d200e42a682468797271c1ea80c10cb60f2c15081f30e620f5c1ec8495096a14dc10083cf07bb2bd457587d715e50f3e175814507b908067e7902720520f3c81082010d6e13a4325881887bb01d408b907d20b608e44cd941f212e113c15a43d98cb6550494886b50a7218bc47a945687af196caa0853325221ad431787b1077b4f6c4f883bc87ab099406043d39f9e409c2749020879b3f3c08d800685d70f347e7810d1fc10a8617582a0879f250c7e743cd8222045c82143cb8e5a03040258265073750ac3d84245848a08e48e04397893e23a217bc1111fed086633f8785043102968089027014a3f82141c84905ee0bd486d423fa3ae4094903836721ad03060608231047e0a0c1cd91b51b52479c39884bf072e026a1cdc28300ca1894020823f018208c404a8397831a4502141c23f203208fc8f581b12326030411a91b50486479c1cb91e10f8208c47dd867f05063ee431280ad0e62035400694bf074254bc2568af700fa326211fc23f20021892180c09b06020e6a11fc1b10c4a02b49fb823e86030634453423f81820c048d3823f20510c06180873086c70d8c802824523450d8e120823f20490c061e580c1056618940d8872d03a20f348d29005233e431c35b864b02220c041cb919d089e0d8a1e6c6250e5a03041598231036202b411f8397203e1f0406a867f001a52fc115951f18c10f2e06082b3046206c40a2872c8567364c11f82332011030631280c1056640641e1c041111606c2159c0c10362189405682b327ee40a2159c0c10362189405682b3053203540158041009a401481383e10d6e193442242b3827a496c02090050566409a1cdc18d22110e5e194894e830f061c795435da37a0d748dd438d88ba24ba1c3c32b2b1d0306396862501821cc21bec4e123c50d8608e811121a903061be80d900b607440d882990092464c8f5803107c2210495b9497292a433418791e1070e4502024c2990716012406090db234e0bec1b0803110b20f82060c52f109e4adc421886d07ae0304863438ba4164694297803107f20f82024c2990092467c8d3864b0d6e4acc2974049853206c401883e11082210c95b886f0a5e01248fb838722c90e261c4918286fb0df406c4389a36a0acc8e1437d85320df41c4838b236a460c8e191c521920f5c42c80c087170a640e881b107160bc4194838d232646948cf91a7233a1adc325844f25850e361788031071a0f84421886f072e0d860888360872f47a41c8cffd23d50e3686990cd21b643441aec1fd10b20d721c5c1b10cfe08ac006888a87130a640d88145236a460c8e191c507ae210c437835d2376447c1c3c32f015a073c2aa437d853209648c191c31ffa47121bdd52d0f3206aa136c31d0d9a096e16393b0844709b433f83172969020e33c825b0105002632a81f705a60194a5d837b0082216c004822286f7096c0a243798cca10aa193c06504b60c9a0ddc6850d9a140c08081bb1b721c521b8c18d03d10b7616e80d8868f19840f9883e868b12d494843278082530a060c11101810bbe33082d92005033632084e90199098632f92cc84bf2b8c57886f315ed08663bf84b8842b2bbc612807d192103ee21f870b01f507160e28c711902104c63141c598e6323c20e8c64838730fc57580eb190d06be0d78e0301ce03bc5b741af960634340758cd2833b066c57880ef15c5066e07380e91889065e57580e9190d05f62fd88a9106e23149c0417ba0b60ac4884412fa2c604bc88441359c96118c72441258006030c0648b6c81c3469c85082a523b502e69a98e4e80ff575c82d4055833e0492012c025162201fc5b5402580f601e46a8400ba2ca0c1c8984003826a02e43c987712b2e04d405c80e1000601540ba802500161f5c6f58a51149a33ac6618447015504d602a817505dd01560e180030fa6015207ac16b0f32150c2d187a1110a0e1c31e408ba3ae47cc18191c080ab) (q (ReplayFast.packedGroup 6 0x407a1b9c373092112a68d08235237d0c468ff91bd0622434a24ed0231f9e043c7f04493a416470c18791f4819b03348df446b885a482486b831323e511062209028872f01a4a03408582a20e5c04291fd23fe3ff4810408582a207f4329884b123211ac2499207093e0212249c409244a476a248c4a120410dce24d849d20490c7634286cd063a1c8411894b904560dcc1ca8017176636e44d683ff0e2907ee0fd848b021e123e86b8237218d122e8378237213911fe3208647234911d6884911f046e4582182cfe1060a4042184c3130612476a15cd3bb057111be8eb830b23e511ae813902911fa40921cbd1a5234e468c8028397233d119e6998d3b0faa34da15ac7b10e9e0cd409c82b5146228a43ea8a2488af17442ea93af296652d4032809902d612f4abc43f382a2108409c42b587e6222203bc07705690bb6176907c88a3428483e83072101102e09c837d8816002e30f800a83e307c4901837d213d10b6216824320523f84189901e885b469c863831323390a2e480822704520a2caf9862328b5054621681508897436482182bf218d0f3e8ce91f5057e425a1bcc2ed06f20afc905831121b104be30f812e845b0f3c18f8663045910b62168237047a4012042d20b240e46948ec90272386191c04244498c8e090ca008210888340443f88fe088774044814830d1fc110b68d19025046a4702005c00b223d102e216840b238a0c0c8ed442da3a247dc18391ba800b0014300952f0f9a15d4a9d4421aa1a14ccb16441da96e33046ba440b861e0c2c8d944098d6e1b6447e864d2345101e28986350a710fce972868b09160f5e247853886fb138c8fe4379a34e0c44863434fa0fa0afc8c142eda1420c44821424185da262a10ed1a1057e426a0fdd07d021e43220f8d56309ca138484c40598fde19fca5a90d9204e01642798113100d072e8df90090226432209cc139238a46cc18690c8827304e40fd830721b504e68ed831121950336902831121a900e606685f10f6a1e543c987990f6204e48f484550072367c0f887350a6a01d410e866506f24a4410491e30cd21a148da81cb009602c4118942a839747a484482a109d204040e540b1809651ac06c80d523920a6405486b90162433210ed1e7036218948c98439080e0694199962705e208748da90cd23c6406424f812283e300e409c80cd0be21ed43ca91e908aa1c749dd8fa323ca116c1be89b88397326c6218aef01d643320e2c59d0ab903360f8845500720334383870d0e020712066c1f108aa00e406686fd0e121c0c0e2c075111105be0f19140819b07c409c91e9007211443d8824123ce1cd40e5816f07ba0b045d4942b256a0714844804523c60334866416f807204e40f88451039647a412091e70f621d443a78777069e0a840b7843e869f08c432083f30f72472414c9225122a049c34c8693092a19c49b591b523c6093424f9018839709048f387b10ea206c421f86850e0a46d46d481ca848319e4357843f0581033680c80a10216033210ac235203105a60b49088840f2ea43d841f1827247a422a803908b21c2c38487b100ea28341ec81f1040e2ea499c8214840f36dc21c41f188b20f6422a870900ea28343a0870b23d208c40e5866526722edc0db91e323be1cdc22b864b03e2081c8f384e921120fcc3dc91c905321ae491289110c4219c412591b4840f116438486ed0e3a1ac48f2844909c20f5a0e5d1e9036218948c994612a66193414c91e303fa212c48c88e50dbe1b64270861923ca1c748f38695092a14e20e2c339089646d411e9018831f044c8664139831e04e492884d70b4e1ec43a785f10f6a1e543c9879900721b242ea85fd08761154120842b0a6a1c5434286810d06161430a81c5058250ac007881a838b169c3bb8231075a0714221934b23ea46ec8f981cb0c82081c8684139831e17c43da87950f2610ec3d880390e6a367c29a81390e821154376834f08560de43aa842d0812112209cc18f08761cd429a85f10f6a1e543c987b10072101c1bc8138880f06c431281a5040702b49fb82708273063c21d87350be21ed43c984070a6a367c3ca879900721b243d884390e2a1a1409c82a1083a102c61f41398cca1b3c40d84410406005c3ab95390272025a1eed4a318450b0616087b0831f1ec40c783dd08aa1d3c01c874908560d3a1eec4550f62063c3a780390e9210ac0ca843b08a20f1422a87b10e9e1d2421583dd0d0a05bc0d8841d054105be38286850f621d4439a853908424ce40b744218c4a15b444543dd88aa1ec43a78749085610fc0d882a100960eb421043c5989231343ea8c3e838727143ea89b2831f00e422c87090f261ed42f0870b08761bb422387350a2a0f741a98c8b190a32340e18c870b260f149fa4181831e06042c2443b88764eec3d8845500721c2c21587950e921ed42f88459a98211643eb87d5195d116665587d3195911560f981f7036111464d989c10faa2712227cc2d18461f5c6154449990632346428c892a8e321a223cc4b187e1f5c6244445a2c64574270915e888304041f982ea858306c41608430887f07dc3668888887700e438e834f0d5e10ec37e87930e121ffc3da85f107ba10fc0d882a104ce012ca168360887f4eec0fb9307020a0d8413393f90c4910ee01c87b11fe2101c21d85fd168217c46ed856f0f6a) (ReplayFast.packedGroup 6 0x406401691e723d2190401c80030462002c24a884d018a392a005c0390006517c948808b018a002a052c003027a3e5c0929043211242747e782eb05f60d9204fc0370092001c026c2650c49012601b800704620124035809f05320b34131804b0072000ca16804b009a080405281ed047d02968f480b10ce2479a04fc04910e601ae01b8007040606c2024c00704ca0122026d01920220bcc1af886d251650b40524049806e00cc01b800704620364035804d009247a40c1811d0e3a480a024c007006e06c435886af0d521a8405e804902020ccc366871d015a00e400184550f623fc43cc80d51396027c00a9521028e18f4384873d01160f9c0e78444817b001c01b80d900d60134024871d06c202ee0c791e4809300dc00380d900d60a640d880ad046203540248391232501360d880ad0d621abc05d803900061154118896d16d62dc45b987d105721ed406a8b750be601345b68b4f0946118c5b791e30e120122035c007006e036414c81b1015a1abc3548039000611541189019204e3cac79690050c9a03c406080bd0e621b34199806b1fee07a40f28615039e48bc4b7930707f102f6326871d03a240a481080bd03f903067f08361026e0302078c231201a00ac06a40c385ee450201bc0372386001c1b6813d04d609741a740a185ae4ef201bc0f1000e0dac1b6826b057e04bc903909f006e3e5c050813d046a37240618c42806f097486c909f06da04f41b58231234a11fc01b8269204e042c11a884d06f212843909202825f001c1b682bf04d6081c12e812e82bf057c80f412f9f2e04f4118876d04d204ba103c26b000e03c412e836d027a0dac11882bb08fe09a4103823b0e42087410a84a1109a00c4016906e8477112c02e847f0eda0de435b8107202e1eec11d42bf84d6001c12e8240855b3f3c156901084d7001c11ec36d01b108ee3bb83f881e309ac00340a18476124a040c10b014207a40f28175037a03c4040423b8c3e458a078c0f110061fda11acb3b00062b8a10ac2152136042c86a42158232044c821415f8c3e3fda097c20700b6057c09783ce840f401415f8fce84030bd4471403387861892005d1e92032479c8f18641093e00cc4264007801600e400384ca83db4a8c0f640d3a36a470c1c480d3230506466e8807683071cc40e890010715057e35b87c1061e041a069c0311fc50126312804d0091030638e90288147057c11d82392049001e10a800701460ef480440a3800e08541cd800b236a470c01c800300a6012c8de907d022e13a45b64007842a002c00380a3008a0e6a051c0a3047608e44e390248147406411e89c723cd001e10a800b077a00e41038007014608ec11c8f2b1e5a409432d871d1fee07a40c1819101a6125425a820081473eec7dc91e92032422411e91e70cb61c748f586b7228207a40c1819101a6125425a8125018215248f140078072000c11a83cd0472001c0518b6c846b00e400191e920324794844811909ca2db210ac00b0c4a06c40568215082246d210ac00b0c4a06c405693f704270acc10a9192815f18540f44085891641f2005c00b010a0b0c21840858f62002c0fb8085015e084c3c981950f6a113c2f085f3000635646ad8d571aa6164c58883490a4e24840628143213e41f4837909b1fe61934a5687212141084e26680af801602141f982350f2637447c187b52aaa0c642e583d900060c142bf80af1dba3a2c7008b6d1dbe084c29091be87b30fcc0fb87b1032a0f6418280af815e1caa1f9c71f056908d611a830509a508d60428235060b1ca415a423588b2000c395808b015f07c423d84a9266e028c11a91a509ca41ba051d02709ca3f3a005c085048202bc00581f30f623fc42669549032a17cc2278bb700061f6c6ab8b111ab2354c3978d4a8017021412087b112ba002a045cee31dbe1f44770400b810a09043d88665015e0da406780a303e60c14005871f0e421ffca0f808b0c3e447a005c00b1f050c1604282410f6219940578369019e028c0f983050e3e1c841f98491041a131c006800f002a4aa4081926d088f1c1444443f388b2000c045907d201246fc08c830396e62dd43e88b7081170fcc30f8303047a022a1f9d161047a3fda182c085048202bc1b480cf06fa028e05783690532021412087b1019e257405140cf9fe21ec40f9896f07e622940ca8bb7088e1f6c0018df91c0a381c59d872f1c01028e09c871f0e42239c18291c320fa46cc0e59009237e190401680a30d7213940674305847a0c121f9c3c507bf000c6f240af8fca02164d7808529a61ec2042c4c9010a1c8438f86ed06de0fcc3ff86fd0e121c0c05788890042004c06a40afaa921ec42f987412a660f7c05784cb089d0f7e0a884c7089e000c1ef43f3810a1c7c1f944d58b56244c90889ce87e7133415ac151015f0dc423a408587e613241b784d50e524d5c14c87b10ea254cc04280410842035415a80af0f2e1b4a26ac3f309a7271c39544cd87ba132e0018d3e87e71324265872b07e61e4caaa83b487e70fe41f9807689970dbc394850b0996133435395490f2637442e586d3260e226c01080d4899b37449dd8a028997102c1fc44c986d20362262c68528a61314115419386460c7c0c944c5802e36e45d944b98082549a254c4a9204512ae03481468923199c029820d06da1ce2181d0110606))))) (q (q (q (ReplayFast.packedGroup 6 0xe400181f5008e00f4019839b001a52c2023c24f097e0114a934033860610c414488888017001c002872d04b2002c0198007000a1cb49dd8037828a0cd433f81f525c2507caaa83291e95002e00380050e5a0964002872d2776001c0058033000e001401c80030e5a1cc40a28335064e19fc0fa80d913960a24a5f827b0c7a151c01580c303d207940b58603095a0ebc35a402b96e22dd43d88749005500ce002872d0063001c0d8824f117d00ae3e88b728033085424e4005800a09440034005800a001c0188317003209b418e868500c613140d283390e42427c115902709e243641ff805700da00ac2ed808103a90066002920b000e00c459791a51f7e3f0418b836f05320b1c00c92070e5619ac050902700920194a5a88ff0d121a1c015817100d601bc00784bd052e026c0c09262805707948b14005800e00c418b8005063a1a1426280770456007421f4005806600c40038317005601cc01b8005070e2ee408480b30c5a1a243438297085e498c0d381e90c2a0e542ea83e6800b01cc01b8031000e0c5c02395dd002e0012023c073006e00c41638019000e2cbc18b804d099a0e64235403780620b1c00c8007062e2404a5b82270452003403680070c46074c39594af017e17242e59465140e144c20385390b5a0eea015c0310066001c18b81f5009200ac1c38bb90956188c316862f0c62588c93181e9075e1ec407a8756805700cc01882c70032012414c8007165e0c5c01594b504563f3c8028f2d20523cac81280172bba00da015c03300620b1c00c80490e560a640038b2f062e18b43448687044a0164035800f0056011c14b8baf03ca44248b2905b22ba1adc274812c80d7026404a84bd02d63ffc3da94af0b9255e202cc03300620b1c00c80490532001c59783171f9e401479690291e564094002803780b200dc42540598062001c59783170b8a0e64095842d00d501260038031062e074ca5b94b3044e08a41458f2d20523cac7f0806d0d0e54ec0358313203e02bc8204019800e00c418b81f50cfe1fbc111872929623d2c19a800d002e0064aee8285007608549dd8fd728ca07c4577800316d900ee81190291fc21274279825f00062dba019c00700620c5c1b74031800e00c41208249011a0da401d808d06d200cc0038031048247640248fbf1f820924905872b00b2409c05891d9000e033c18581d923e901660328345008a029404c4049a13e09243f7871f0e5243649059203021e012414c836900b101263948249027a49d40f8812515dd00ce003803104820924019832300771a14115800d073500ce003808d06d200c41208249006600ec0588bb90c5e52dc3d88ff100920e6c1d7952103d205c40ec81d6816309043958073000e1ec4a57942b001a014c115862f0d1201243c184070ba604aa024d42b00a6091a01dc08d000e00c4120824906d20124022803b0c460832024c08d06d200c412080b10092033a058c43b019d023600380310482092404686650f61023695f82408067001c3f783350066001c018824104920da4a58800d2c1900ce01882410cb6001c3f7824903ea04f4a6f927529960c7c18a82ad0e5207c410a8b7f17061f545b64031800e094401980d923b20b5c8d28299000e0da4046871f0d0a018c3908339240e08ac813920321b2015c10880310486128408994c6811b0da416b91a505323efc7e0800724160234903872b0cd6028481393af09720296a5a94b302d612f450340a1848611243bb80770322027e3b8860a811b1ca402c92028067001c1288033000e0c8c3428079939608aa024d01100f240a2019c00704a200cc395800700920c8403480a9084252dca9e841d014205c4046804d099a027c9048243234d027e1cc846f04864624185919c811b001c19083970bfe2ee40fa8187202240a4503806b00f30c2c0af406b87f21e0c3d8404980661cac00380d905ae0da402493af097252d4a59804108ae05ac25e94af0f6a17245034049800e01244e58005800e11e4002404993960a640248227045619a4026806b2412469c22482430eee01da035c29900d6435c86382431ff901ae184830d07324742026c23508ce0f141fc807900060ebc5df4049888240a4431803792321022019d001027a001c12a83690017272ca584007806e001c005803304c61892019c00b000e00cc131806a806700dc003800b04ce00ca005c00b006e46d401c9009009241f408b80ac809300dc003804904e2012c00591c3201246d4118946b23660d9ca1690c8809300dc003804d0016402401b91b50072000c003823104ca460c069838902220474864911f237e034438e81d106ba471201ec2eb02d100b62c887f8801700dc0248625000e098c04f8037000e0124150872d0d9a1cd43128039001600b41d8803d0a6616ac05682eb06660fac046403d83d20a8439686cd0e6a00e400184550a721dd4223402d800e00dc024809f00161894118803905421cb4052820505321b3439a802d007a14cc05682eb022e0ccc1f5808d20b616b40f440ad80062d1a01ec03705421cb436687350c4a00e4001845528be4a4429c83d5011650a43828209263e0bac1fb8b4f08c62daa016c23100720a8439680a505321b3439a862500063f3c812803d1fc250a419983eb0a72022c04684b307a5002e312908900160ec40f491408017) (ReplayFast.packedGroup 6 0x11e34584af07ad01060fb9405052a2cc4079800f0046010497284af01962b4a01fc03100da00ec002803704e21ba4304813d01a60dc482d403b80da00c403784cc8063001437486e500da00dc36381f70e4e0b24042876f00620dac12d86d102fe143c00792d104d20064359803b046a0bb40668989062100c6002803700da016c0fb80850ede1ddc16487270dd20dbc17883190132010c0188049007e01348df820f00ba4352018c037000a0b24018804681331c9c0a88019007e012202dc1f7010a1dbc3bb82c90e4e1ba4169860929d20bc418c8151009200fc02681cb2046016c107408585921ba409e86c7010a0dac12d809901a60bb2042c6e9027a01dc0a8860901a60212036c005006e01b406d946b24961c8c05e94690d5e030a058c11b021a4352036c0d500da00dc05880050e4a1ab4357830081ab01b413780050e4a01b403b80050dd200dc30480d481473e647dc82b11e9901b601b80a301b601b4058c6ad000a1c8c35781f70ede02346a980b12aee355c9d18d5081b71c9400240bd817a036c8f283e12045036e08c811b203102f684483e11f9d028e00287230e4a001437480d901b501fe0b7807f08ee2d3a04bc6e910a5012e0518097236900de05e8005006e012c374813d01f60ec407a40fb819e001207ac1e90c3503c68f184e323c9033e374943c817b00dc12e80ce8143098c1054097814609148044067a09642642a690a280c70f3480c908902324792025c005006e02f40338097009607cc3748dd1027a2814031807512de03f40f2861a812f019c05e8335012d018e0318451053e0282068c0050dd204f433082e3041601dc02280d3211241f411c8fce80cf0014374813d017a019c1fc806306960d341814067817a0cfc00280670dd204f4068861a81b71ba409e845901a6000c8448fcf07c20c0a025c04b1f0d0356374813d08b2034c001908906ae0c0a069c4590006032404540bd800a02f4067c037000a0b64a1e40c38606000c22c40bd86d6102c04c40a1a3660bf48ed4097800a08041a080a080cf08041a083f88083025c29c80670a2500de01b80bc800300041548f4c806f001401b836b01860db409e80cf00820df404c40cf806e0db400280c306d604e404c813d006e01061d881e9008102661fc80990791032e3459014818708f401b40c1940a374205ec0af000902ee3748004815f02040f740a5a346427415291d680d746748e882a5212d010656b905a806f00dc0358041015e0b9202cc0a500b227ba058c077011a1ab46ac8d530a463542054c0a9027902be00286e10dd21b9461a813d28c602949ab846700c602a61a6834b1621029603b9307032102866e88a05013328a451287d71459018e8da91c9060e47aa020c005006e01bc391850b00da01ac37086e900c604f410093e30082518c06b80990d5a1a7c1fc876b1ba1023600183dc80d700dc03582e501070014040c6e901b101e634e8691247d01be11991b51b52479a036c213056646d2035c005006e0d04031c6e9027a4f8c054930f04260a8c8c1405993ea1f5c4fc4037806e001402bc6e906dd00e680a923e806f00dc19282f1000a1c943938369027a00e465d80770eee012401f804d240241cc8df91a10c8e405c10d805b2045013602689f51ace1dbc292851b1ac635b424489130b56010c63e404d8faa19f2024cd591622354c6ae852723e21f049024037827200dc002803908ce27b41e44047891e432201cc0050e4a0ad201bc139000a1c9439380392192436c86390d521ae19d43238237006e000c01f8c2b0faa1f5c29086f929921a4a01bcd59006e2c4201cc0050e4e1c9409c8031007200fc02391c52412469c90281230a5214946b340478272011c8df91a123aa480402e86bd0c8e405c3e98106808f13cc0238d6d2656359c2928d62808f13cc3ea87d70a521be448f812710a21a64a4b91c0807f256458d87d507922c7a01cc1391ab22c4401b91bf23424754900805d0c8e405c3e892050d7a041a01bc5271aa500c600287270e4a054428e803909e600dc01881fb08ea06340f3809b01f640d45c487d5170900e68e29209046e469a01bc0050e4a1c9c28e8151006207ec5b7932b019611d2018c0050e4a054402084752c2a005c9ea402b80fe450200ec2830555002e1b191932032090c8f34007800604d42a74005801600743858709000a00ac39a80070d0a00e40018047037600c455480db007e08ba00ec00500561cd4003800b008e06942998501009206ec00e86850072000c026824d28d600f44b68036809b001c0059493003a1a1400286250872286c4e580bf045e17242f983ab075a0e841cf85b0808f00740028047000d012600e80050016001c1968047849606c200ec005000e002c00e870b098a0b02018c1e5035d0076003800b067200143428039000600c4150832d296a08ac01e801d006f10fc1814031800e002c3428031065a01e2018c0050362012c002839b036100ae00382590016001401c8003000e0ce401882a10c4a0cb404186cd0cb6131401e802b254100c6003800b000a00c438594b1098a0034b0681b08063002c38e80070d0a07d4018832d034a52c41ff801d0b963f5a018c005006100ce1b080bb2031002e00280070e5a1cc400582a10c4a093c32d8145006e0cd400380050542189412781450cfe)) (q (ReplayFast.packedGroup 6 0xc7c00481f5000a1c9c1b58369003204f40248193294250f400c80a520e600c403580e1048612843e090c716fa13cc9958b88802300140408005002a07d40088049008a1ba4019813d00ee011c1ab80c72111012601980c2808b005412b8015002207d400286e90066030c06c803c80671c2c00fc3350181004600286e901b2001400a8009003e00cc02283350dc21ba409e81f50dca4b94399806703de028c7a1832900961ba4032809b114602542b885ab2a6e00442c282af27fe0e7c0b9404580ca0cb4a6283af14260d140f74033800a0204019403f808a463c24f803e806700cc00f8009007a00e619a801503ea001437480c1294250f40054033803e002400a81f5000a1b04342832d066e1c64385803b0066528400586610c7a198436086e90099007e00a8257000a00540fa80090442007c015c733066a1b94370842900ba20d42b985ab2aee101a00fc0150442087c0fa80050e320cb419b803b0d821b943748823009a00e400f81ee801300540fa80050cfe195403f87250e2e1c8c19a80490d6a020c015803305c60024a5d84c109620d0c1d283a70dd2208c09e85471f2a1612024c0050e2e0cd4392807f0caa00540fa86e90dc201bc09e80790b9e02141d7943d03d209fc0244085802a07d40028717066a195437080790b8e19fc411854700fe0862041c0c1018501fe12c8014808b011480c406f8caa19fc0fa86e90dc24054411820925ca1cfc06b94bf06fe0e8ca75405da02a26aa025c3af0095016e7cd8f4f1f51013e04f8dd0809701942d787e8806300c47e74045a0220a6c802403fa33e00fc8f14039841200e40f594150701010612593e28047092c00ac083000a008c38d804103de005438586010d820172020c0050cc20104022805b04c6010600a800500461c643ff87090e161c5c38d86c1017a012c020827103de256402781051f2e1b9c983404f802a008c3858b0d0e122c5c58d80050e321c5c38d804f2882245c05493e915f1013e14c8b15009d010600280230e361c6405e80150ffe1c2438586c103e61984983941f00de041464e8041046901be00a802303e6001433081b70a8e1c0c38c87ff25c21c6c05e870b0c021b043748235040201bc0d5405d817604f402e82910da2028c05b879f0bbe01be38581f70e321ffc37287a7283e34f494440678cc2018e022805b8dd2082a027d1e521aa480463b91be805700ac25f803c8083447c8a082f3226100c680882a5200900ae01880b100b5005600286e900560014011871b1f2e010400a4037818e4fca00ac023006e001438c86c10e2e01fc26a813d00563e5c037866103e61c6c9e9876f012e550c031800d001e00540278103046a2d3c49d874900ce544c092834b15d501fe0028023006e04f40158f9700de1c6c1fc813101a6422483e82f3210101be38d871700961c6436081ef231e055c138807709aa09841b9806d9aa235943ea8d62806f0014374802300560ccc002871b006e0106020866100dd010610d81ee806f04f4011870d00ea1c1c015833306760014360803703e619842158041009b07cc104803903d6505492e83ad257d0106002813d008200de00280230e361c5c025870d00560ccc38c815704e201dca47804d294100ae00286e9000a00ac330806f006e001401580230e36025c9e9800f007a05fc1008234806f0014015866100461c6401d86c10e0e0d1c036803700df01140504037800a00ac0f980230cc21c6401d8707066251ac99c87170e361b040258037007a030c04b92e5202a00e41d8804f0f0e173c168806e80db00ac00280230d821c6401d8707068e4ce40f98661041210ac38b871b067a01b404b93d325ca40540f5804f008a1e1c1c9925d0b5e10cc037c1e900fd01b6015800500461c6c068826300560014020c0230e361c6400280c327a6018a015c00500461c6401d802a807f0a6c8e9403b88ba117c071402b800a1ba409e86e500461c5c38d806f0e321b0401580af03ee0b4c1498f430146424400780530f4e519414e803b01a601049728ad301e247948f1849b08f900ae00286e9027a1b9401187170e3600ac13887190d821c1c03681f70856082404283ad07624b9480a81eb0f0e0e0c2bb8609007d02163748271008e04f40618609018e00c6018904280db008c00286e90e3603640f7402b8046001438b871b00de1ba4015806d0e1a01d401b406d827a01bc1698f430146424402983dd0f4e000c14e8d53019200ea01bc0050dca1b040fb807725ca1c6438b83310e1a1c1c80a80390f0e173c2bb85af07ba09e40f18003291e457a015c00500461c5c38d806f0dd204f438c81570402119c386808d291d008e0028037004600aa02ec17f25c654da02dd0cd021e4792011c1f701821ba47c1802308be0e34197817e80a71b1c1bd404185620f2a01fc371010e0122018d089022a426a015c03f0462010401b800500620b3c036946b0c4e025c007804500a605fc17883b103d200ac82d8ff722c2447c1f4915c808f022c73487d30faa3c32020c03104ba00fe002803728d200c201dd08920fa190c821403180da001401b86e9027a00c401d803f000a1ba4138860907621ccc37286c703ee01043cc8371008e02cc0bf832f0092085c0b6935b01fa024429c404982f605ba023c33525ca011c80a878715a61ecc2b98dd70a71) (ReplayFast.packedGroup 6 0x120c268840f01d6184c27b400f86b256440ce800e804704a4650401b95de3214002958919360a641f78359080617c46dc92e3120a31a462180ed1829005e0cb8c8d15d631946418c87007a00c2007c4531022006a006c0d911a204f2002c00d000639540068003168e0014006800f003a49440f083ef075e000c715803319c100460018e4d11863382007c0050be200344e48d9f001e1d4406e828105ce12dc20182df0ed20ecc3a884b726a651dc02893792522135c29a836d196a010c072400f803a272404484d70a2a17c41f78535001e00ac0128023002e01540084023805614f400180c50976008c0d98ed51d5a1e2401f8828804b17c400183ef0f32100401181251b15008e001802b091a06cc5f18ed5105a20bc26888d7117a05da00ec0031c95003e0018e4e8017162c005400d98c22b94629800d000a135c29a851518ae007401289c910fa31641f78047027a10040078c1913ae31ea007c039075e008c00781170216184c04e4047818e008c60c8419008b03a47f288090035008e2f484630b16002cab3807d116e008c1d88c0480830ec46134039889a03a4607840d0071009600e84d70a6a367c92885f107de07845cd8025172a100c206878d0dd201045c8807d00722e743a884b707661da416f4041875a1abc1b68b930e5a1d8437687b68073162c231800b089a4cb408684df1169009600e84d70a6a2e6c28a83ef0802037409e8b9d15a20d642f484630b16002c91d807d11822e4444c83ad13322e4a00ec4d70a6a367c28a8b971926272443e84d11826325420c80e90a7a17a47f28809003604f42008c750f1a06840be401b818e5742006cae518a60014928817503c2135c29a8c5707de0094020859900f6100c00d8751001a316200dc4d70a6a006c62d807b08c6316462781610071006e374807b0b32135c29a80750a2a17c42d385fd0ed205c41d6801b0e821d3c3a48045137a329463d8c29081a1e341ad89fb08a615ac449921f115a0074623404580f61664231801f9062007c62c4043834a0ba2012c4d70a6a0fbc20080dd027a031c1ac80410b3201ec012882b10124cfc62c800b013a362463640419b3e315201ec5250a36324a01cc59913ba4cb2015c00302822f2a002c02b000600145a3402b800a2bd41fe800587de001401580391dc232344e48d11118601c47734039805600140018caf007a32a44e48c1b083216a45a085151942367cab78c97194e120c0748fe52ad620240b193a9007100f600189c9183610646508c1b1b3e01c464b8ca7090603a4ab5844d02c601f401ccc6f075630b2015c005139200ac1f78c531c96338446180711c9900ce0cc8656800b00cc5e5803d006600141f78c53007200246cf828105ce38e40cf956f00821e3472a404186ee20a406285ed1c9201ec79084171c9900e66cf8038807f067c20b403d8066392a012c07b2ab90076991868d2c010036a8187df08c204ec459932c800b00cc5e5803307de10046c58e4b018e03643cc85f10bfa367c62980390012150c2ce902d0db655bc0c28281096e069c3d4800d000a00744c8807b004a0dac76a8dff04ee3b6a01cc1410976392201bc00318bd00ce0018c5f0057000c01540318906165c2fd81630eb616f449e402b8fa63182014c1a11345008eae587c11fc9007e81b932c803b17f42a18029001a175a00cca89000626da00bcb6100062ba200acd090006304a008cb6b00062bb2007c0030832104c606400d87b6233a005c5e9110100260558c88800b3f1c7ec82a71f91000600080050012005419086e906de002412880148013001400a80010012002c007800d00d252c419c87330dd21f8421081ee801b2ee43118062801700540048001001e2ee4343806929620ce40fa8005009e003417182d300160644374876f0e6604f4a74803f280e14cc036400f800a020400080150656002400280cf03dd003600280150002002437487e1287a07ba004c0150002001401180af0dd23fe2000c01500120004002800d04a6015a006c015001200040fa8005001e0034a5a86310d0a013c374813d0106011c1fc801d05a600da007c015001201940008005001a52cc1d780671426228c0f786e902fd003600a8257001300140048001001e015a004c00f000a1b8437486e50012000400a800d05c630d406b94b10456002c3428058801b0034007c0050dd20364004801503ea0014007872707920064061400f801200540fa8005007a030c00f803d0012030c00286e9027a000400a83ed0081002600286e901b2002400286e900020dbc004800d800a000400a803d001a52c4115868500710036374800d002e025c0bf81ee8013001437480d9002a094435780050dd20054004873304960eb440b81ee80131abc00286e9027a00540fa86e500021c640158689049607bc0518f4302fe1b44029800f28ca101a000c01500220c8c0fa803104a60cd4032822d000a0bbc18b831f000201243938369027a011c06c80c7213601ac070851b0a4e14943e0803326563c4a000c011002a00c4129800903ea001400093af097216b41d787270ede074c42340018022001401882ef002a094c1918335062e00240fa872706d21b94370876f027a010c02d80010096026c2d584c30d1220d2019cf031e0a1f4c76c40318062001416e8010806300540088323062e))) (q (q (ReplayFast.packedGroup 6 0x31840038e7a801b23cc97388f11fda23bc92a81990282057491588770369001e00680070c0a000c02981a7001e004c21b81590f3e36e4971929d051e50843b58709036e04cc1c2846d005e051cb108061058a0b2c1da86a904e1003e00780031ca900360078003001a221c72a400d801a003c003800314e200cc757400f8c0a1eec313800d001e17cc00e958b0006001c3dd80150b46150c0b3860328ee1d449a9845b0296009c0d387990052177c3d7805f03ea00840f9863715121ba426d86ad0762149c29989ef06de11c2013c00314e2009a00ec003001a001c3dd800f0c0a00743134015802a2d844b58028803b4d4c0a69477006a29c49bc804a802b1814061400f8f761814313801d001a00542d680ad02ce180c0018053001e2a34547804306ea02fc4638e050b920ec40228d57202a0d440e683a91dc9010e001800d1b16010c4fe8cc50762037c77280491aad010e06c80c50a4e00340018e05069a0ea4772853301260dbc847400f801a005402983af0b5a02b40b38603000628ec51f8e2b0086362c1ba80bf118e0f7c2e4800f008a011c7264043801a00541d78003003a02b471580530d5a149c2d6804307be27f466283b101be013469f804986ae3612021d3a711f6204c001800f127218cc7264015815a1f440018015003a4ccc47888ab0d36010c02a8eec808702b400e8003002a4ccc478869b115623bc99f852700a6003402a80491c0a27f448e80df0085012600180ad003a005499988f111561a6c00680551dae23ec40980490762355a02ac0c50006392409a883109de48543a086d50b821ec41f786e280a7001c027c0031c7101360018e4c8087000c7728e6320163b5a007c52101d61bcc9d388ef267e250427c85bf0085001e00380031475001e0018007009e056c00785931ca5003e302804d009e001c2f9954907de02b40cf800f0039014603a87ff02920cd2027c00d000e181402683bf0dd2189c025c5f302ce4d4c3a89477075e1ebc22d85dd031233241aa81d4800f181402680ad00a21ba49b98006801f2eec9994007833e179c0018e4f147a28fc51c853d0b12001c72580c50a4e1b8c99993c5009623bc4788143027e3934007933f1156105c2688cd12ac24fd43c78791078e029c23486730909001e2c485e70006392416a88f11fda1a6c725804f000d01463028627015a067c00685e7000601441d786ad0b5e0efc0b38e4f147e395429e85890f1a014c7268cc5279a110c047818d03b605b407b40538a42181c47795fd1c95014605680030c0a0134374819f1c9e392416a88f11fda1a6c09a8e4b0bc6013e1bb8741278d00ce2d781950eca58440198786809b0efc20181a90001012e40e925f01be0d247f9402788e617cc2a186ad26a61d44022802725e220d2024c3510ced009e013845b28ee0552022c76716550036302800303d22d1c5e5800d0d8a3f7c71c819f076e16540018045009100360018a3b17962d1c30281e90c4e0114025802902a6393c725800d08022482025c0031796181431380450b2a2d1c71c819f00934f147254047839a4052022c0030276050405c40438ec2109c678403f8a36011201ec5ef038900e6002894c80671a740b240318bca1462014c487037100963d1828c8047179c00a80230c0e4ccc2918b6a80472db416a8ed2803714f40a081dd11ba125c0bc40198b9a3e0a00bc9c100062a4200ac5892955004e0fc81f7005e29c2008c1990b49003e7268b4701d63792002c0131392001400783ef00220072009c00f0006004c0c28e4f001e004c00b83ef07f6000c68883e317d1004e002879312120edc0078003002a362c00287930025005e3bb8017001e00141f785bb0021005e002958900ea003c0018019002e04a47704017801e000c5f280052b123b743c980171cc6227c0c28ed312124dbc5b68e8b094e380200bc00f00061ddc002879307de0f8c685890902ea0eda00ac00f07de001414c84031b724b8c2f88905002a0046ac4800300222d1a00acd9f2b1201d400180191dba3a2c7008ed31a1604a40b180ef084a066477081c70eb6165ca0d8b6c801f00143c98017001e0f9409e801b1b3e009401880150046004c64b80e9191a31fc500938a803700c409e8a0b13921e4cac48d9f004a4dcc00d8023007a004c0148c8c802717c437487af268a135c0ca87210042004c0f981f7087900a66258b9f0e1e325a011d58900ea26dc011401b98ca31a46358032802f2b9400d800507de1ddc3c995891b3e315c01c8029182231cc6438c830342005c3b889a28053315c01c8d9f2b1200a462c8c551816313c42e8c50805300f43c987712a3e4c6caaa84050dda00a460b8c79188a06840cd82bc80531344014835301d624a42294029981230f40148c4080731ddc4e485ba8067319c5c98c3b0906232a00dc3e5001f0a64201800525c636e4007958900ea006c2f889050c22145400a8025006200cc64689b1025100ceac880448063562403a895102522bd2012d58900ea329c4dd8128802b562403a899f0252306a007c299080600149718db9001e562400d8aeb190e319461f85f11b3e00f4268875b01d6241464192331822165c2418163084a0ee2007c0052b12006c14c83ef080617c46cf8db925c624143088515001e2b7c11a8af1029e2b9a007c359001e005460b8c0d1812) (ReplayFast.packedGroup 6 0x38e4725828719c1002e0008e530b26001400a80031c962c8c004c05319c10016001800118a60014728800719c206640048e4d01d2392cae3800f0ac64e4a004c0011c96000c002800118a6394400381e50a4e031400485330912493483094790aea16aca858626801300046298003018a001472885270e1a001c67081990bce0034724890f11de23c492a88ab001212042b481bf01be144c2e5803a801300046298003000a39440038ce10332179c724890f11e23fb41bb88fb10260314293800d003a00240088b7925c634fc313876f07622272004c001000a394462980030bce243c47988ad0b22149c006801d1b2e0114396868d2776572400f8d3f0056393a002c0190002392c62980031c9a367c00285dd0012338400980388013173c0008e4918a6000c72580c50bda00342e181a703462f2c71c807b0b32248c4578e4f08c246dc1738281283223d40e48fcf0fc63f441e08fcc800b00047268e4b18a63924002800913923382004c483000600046c382db00fa058c69f83ab1c5500160008e491c9a314c0018e4b018a17b4006801d179601ec2cc8d87001622bc6708e4f08c2150c2f782e7050223d47e782f9002e004440080431b2e0114002800900521a8401e4017801a17f4219802509b6503a001cb470003000c5728003002e000462e401780a2005a000c0170f26000c0008c0b003a0034ac48c5918ae17c401c8027004200fa00bc00318c21f5401840018006008c627800d15ca000462e801718ae31843c9936f2b1230e462c840f01d600b40239001018e01340089043212e09d40249080805b000c0008c5d002e31843c980388003007400680030c0a1f543eb800118c2317c44381950022366a011c0030046000c0168031802e3172016c0030faa008e5058c60803f16441c74005800a012a00bcd9f0fa6000c62f8035000631540018c57002e1f4c01b40178006316c2c584630b4e00b4001801d1682005c01185350e8201ec00f40238b16118c2d38525000a17f42f88b412a86494400b85350e821d243a78831004623643b3925300624cb42528b9b090206347988614806301f40188041173500c646c88bd11a64cfc23185e92ace042c04e402d80062b92015c6a10011005e2d38005002e1ec499487950059008e01680230f69006e0a98c53168e393c7258e49026a00ac29290fe803314d4386801901fa01c200cc5110a1e15cc9d94011809a0fd41f88c52801f4954477883b25fe12642af8fe6801b001400680190022015c003804f0332003c1f78db91c560f949718de5003656ea008c019003a00c4019800f00320f9472a8057000e013c0cc83ef002238ac794801b906e3fb4aab8e4a8023003c72a80571c9e1624003804f033217d41f78769075e2f2c0ae8011073a24d4414882d0f7e1d0497388d70036015200cc00f0032013c029c00718a5006600780531ca6164c71c87d11caa314c13e879300321f3c715816308361ff428a8d970e1601143984019801e37940298e530fa239543c981bd0032003c71c841f18a6014c72987d11caa164c02c882524aa23bc3848e4d0932392a02cc00f01ce2d1a029c00f00be393c02c805300b6395421183ef18a6179c9a9813b126e070402e405f80b2014c0078c530342003c1f78e4b0dc62d1a02ec2ff1795016e007802f8eca00749ab8dd3005e1bb47268e4b023e392202cc04f000e015e0078c5280ab2b4c7244053801e38e2018c0050c4d003e018800500a21f5400740518fae000c62f801d26ae1bb4b08802f18b2315408f8c568063000c3eb8c5f006200540c580528063013c001805118a206843eb8c5f00a6000cb088c590062315a028c00300a2014e3ea8c6080a3013c3eb800318be0fbc94c8db907ca10d46278015069603b4b088c58809f0014675801d19c21f543eb8cef19da4d5c01796110dda338c672811f19cd01360278c50808f011c4754009801204f2025c0f90279012614c80f2808f0a64b104029805204f201cc039027901161b4813c808700148e687552a0500ee26785d9260100d6002875128ee473425b401384e60f4446180e910120adc9a740098012004a019c00903fd00be004863e805b0024411402980125802013c0092a51008e0048208802f001494f401587be30e2006ce5100063172004c00d08b600242ce91b711ea0624232400d801201d42ff86390a8a18ec31485f300461e4c0db869700a203fc97181ac801301d422f86390c7618a40048015063606dc3c98f832aaa101400b800d0006001c52f8a8b150e27640b1802c801b00344e187d7136500560118009801a01d4ac485350be2367c5a085a900520054004896d20ba009c4d98a8b150e248c539401580ea14d401d80df004e26cc5458a8f150e27649158141002900a600680031161008e1ea800d801a25cc00b400d801a01d4b088a9500062712006c7d5001a276400389b2801b008c2ca845b0faa25b4a3b8a8f15164ccc00689b28047008c013c98f00062602011c02724a2116ca3b85af00ea17fca7a8017005200bc00189d914be00cc54a8f2924aa23bc2da80228067584403a402f804e494400b807513661f54b0889c48053009c9288017135200a2013c0271352077c00b8029800e070a013c97303c900860018c0b082a30e200eca3b0006269a00ac5b7106d004e2f986ea801f)) (q (ReplayFast.packedGroup 3 0x54629800719c22c8c17f400f801600042d3800f1c9a14d45a0400f9b3e001400a800301d600047258c53018a392404e88c5119a22ac4098cd108c204d472791b711ea04ec7c582e11796077c670400b8002314c000801119c2001400a8003001e3934075800b1ca2392c28d80c504e60b846c38809116e04ec039812119a20d442308d3f11ea393c05a81348023001400a80030002003c72680eb001639447258c531b3e27247248bcb013a01ec59a88cc801f00040058e510022000429a800d1b3e55bc00740118002002c0388e50801f2724aa1801a801700040058e2b1ca6164c3028005002a000c3138db91416) (q (ReplayFast.packedGroup 1 0x5740058e55273e495447793331c95002e000800f1ca200bc00540078002392c000800b001a0074003876f1c9d001e000800f1ca21624001800b000a) (ReplayFast.packedGroup 0 0x2003c72880090002003c72880071796165400280150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32660 : (runProg 6 (evenMask 217) (s32660,get4 s32660 0) p32660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h64 h72 h78 h90 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R Z6776 u16 16),(R u1 Z3 1)⟩,⟨(R Z908 u26 26),Z4324,Z7782,(R Z908 u26 26)⟩,⟨(R u126 Z1554 126),Z5050,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5543 u96 96) u102 102),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z162,Z3575,Z6962,Z162⟩,⟨Z1067,Z4544,Z1067,Z1067⟩,⟨Z1784,(R Z5147 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z5655 u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3773,(R Z7293 u16 16),(R Z348 u72 72)⟩,⟨Z1158,(R Z4772 u72 72),Z1158,Z1158⟩,⟨Z2028,Z5259,Z2028,Z2028⟩,⟨(R u120 Z2817 120),Z5806,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z596,(R Z4052 u78 78),(R Z7393 u16 16),Z596⟩,⟨(R Z1301 u90 90),(R (R Z4880 u72 72) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2239 107),Z5426,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u92 Z3093 92),(R Z6252 u16 16),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,Z6849,(R u65 Z29 65)⟩,⟨Z969,Z4376,Z969,Z969⟩,⟨Z1587,(R Z5077 u78 78),Z1587,Z1587⟩,⟨(R u49 Z2505 49),Z5576,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,Z7006,(R u1 Z195 1)⟩,⟨Z1099,Z4611,Z1099,Z1099⟩,⟨Z1856,(R (R Z5169 u78 78) u102 102),Z1856,Z1856⟩,⟨(R u120 Z2661 120),Z5692,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z377 u16 16),Z3823,(R Z7312 u16 16),(R Z377 u16 16)⟩,⟨Z1180,(R Z4799 u72 72),Z1180,Z1180⟩,⟨Z2058,Z5295,Z2058,Z2058⟩,⟨(R u120 Z2876 120),Z5953,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4124 u78 78),Z7455,(R u45 Z634 45)⟩,⟨(R u92 Z1395 92),Z4922,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2271 107),Z5449,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3150 109),Z6402,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z6889,(R u65 Z62 65)⟩,⟨Z1002,(R (R Z4434 u26 26) u90 90),Z1002,Z1002⟩,⟨(R Z1619 u96 96),(R Z5106 u78 78),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2523 49),(R (R Z5602 u26 26) u90 90),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z257,Z3679,(R Z7064 u16 16),Z257⟩,⟨Z1115,Z4684,Z1115,Z1115⟩,⟨Z1883,(R Z5214 u102 102),Z1883,Z1883⟩,⟨(R u113 Z2708 113),(R Z5731 u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,Z3880,(R Z7334 u16 16),Z472⟩,⟨Z1197,(R Z4825 u72 72),Z1197,Z1197⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5344 u26 26) u90 90) u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2946,Z6042,Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R Z4172 u78 78),Z7534,(R Z747 u16 16)⟩,⟨Z1467,Z4973,Z1467,Z1467⟩,⟨(R u45 Z2310 45),Z5476,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3220 64),Z6588,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R Z6926 u16 16),(R u65 Z115 65)⟩,⟨Z1028,Z4480,Z1028,Z1028⟩,⟨Z1731,(R (R (R Z5126 u26 26) u78 78) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z304,Z3721,(R Z7174 u16 16),Z304⟩,⟨Z1139,(R (R Z4752 u72 72) u78 78),Z1139,Z1139⟩,⟨Z1955,(R (R (R Z5237 u26 26) u90 90) u96 96),Z1955,Z1955⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z5765 u96 96) u102 102),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z3998 u26 26) u72 72) u90 90),(R Z7365 u16 16),(R u43 Z522 43)⟩,⟨(R Z1224 u56 56),(R (R Z4849 u72 72) u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2213 43),Z5384,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),Z6086,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z4236,Z7652,(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1507,Z5011,Z1507,Z1507⟩,⟨Z2329,Z5507,Z2329,Z2329⟩,⟨Z3320,Z6739,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,Z6797,(R u1 Z12 1)⟩,⟨(R Z931 u90 90),(R Z4340 u102 102),Z7788,(R Z931 u90 90)⟩,⟨Z1574,(R Z5059 u78 78),Z1574,Z1574⟩,⟨Z2476,(R Z5548 u96 96),Z2476,Z2476⟩⟩,⟨⟨Z167,Z3598,Z6973,Z167⟩,⟨Z1072,(R (R Z4558 u96 96) u102 102),Z1072,Z1072⟩,⟨(R u107 Z1815 107),(R (R Z5151 u78 78) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),Z5662,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z352,Z3795,(R Z7298 u16 16),Z352⟩,⟨Z1162,(R Z4781 u72 72),Z1162,Z1162⟩,⟨Z2041,(R Z5268 u96 96),Z2041,Z2041⟩,⟨(R u120 Z2821 120),(R Z5820 u102 102),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4072 u26 26) u90 90),Z7414,(R u92 Z603 92)⟩,⟨Z1360,(R Z4888 u72 72),Z1360,Z1360⟩,⟨(R u43 Z2243 43),(R (R Z5432 u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,(R Z6278 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,Z6853,(R u65 Z34 65)⟩,⟨Z984,Z4402,Z984,Z984⟩,⟨Z1591,(R Z5082 u78 78),Z1591,Z1591⟩,⟨(R u113 Z2509 113),(R (R Z5587 u26 26) u90 90),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z7016,(R u65 Z221 65)⟩,⟨Z1103,(R Z4626 u102 102),Z1103,Z1103⟩,⟨Z1864,(R Z5180 u78 78),Z1864,Z1864⟩,⟨(R u120 Z2667 120),Z5699,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3845,(R Z7317 u16 16),(R u1 Z408 1)⟩,⟨Z1185,(R Z4804 u72 72),Z1185,Z1185⟩,⟨Z2067,Z5302,Z2067,Z2067⟩,⟨(R u120 Z2885 120),Z5983,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4140 u26 26) u78 78) u90 90),Z7459,(R u109 Z663 109)⟩,⟨Z1412,Z4946,Z1412,Z1412⟩,⟨(R u107 Z2275 107),(R Z5456 u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3202 126),Z6416,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z6905,(R u65 Z66 65)⟩,⟨Z1016,(R (R Z4448 u26 26) u90 90),Z1016,Z1016⟩,⟨(R Z1623 u96 96),(R Z5110 u78 78),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2527 49),(R (R (R Z5608 u26 26) u90 90) u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3684,Z7086,Z267⟩,⟨Z1125,Z4706,Z1125,Z1125⟩,⟨Z1887,Z5219,Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z5738,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3889,(R Z7338 u16 16),(R Z485 u26 26)⟩,⟨Z1201,(R (R (R Z4829 u26 26) u72 72) u90 90),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5351 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2973 126),Z6054,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z753,Z4194,Z7569,Z753⟩,⟨Z1477,(R (R Z4980 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R Z5483 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3260 u128 128),Z6718,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R Z6930 u16 16),(R u65 Z126 65)⟩,⟨(R u92 Z1032 92),Z4494,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1748,(R (R Z5130 u78 78) u102 102),Z1748,Z1748⟩,⟨Z2575,(R (R (R Z5631 u26 26) u90 90) u102 102),Z2575,Z2575⟩⟩,⟨⟨Z309,Z3737,(R Z7179 u16 16),Z309⟩,⟨Z1144,(R (R Z4757 u72 72) u78 78),Z1144,Z1144⟩,⟨Z1962,(R (R Z5241 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z5773 u96 96),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4008 u72 72),(R Z7370 u16 16),(R u107 Z547 107)⟩,⟨(R u120 Z1231 120),(R Z4858 u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u43 Z2223 43),(R Z5394 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3035 107),Z6121,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),Z4244,Z7656,(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1516,(R Z5018 u96 96),Z1516,Z1516⟩,⟨(R u45 Z2334 45),(R (R Z5515 u26 26) u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,(R Z6748 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,Z6809,(R u65 Z21 65)⟩,⟨Z936,Z4352,Z936,Z936⟩,⟨Z1578,(R (R Z5063 u78 78) u96 96),Z1578,Z1578⟩,⟨(R Z2485 u128 128),Z5554,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z183,Z3615,Z6977,Z183⟩,⟨Z1090,(R Z4572 u96 96),Z1090,Z1090⟩,⟨(R u107 Z1828 107),(R (R Z5157 u78 78) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2649 u56 56),Z5673,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z359,Z3810,(R Z7302 u16 16),Z359⟩,⟨Z1167,(R (R Z4789 u72 72) u96 96),Z1167,Z1167⟩,⟨Z2047,(R Z5274 u96 96),Z2047,Z2047⟩,⟨Z2831,Z5840,Z2831,Z2831⟩⟩,⟨⟨(R u92 Z610 92),Z4088,Z7419,(R u92 Z610 92)⟩,⟨(R Z1385 u28 28),(R Z4905 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2247 43),(R (R Z5436 u26 26) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3125 45),(R Z6288 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,Z6864,(R u1 Z38 1)⟩,⟨Z989,Z4418,Z989,Z989⟩,⟨Z1611,(R (R (R Z5089 u26 26) u78 78) u90 90),Z1611,Z1611⟩,⟨(R u113 Z2513 113),(R (R Z5592 u26 26) u90 90),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3654,(R Z7053 u16 16),(R u65 Z231 65)⟩,⟨Z1107,(R Z4640 u102 102),Z1107,Z1107⟩,⟨Z1873,(R (R Z5195 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u120 Z2673 120),(R Z5717 u102 102),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z429,Z3854,(R Z7323 u16 16),Z429⟩,⟨Z1189,(R Z4808 u72 72),Z1189,Z1189⟩,⟨Z2080,(R (R Z5314 u26 26) u90 90),Z2080,Z2080⟩,⟨(R (R u120 Z2890 120) u128 128),Z6002,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z688,(R (R Z4150 u78 78) u96 96),Z7489,Z688⟩,⟨(R u92 Z1459 92),Z4957,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨Z2294,Z5461,Z2294,Z2294⟩,⟨(R (R u126 Z3206 126) u128 128),Z6430,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,Z6914,(R u65 Z70 65)⟩,⟨(R u92 Z1020 92),(R (R Z4452 u26 26) u90 90),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u64 Z1640 64),(R (R (R Z5116 u26 26) u78 78) u90 90),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2531 49),(R (R (R Z5612 u26 26) u90 90) u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z272,Z3694,Z7137,Z272⟩,⟨Z1129,(R (R Z4733 u72 72) u78 78),Z1129,Z1129⟩,⟨(R u45 Z1892 45),Z5224,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z5751,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z3978 u72 72) u78 78),(R Z7345 u16 16),(R Z507 u78 78)⟩,⟨Z1207,(R (R (R Z4833 u26 26) u72 72) u90 90),Z1207,Z1207⟩,⟨Z2177,(R Z5373 u96 96),Z2177,Z2177⟩,⟨(R u126 Z2984 126),Z6069,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z764,(R (R Z4202 u26 26) u90 90),Z7597,Z764⟩,⟨Z1493,(R (R Z4984 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u109 Z2320 109),Z5489,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3270 64),Z6723,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z139,Z3547,Z6938,Z139⟩,⟨Z1038,(R Z4514 u96 96),Z1038,Z1038⟩,⟨Z1756,(R Z5137 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R (R Z5637 u26 26) u90 90),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z322,Z3759,(R Z7184 u16 16),Z322⟩,⟨Z1148,(R (R Z4761 u72 72) u78 78),Z1148,Z1148⟩,⟨Z1996,Z5247,Z1996,Z1996⟩,⟨Z2804,(R Z5790 u102 102),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4020 u72 72) u102 102),(R Z7379 u16 16),(R u107 Z557 107)⟩,⟨Z1254,(R (R Z4863 u72 72) u96 96),Z1254,Z1254⟩,⟨(R u107 Z2227 107),Z5402,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3044 107),Z6198,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4276 u96 96),Z7770,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1521,(R Z5033 u102 102),Z1521,Z1521⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5521,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3333,(R Z6766 u16 16),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,Z6820,(R u65 Z25 65)⟩,⟨Z959,Z4368,Z959,Z959⟩,⟨Z1582,(R Z5067 u78 78),Z1582,Z1582⟩,⟨(R u49 Z2495 49),Z5567,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3619,Z7002,(R Z190 u72 72)⟩,⟨Z1095,Z4596,Z1095,Z1095⟩,⟨Z1848,(R Z5164 u78 78),Z1848,Z1848⟩,⟨(R Z2653 u56 56),(R Z5681 u102 102),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z366,Z3817,(R Z7307 u16 16),Z366⟩,⟨Z1176,(R Z4793 u72 72),Z1176,Z1176⟩,⟨Z2051,Z5284,Z2051,Z2051⟩,⟨(R u120 Z2869 120),Z5856,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u45 Z622 45),Z4104,Z7430,(R u45 Z622 45)⟩,⟨(R u92 Z1391 92),(R (R Z4913 u78 78) u102 102),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2251 43),(R (R Z5442 u26 26) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6314,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,Z6872,(R u1 Z42 1)⟩,⟨Z995,(R (R (R Z4429 u26 26) u90 90) u96 96),Z995,Z995⟩,⟨Z1615,(R (R (R Z5102 u26 26) u78 78) u90 90),Z1615,Z1615⟩,⟨(R u113 Z2518 113),(R (R (R Z5598 u26 26) u90 90) u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R Z7059 u16 16),(R u65 Z239 65)⟩,⟨Z1111,Z4663,Z1111,Z1111⟩,⟨Z1879,Z5210,Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z5724,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z455,Z3862,(R Z7328 u16 16),Z455⟩,⟨Z1193,(R Z4814 u72 72),Z1193,Z1193⟩,⟨(R (R Z2097 u72 72) u102 102),Z5337,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u49 Z2898 49),Z6008,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4160 u78 78) u102 102),Z7506,(R Z695 u16 16)⟩,⟨(R u92 (R Z1463 u90 90) 92),Z4963,(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u45 Z2305 45),(R Z5472 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6458,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R Z6920 u16 16),(R u1 Z89 1)⟩,⟨(R u92 Z1024 92),(R (R Z4468 u26 26) u90 90),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5120 u26 26) u78 78) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z5619 u26 26) u90 90),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3712,Z7141,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1134,(R Z4745 u72 72),Z1134,Z1134⟩,⟨(R u109 Z1936 109),Z5230,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z5756 u96 96),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z512,(R Z3986 u72 72),(R Z7350 u16 16),Z512⟩,⟨Z1215,(R (R Z4841 u72 72) u102 102),Z1215,Z1215⟩,⟨Z2203,(R Z5377 u96 96),Z2203,Z2203⟩,⟨Z2999,Z6074,Z2999,Z2999⟩⟩,⟨⟨Z774,(R Z4216 u96 96),Z7601,Z774⟩,⟨Z1500,(R (R Z4990 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z5496,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z6727,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨Z158,Z3559,Z6944,Z158⟩,⟨Z1056,Z4530,Z1056,Z1056⟩,⟨(R Z1779 u102 102),(R Z5141 u78 78),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2602 113),(R (R Z5644 u26 26) u90 90),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3763,Z7258,Z343⟩,⟨Z1153,(R Z4768 u72 72),Z1153,Z1153⟩,⟨Z2020,Z5252,Z2020,Z2020⟩,⟨(R Z2811 u56 56),Z5799,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4039 u72 72),(R Z7384 u16 16),(R Z587 u16 16)⟩,⟨(R Z1278 u26 26),(R Z4870 u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2232 107),Z5416,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3063 64),(R Z6244 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4302,Z7776,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1540 u26 26),Z5041,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5532 u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3357,(R Z6771 u16 16),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R Z6777 u16 16),(R u1 Z8 1)⟩,⟨Z921,Z4326,Z7783,Z921⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),Z5055,(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5544 u96 96),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z164,Z3589,Z6963,Z164⟩,⟨Z1068,Z4550,Z1068,Z1068⟩,⟨(R u43 Z1789 43),(R (R Z5148 u78 78) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z5656,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3774,(R Z7294 u16 16),(R Z349 u72 72)⟩,⟨Z1159,(R (R Z4774 u72 72) u96 96),Z1159,Z1159⟩,⟨Z2032,Z5262,Z2032,Z2032⟩,⟨(R u120 Z2818 120),Z5808,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u92 Z597 92),Z4056,Z7402,(R u92 Z597 92)⟩,⟨(R Z1302 u90 90),(R (R Z4882 u72 72) u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2240 107),Z5428,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u92 Z3094 92),(R Z6258 u16 16),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,Z6850,(R u65 Z30 65)⟩,⟨Z980,Z4380,Z980,Z980⟩,⟨Z1588,(R (R Z5078 u78 78) u96 96),Z1588,Z1588⟩,⟨(R u113 Z2506 113),Z5578,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,Z7007,(R u1 Z200 1)⟩,⟨Z1100,Z4612,Z1100,Z1100⟩,⟨Z1858,(R (R Z5171 u78 78) u102 102),Z1858,Z1858⟩,⟨Z2663,Z5693,Z2663,Z2663⟩⟩,⟨⟨(R Z378 u16 16),Z3825,(R Z7313 u16 16),(R Z378 u16 16)⟩,⟨Z1181,(R (R (R Z4800 u26 26) u72 72) u90 90),Z1181,Z1181⟩,⟨Z2060,Z5297,Z2060,Z2060⟩,⟨(R u120 Z2878 120),Z5954,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4126 u78 78),Z7456,(R u109 Z657 109)⟩,⟨Z1397,(R (R Z4924 u26 26) u90 90),Z1397,Z1397⟩,⟨(R u107 Z2272 107),Z5451,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3151 109),Z6404,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z6892,(R u65 Z63 65)⟩,⟨Z1005,(R (R Z4442 u26 26) u90 90),Z1005,Z1005⟩,⟨(R Z1620 u96 96),(R (R Z5107 u78 78) u102 102),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2524 49),(R (R Z5603 u26 26) u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3680,(R Z7065 u16 16),Z261⟩,⟨Z1122,Z4692,Z1122,Z1122⟩,⟨Z1884,Z5215,Z1884,Z1884⟩,⟨(R u113 Z2712 113),Z5732,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z477,Z3881,(R Z7335 u16 16),Z477⟩,⟨Z1198,(R (R (R Z4826 u26 26) u72 72) u90 90),Z1198,Z1198⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5346 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2968 u26 26) u62 62),Z6044,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4180 u78 78),Z7535,(R Z748 u16 16)⟩,⟨Z1468,Z4976,Z1468,Z1468⟩,⟨(R u45 Z2311 45),Z5478,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3237,Z6713,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R Z6927 u16 16),(R u65 Z116 65)⟩,⟨(R u92 Z1029 92),(R Z4484 u102 102),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1742,(R Z5127 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,Z3724,(R Z7175 u16 16),Z305⟩,⟨Z1140,(R (R Z4754 u72 72) u78 78),Z1140,Z1140⟩,⟨Z1956,(R (R Z5238 u26 26) u90 90),Z1956,Z1956⟩,⟨(R u126 Z2769 126),(R (R Z5767 u96 96) u102 102),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z3999 u26 26) u72 72) u90 90),(R Z7366 u16 16),(R u43 Z531 43)⟩,⟨(R Z1225 u56 56),(R Z4850 u72 72),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u43 Z2214 43),Z5385,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3028 107),Z6090,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z4241,Z7653,(R (R Z826 u78 78) u96 96)⟩,⟨Z1513,(R Z5012 u96 96),Z1513,Z1513⟩,⟨(R u45 Z2330 45),(R (R Z5510 u26 26) u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3322,Z6740,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,Z6800,(R u1 Z18 1)⟩,⟨Z932,Z4346,Z7791,Z932⟩,⟨Z1575,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1575,Z1575⟩,⟨Z2479,(R Z5550 u96 96),Z2479,Z2479⟩⟩,⟨⟨Z176,Z3601,Z6974,Z176⟩,⟨Z1077,(R (R Z4560 u96 96) u102 102),Z1077,Z1077⟩,⟨(R u107 Z1818 107),(R (R Z5152 u78 78) u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,(R (R Z5664 u96 96) u102 102),Z2626,Z2626⟩⟩,⟨⟨Z354,Z3797,(R Z7299 u16 16),Z354⟩,⟨Z1163,(R Z4783 u72 72),Z1163,Z1163⟩,⟨Z2043,(R (R Z5269 u96 96) u102 102),Z2043,Z2043⟩,⟨(R u120 Z2822 120),(R Z5822 u102 102),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u92 Z605 92),Z4076,Z7415,(R u92 Z605 92)⟩,⟨Z1371,(R Z4895 u72 72),Z1371,Z1371⟩,⟨(R u43 Z2244 43),(R (R (R Z5433 u26 26) u90 90) u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3119 45),(R Z6280 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z6857,Z35⟩,⟨Z985,Z4404,Z985,Z985⟩,⟨Z1592,(R Z5083 u78 78),Z1592,Z1592⟩,⟨(R u113 Z2510 113),(R (R (R Z5588 u26 26) u90 90) u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3651,Z7027,(R u65 Z225 65)⟩,⟨Z1104,(R Z4628 u102 102),Z1104,Z1104⟩,⟨Z1866,(R Z5184 u78 78),Z1866,Z1866⟩,⟨Z2669,Z5701,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z411 1),Z3847,(R Z7318 u16 16),(R u1 Z411 1)⟩,⟨Z1186,(R (R Z4805 u72 72) u102 102),Z1186,Z1186⟩,⟨(R Z2072 u56 56),Z5304,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R u120 Z2887 120) u128 128),Z5994,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4142 u78 78),Z7464,(R u109 Z664 109)⟩,⟨(R u92 Z1447 92),Z4952,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2276 107),Z5457,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3203 126),Z6418,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,Z6908,(R u65 Z67 65)⟩,⟨(R u92 Z1017 92),(R (R Z4449 u26 26) u90 90),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1627,(R Z5112 u78 78),Z1627,Z1627⟩,⟨(R u49 Z2528 49),(R (R (R (R Z5609 u26 26) u90 90) u96 96) u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z268,Z3686,Z7098,Z268⟩,⟨Z1126,Z4708,Z1126,Z1126⟩,⟨Z1888,Z5221,Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z5740,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z489,(R Z3934 u96 96),(R Z7339 u16 16),Z489⟩,⟨Z1203,(R (R (R (R Z4830 u26 26) u72 72) u90 90) u102 102),Z1203,Z1203⟩,⟨Z2155,(R Z5363 u96 96),Z2155,Z2155⟩,⟨Z2975,Z6056,Z2975,Z2975⟩⟩,⟨⟨Z755,Z4196,Z7572,Z755⟩,⟨Z1489,(R (R (R Z4981 u26 26) u90 90) u96 96),Z1489,Z1489⟩,⟨(R u109 Z2315 109),(R Z5485 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3261 u128 128),Z6719,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z6933,(R u65 Z127 65)⟩,⟨(R u92 Z1033 92),Z4496,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1749,(R Z5131 u78 78),Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R (R Z5632 u26 26) u90 90),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z310,Z3741,(R Z7180 u16 16),Z310⟩,⟨Z1145,(R (R (R Z4758 u72 72) u78 78) u96 96),Z1145,Z1145⟩,⟨Z1965,(R (R Z5242 u26 26) u90 90),Z1965,Z1965⟩,⟨(R u126 Z2778 126),(R Z5774 u96 96),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4010 u72 72) u96 96),(R Z7371 u16 16),(R u107 Z548 107)⟩,⟨(R u120 Z1234 120),(R (R Z4859 u72 72) u96 96),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u43 Z2224 43),(R Z5396 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3037 107),(R Z6170 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4252,Z7657,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1517,Z5023,Z1517,Z1517⟩,⟨(R u45 Z2336 45),(R (R Z5516 u26 26) u90 90),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,Z6755,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z6810,(R u65 Z22 65)⟩,⟨Z941,Z4358,Z941,Z941⟩,⟨Z1579,(R Z5064 u78 78),Z1579,Z1579⟩,⟨(R Z2486 u128 128),Z5556,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z187,Z3616,Z6978,Z187⟩,⟨Z1091,(R Z4580 u96 96),Z1091,Z1091⟩,⟨Z1833,(R Z5158 u78 78),Z1833,Z1833⟩,⟨(R Z2650 u56 56),Z5674,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z360,Z3811,(R Z7303 u16 16),Z360⟩,⟨Z1168,(R Z4790 u72 72),Z1168,Z1168⟩,⟨Z2048,Z5279,Z2048,Z2048⟩,⟨Z2833,Z5846,Z2833,Z2833⟩⟩,⟨⟨(R u92 Z611 92),(R Z4092 u102 102),Z7425,(R u92 Z611 92)⟩,⟨(R u92 Z1387 92),(R Z4909 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2248 43),(R (R Z5437 u26 26) u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6298,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,Z6869,(R u1 Z39 1)⟩,⟨Z990,Z4420,Z990,Z990⟩,⟨Z1612,(R Z5090 u78 78),Z1612,Z1612⟩,⟨(R u113 Z2515 113),(R (R Z5593 u26 26) u90 90),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R Z7055 u16 16),(R u65 Z232 65)⟩,⟨Z1108,(R Z4646 u102 102),Z1108,Z1108⟩,⟨Z1874,Z5203,Z1874,Z1874⟩,⟨Z2674,Z5719,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R Z7324 u16 16),(R u65 Z434 65)⟩,⟨Z1190,(R Z4810 u72 72),Z1190,Z1190⟩,⟨(R u120 Z2081 120),(R Z5330 u96 96),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6005,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4152 u78 78) u96 96),Z7492,(R Z692 u16 16)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R Z4958 u102 102),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨(R u45 Z2299 45),Z5463,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u126 Z3207 126) u128 128),Z6434,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R Z6917 u16 16),(R u65 Z71 65)⟩,⟨Z1021,(R (R Z4458 u26 26) u90 90),Z1021,Z1021⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R (R (R Z5117 u26 26) u78 78) u90 90) u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2532 49),(R (R (R Z5614 u26 26) u90 90) u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3707,Z7138,(R (R Z294 u72 72) u78 78)⟩,⟨Z1131,(R Z4736 u72 72),Z1131,Z1131⟩,⟨(R u45 Z1899 45),(R Z5225 u96 96),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2731,(R (R Z5753 u96 96) u102 102),Z2731,Z2731⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z3980 u72 72) u78 78),(R Z7346 u16 16),(R (R Z508 u78 78) u90 90)⟩,⟨Z1209,(R (R (R Z4835 u26 26) u72 72) u90 90),Z1209,Z1209⟩,⟨Z2178,(R (R Z5374 u96 96) u102 102),Z2178,Z2178⟩,⟨Z2986,Z6070,Z2986,Z2986⟩⟩,⟨⟨Z767,(R (R Z4204 u26 26) u90 90),Z7598,Z767⟩,⟨Z1494,(R (R Z4985 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u109 Z2322 109),Z5491,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3271 64),Z6724,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨Z141,Z3553,Z6940,Z141⟩,⟨Z1042,(R Z4516 u96 96),Z1042,Z1042⟩,⟨Z1771,(R (R Z5138 u78 78) u96 96),Z1771,Z1771⟩,⟨(R u49 Z2587 49),(R (R Z5638 u26 26) u90 90),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z323,Z3760,(R Z7185 u16 16),Z323⟩,⟨Z1149,(R (R Z4763 u72 72) u78 78),Z1149,Z1149⟩,⟨Z2006,Z5249,Z2006,Z2006⟩,⟨Z2807,(R Z5791 u102 102),Z2807,Z2807⟩⟩,⟨⟨Z559,(R Z4032 u72 72),(R Z7380 u16 16),Z559⟩,⟨Z1270,(R (R Z4865 u72 72) u96 96),Z1270,Z1270⟩,⟨(R u107 Z2228 107),Z5403,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3045 107),(R Z6234 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4282 u102 102),Z7771,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1522,(R Z5035 u102 102),Z1522,Z1522⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5525,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3337,(R Z6767 u16 16),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z6823,(R u65 Z26 65)⟩,⟨Z960,(R (R Z4371 u26 26) u90 90),Z960,Z960⟩,⟨Z1584,(R Z5070 u78 78),Z1584,Z1584⟩,⟨(R u49 Z2499 49),Z5569,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3620,Z7003,(R Z192 u72 72)⟩,⟨Z1096,Z4600,Z1096,Z1096⟩,⟨Z1849,(R (R Z5165 u78 78) u102 102),Z1849,Z1849⟩,⟨(R Z2654 u56 56),(R Z5682 u102 102),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z369,Z3818,(R Z7308 u16 16),Z369⟩,⟨Z1177,(R Z4794 u72 72),Z1177,Z1177⟩,⟨Z2053,(R Z5285 u102 102),Z2053,Z2053⟩,⟨(R u120 Z2870 120),Z5861,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u45 Z625 45),Z4112,Z7432,(R u45 Z625 45)⟩,⟨(R u92 Z1392 92),(R Z4914 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2252 43),Z5445,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3143 109),Z6316,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z6875,(R u1 Z43 1)⟩,⟨Z996,(R (R (R Z4430 u26 26) u90 90) u96 96),Z996,Z996⟩,⟨Z1616,(R Z5103 u78 78),Z1616,Z1616⟩,⟨(R u113 Z2520 113),(R (R Z5599 u26 26) u90 90),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z247,Z3674,(R Z7060 u16 16),Z247⟩,⟨Z1112,Z4670,Z1112,Z1112⟩,⟨Z1880,Z5211,Z1880,Z1880⟩,⟨(R u49 Z2693 49),(R Z5725 u102 102),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z459,Z3866,(R Z7329 u16 16),Z459⟩,⟨Z1194,(R (R Z4816 u72 72) u96 96),Z1194,Z1194⟩,⟨Z2102,Z5339,Z2102,Z2102⟩,⟨(R u49 Z2902 49),Z6030,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4162 u78 78),Z7531,(R Z697 u16 16)⟩,⟨(R (R u92 Z1464 92) u96 96),Z4965,(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u45 Z2306 45),(R Z5473 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z6460,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,(R Z6923 u16 16),(R u1 Z91 1)⟩,⟨Z1025,Z4470,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5121 u26 26) u78 78) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z5620 u26 26) u90 90),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3715,Z7142,(R (R Z298 u78 78) u102 102)⟩,⟨Z1135,(R Z4748 u72 72),Z1135,Z1135⟩,⟨(R Z1939 u102 102),Z5232,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2757 u56 56),(R Z5760 u96 96),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u43 Z516 43),(R Z3992 u72 72),(R Z7362 u16 16),(R u43 Z516 43)⟩,⟨Z1218,(R Z4844 u72 72),Z1218,Z1218⟩,⟨Z2204,(R Z5379 u96 96),Z2204,Z2204⟩,⟨(R u43 Z3009 43),Z6078,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z775,Z4220,Z7602,Z775⟩,⟨Z1501,Z4991,Z1501,Z1501⟩,⟨(R u109 Z2326 109),Z5498,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z6728,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,Z3560,Z6947,Z159⟩,⟨Z1063,Z4532,Z1063,Z1063⟩,⟨(R Z1780 u102 102),(R Z5142 u78 78),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z5646 u26 26) u90 90),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z344,Z3764,Z7259,Z344⟩,⟨Z1154,(R Z4769 u72 72),Z1154,Z1154⟩,⟨Z2021,Z5253,Z2021,Z2021⟩,⟨(R Z2812 u56 56),Z5801,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4040 u72 72),(R Z7385 u16 16),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1279 u26 26),(R Z4873 u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2233 107),(R (R Z5418 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3076 u28 28),(R Z6246 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z883,(R (R Z4318 u26 26) u90 90),Z7777,Z883⟩,⟨(R (R Z1541 u26 26) u62 62),Z5042,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5537,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3361,(R Z6772 u16 16),Z3361,Z3361⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z6784,(R u1 Z9 1)⟩,⟨Z922,Z4328,Z7784,Z922⟩,⟨Z1572,(R Z5057 u78 78),Z1572,Z1572⟩,⟨Z2435,(R Z5545 u96 96),Z2435,Z2435⟩⟩,⟨⟨Z165,Z3591,Z6965,Z165⟩,⟨Z1070,Z4552,Z1070,Z1070⟩,⟨(R u43 Z1802 43),(R (R (R Z5149 u78 78) u96 96) u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2614 113),Z5658,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3793,(R Z7295 u16 16),(R Z350 u72 72)⟩,⟨Z1160,(R (R Z4776 u72 72) u102 102),Z1160,Z1160⟩,⟨Z2035,Z5263,Z2035,Z2035⟩,⟨(R u120 Z2819 120),Z5810,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u92 Z599 92),Z4068,Z7405,(R u92 Z599 92)⟩,⟨(R Z1304 u90 90),(R Z4884 u72 72),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2241 107),Z5430,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u92 Z3098 92),(R Z6262 u16 16),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,Z6851,(R u65 Z31 65)⟩,⟨Z982,(R Z4382 u96 96),Z982,Z982⟩,⟨Z1589,(R (R Z5080 u78 78) u102 102),Z1589,Z1589⟩,⟨(R u113 Z2507 113),Z5580,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3639,Z7012,(R u1 Z206 1)⟩,⟨Z1101,Z4620,Z1101,Z1101⟩,⟨Z1859,(R Z5172 u78 78),Z1859,Z1859⟩,⟨(R u120 Z2665 120),Z5695,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z379 u16 16),Z3830,(R Z7314 u16 16),(R Z379 u16 16)⟩,⟨Z1182,(R Z4801 u72 72),Z1182,Z1182⟩,⟨Z2062,Z5298,Z2062,Z2062⟩,⟨(R u120 Z2879 120),Z5978,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4132 u78 78),Z7457,(R u109 Z659 109)⟩,⟨Z1403,Z4931,Z1403,Z1403⟩,⟨(R u107 Z2273 107),Z5453,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3191 126),Z6406,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,Z6895,(R u65 Z64 65)⟩,⟨Z1008,(R (R Z4444 u26 26) u90 90),Z1008,Z1008⟩,⟨(R Z1621 u96 96),(R Z5108 u78 78),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2525 49),(R (R Z5605 u26 26) u90 90),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,Z3682,(R Z7066 u16 16),Z262⟩,⟨Z1123,Z4698,Z1123,Z1123⟩,⟨Z1885,Z5216,Z1885,Z1885⟩,⟨(R u113 Z2713 113),Z5735,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3884,(R Z7336 u16 16),(R Z483 u26 26)⟩,⟨Z1199,(R (R (R Z4827 u26 26) u72 72) u90 90),Z1199,Z1199⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5347 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2970 u26 26),Z6046,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4188 u78 78),Z7536,(R Z749 u16 16)⟩,⟨Z1471,Z4978,Z1471,Z1471⟩,⟨(R u45 Z2312 45),Z5480,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3255,(R Z6715 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R Z6928 u16 16),(R u65 Z117 65)⟩,⟨(R u92 Z1030 92),Z4490,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1743,(R (R Z5128 u78 78) u96 96),Z1743,Z1743⟩,⟨(R u113 Z2557 113),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z307,Z3733,(R Z7176 u16 16),Z307⟩,⟨Z1142,(R (R (R (R Z4755 u26 26) u72 72) u78 78) u90 90),Z1142,Z1142⟩,⟨Z1959,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1959,Z1959⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z5768 u96 96),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4000 u26 26) u72 72) u90 90),(R Z7367 u16 16),(R u107 Z542 107)⟩,⟨(R Z1226 u56 56),(R (R Z4851 u72 72) u102 102),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u43 Z2216 43),Z5389,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3031 107),(R Z6108 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z4242,Z7654,(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1514,(R (R Z5013 u96 96) u102 102),Z1514,Z1514⟩,⟨(R u45 Z2331 45),(R (R (R Z5511 u26 26) u90 90) u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3323,Z6742,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,Z6803,(R u65 Z19 65)⟩,⟨(R Z933 u90 90),Z4348,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1576,(R Z5061 u78 78),Z1576,Z1576⟩,⟨(R Z2482 u128 128),(R Z5551 u102 102),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z177,Z3613,Z6975,Z177⟩,⟨Z1083,(R Z4566 u96 96),Z1083,Z1083⟩,⟨(R u107 Z1819 107),(R (R Z5154 u78 78) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R Z5666 u96 96),Z2628,Z2628⟩⟩,⟨⟨Z356,Z3799,(R Z7300 u16 16),Z356⟩,⟨Z1164,(R Z4785 u72 72),Z1164,Z1164⟩,⟨Z2044,(R Z5270 u96 96),Z2044,Z2044⟩,⟨(R u120 Z2823 120),(R Z5829 u102 102),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u92 Z608 92),Z4080,Z7417,(R u92 Z608 92)⟩,⟨(R Z1383 u28 28),(R Z4897 u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2245 43),(R (R Z5434 u26 26) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3121 45),(R Z6284 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,Z6860,(R u1 Z36 1)⟩,⟨Z986,Z4410,Z986,Z986⟩,⟨Z1609,(R Z5085 u78 78),Z1609,Z1609⟩,⟨(R u113 Z2511 113),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3652,(R Z7037 u16 16),(R u65 Z226 65)⟩,⟨Z1105,(R Z4630 u102 102),Z1105,Z1105⟩,⟨Z1869,(R Z5186 u78 78),Z1869,Z1869⟩,⟨(R u120 Z2671 120),(R Z5708 u96 96),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,(R Z7320 u16 16),(R u1 Z414 1)⟩,⟨Z1187,(R Z4806 u72 72),Z1187,Z1187⟩,⟨(R Z2074 u56 56),Z5306,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R (R u120 Z2888 120) u128 128),Z5996,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4144 u78 78),Z7474,(R Z665 u78 78)⟩,⟨(R u92 Z1448 92),(R (R Z4953 u26 26) u90 90),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2277 107),Z5458,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3204 126),Z6422,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,Z6909,(R u65 Z68 65)⟩,⟨Z1018,(R (R Z4450 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u64 Z1629 64),(R Z5114 u78 78),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z5610 u26 26) u90 90) u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z269,Z3688,Z7109,Z269⟩,⟨Z1127,Z4726,Z1127,Z1127⟩,⟨Z1889,(R (R Z5222 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z5742,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z3962,(R Z7340 u16 16),Z500⟩,⟨Z1204,(R (R (R Z4831 u26 26) u72 72) u90 90),Z1204,Z1204⟩,⟨Z2175,Z5368,Z2175,Z2175⟩,⟨(R u126 Z2978 126),Z6066,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z756,Z4198,Z7573,Z756⟩,⟨Z1490,(R (R Z4982 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u109 Z2316 109),(R Z5487 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3262 u128 128),Z6720,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3545,Z6934,(R u65 Z128 65)⟩,⟨Z1034,Z4504,Z1034,Z1034⟩,⟨Z1754,(R Z5132 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2577 49),(R (R Z5633 u26 26) u90 90),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z318,Z3756,(R Z7181 u16 16),Z318⟩,⟨Z1146,(R (R Z4759 u72 72) u78 78),Z1146,Z1146⟩,⟨Z1967,(R (R Z5244 u26 26) u90 90),Z1967,Z1967⟩,⟨Z2787,(R Z5776 u96 96),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4012 u72 72) u96 96),(R Z7373 u16 16),(R u107 Z551 107)⟩,⟨(R u120 Z1240 120),(R (R (R Z4860 u72 72) u96 96) u102 102),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u43 Z2225 43),Z5398,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3041 107),(R Z6172 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4258,Z7658,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1518,Z5026,Z1518,Z1518⟩,⟨(R u45 Z2338 45),(R (R Z5518 u26 26) u90 90),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3327,Z6758,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3401,Z6812,(R u65 Z23 65)⟩,⟨Z954,Z4360,Z954,Z954⟩,⟨Z1580,(R (R Z5065 u78 78) u102 102),Z1580,Z1580⟩,⟨(R u49 Z2490 49),(R Z5563 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3617,Z6980,(R Z188 u72 72)⟩,⟨Z1093,(R Z4588 u96 96),Z1093,Z1093⟩,⟨Z1837,(R Z5159 u78 78),Z1837,Z1837⟩,⟨(R Z2651 u56 56),Z5675,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z363,Z3813,(R Z7304 u16 16),Z363⟩,⟨Z1173,(R (R Z4791 u72 72) u102 102),Z1173,Z1173⟩,⟨Z2049,Z5280,Z2049,Z2049⟩,⟨Z2839,Z5851,Z2839,Z2839⟩⟩,⟨⟨Z613,Z4098,Z7428,Z613⟩,⟨(R u92 Z1388 92),(R Z4910 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2249 43),(R (R Z5438 u26 26) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6300,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,Z6870,(R u1 Z40 1)⟩,⟨Z992,(R (R Z4426 u26 26) u90 90),Z992,Z992⟩,⟨Z1613,(R Z5091 u78 78),Z1613,Z1613⟩,⟨(R u113 Z2516 113),(R (R Z5595 u26 26) u90 90),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3660,(R Z7056 u16 16),(R u65 Z233 65)⟩,⟨Z1109,(R Z4648 u102 102),Z1109,Z1109⟩,⟨Z1875,Z5208,Z1875,Z1875⟩,⟨Z2678,Z5720,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R Z7325 u16 16),(R u65 Z437 65)⟩,⟨Z1191,(R Z4812 u72 72),Z1191,Z1191⟩,⟨(R u120 Z2083 120),Z5334,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6006,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4156 u78 78),Z7503,(R Z693 u16 16)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),Z4959,(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨(R u45 Z2300 45),(R Z5468 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u126 Z3208 126) u128 128),Z6438,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3506,(R Z6918 u16 16),Z87⟩,⟨Z1022,(R (R Z4460 u26 26) u90 90),Z1022,Z1022⟩,⟨Z1678,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1678,Z1678⟩,⟨(R u113 Z2549 113),(R (R (R Z5616 u26 26) u90 90) u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3708,Z7139,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1132,(R (R (R Z4738 u26 26) u72 72) u90 90),Z1132,Z1132⟩,⟨(R u109 Z1930 109),(R Z5227 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z5754 u96 96),Z2734,Z2734⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z3982 u72 72),(R Z7347 u16 16),(R (R Z510 u78 78) u90 90)⟩,⟨Z1212,(R (R (R Z4837 u26 26) u72 72) u90 90),Z1212,Z1212⟩,⟨Z2201,(R Z5375 u96 96),Z2201,Z2201⟩,⟨(R u126 Z2989 126),Z6072,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z772,Z4210,Z7599,Z772⟩,⟨Z1495,(R (R Z4986 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u109 Z2323 109),Z5493,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3274 64),Z6725,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z146,Z3555,Z6941,Z146⟩,⟨Z1044,Z4520,Z1044,Z1044⟩,⟨Z1772,(R Z5139 u78 78),Z1772,Z1772⟩,⟨(R u49 Z2588 49),(R (R Z5640 u26 26) u90 90),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z3761,(R Z7186 u16 16),Z340⟩,⟨Z1151,(R (R Z4765 u72 72) u78 78),Z1151,Z1151⟩,⟨Z2017,(R Z5250 u102 102),Z2017,Z2017⟩,⟨(R Z2809 u56 56),(R Z5793 u102 102),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z565,(R Z4037 u72 72),(R Z7381 u16 16),Z565⟩,⟨(R Z1275 u26 26),(R (R Z4867 u72 72) u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2229 107),Z5409,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3047,(R Z6236 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4294,Z7772,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1527,Z5036,Z1527,Z1527⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5527,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3339,(R Z6768 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,Z6833,(R u65 Z27 65)⟩,⟨Z962,(R (R Z4372 u26 26) u90 90),Z962,Z962⟩,⟨Z1585,(R Z5074 u78 78),Z1585,Z1585⟩,⟨(R u49 Z2500 49),Z5571,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3632,Z7004,(R Z193 u72 72)⟩,⟨Z1097,Z4604,Z1097,Z1097⟩,⟨Z1850,(R (R Z5166 u78 78) u102 102),Z1850,Z1850⟩,⟨(R u120 Z2659 120),(R Z5686 u102 102),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z372,Z3820,(R Z7309 u16 16),Z372⟩,⟨Z1178,(R Z4796 u72 72),Z1178,Z1178⟩,⟨Z2054,(R Z5289 u102 102),Z2054,Z2054⟩,⟨(R u120 Z2872 120),Z5867,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u45 Z627 45),Z4120,Z7453,(R u45 Z627 45)⟩,⟨(R u92 Z1393 92),(R Z4915 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2269 107),(R Z5446 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3145 109),Z6334,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z6884,(R u1 Z44 1)⟩,⟨Z999,(R (R (R Z4431 u26 26) u90 90) u96 96),Z999,Z999⟩,⟨Z1617,(R Z5104 u78 78),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z255,Z3675,(R Z7061 u16 16),Z255⟩,⟨Z1113,Z4674,Z1113,Z1113⟩,⟨Z1881,(R Z5212 u96 96),Z1881,Z1881⟩,⟨(R u49 Z2694 49),(R Z5727 u102 102),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z463,Z3868,(R Z7330 u16 16),Z463⟩,⟨Z1195,(R (R Z4818 u72 72) u102 102),Z1195,Z1195⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5341 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z6034,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R Z4166 u78 78),Z7532,Z724⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R Z4966 u26 26) u90 90),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨(R u45 Z2308 45),Z5474,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3213 64),Z6569,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,(R Z6924 u16 16),(R u1 Z100 1)⟩,⟨(R u92 Z1026 92),Z4472,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5122 u26 26) u78 78) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z5622 u26 26) u90 90),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3716,Z7149,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1137,(R Z4750 u72 72),Z1137,Z1137⟩,⟨Z1949,(R (R Z5235 u26 26) u90 90),Z1949,Z1949⟩,⟨(R Z2759 u62 62),(R (R Z5761 u96 96) u102 102),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u43 Z519 43),(R Z3996 u72 72),(R Z7363 u16 16),(R u43 Z519 43)⟩,⟨Z1222,(R Z4846 u72 72),Z1222,Z1222⟩,⟨Z2206,(R Z5381 u96 96),Z2206,Z2206⟩,⟨(R u43 Z3015 43),Z6082,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z776,(R Z4224 u102 102),Z7608,Z776⟩,⟨Z1503,Z5001,Z1503,Z1503⟩,⟨(R u109 Z2327 109),Z5500,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3318,(R Z6732 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z160,Z3561,Z6950,Z160⟩,⟨Z1064,Z4536,Z1064,Z1064⟩,⟨Z1781,(R Z5143 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R (R Z5651 u26 26) u90 90),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z346,Z3765,Z7260,Z346⟩,⟨Z1155,(R Z4770 u72 72),Z1155,Z1155⟩,⟨Z2022,Z5255,Z2022,Z2022⟩,⟨(R u120 Z2815 120),Z5802,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4046 u72 72),(R Z7386 u16 16),(R (R Z590 u16 16) u28 28)⟩,⟨Z1292,(R Z4875 u72 72),Z1292,Z1292⟩,⟨(R u107 Z2234 107),Z5419,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u92 Z3082 92),(R Z6248 u16 16),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z906,(R (R Z4320 u26 26) u90 90),Z7778,Z906⟩,⟨(R (R Z1544 u26 26) u62 62),Z5044,(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5539,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3372,(R Z6773 u16 16),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3388,Z6790,(R u1 Z11 1)⟩,⟨(R Z930 u90 90),(R Z4338 u102 102),Z7787,(R Z930 u90 90)⟩,⟨Z1573,(R Z5058 u78 78),Z1573,Z1573⟩,⟨(R Z2457 u16 16),(R Z5546 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z166,Z3596,Z6967,Z166⟩,⟨Z1071,(R Z4556 u96 96),Z1071,Z1071⟩,⟨Z1807,(R (R Z5150 u78 78) u96 96),Z1807,Z1807⟩,⟨(R u113 Z2616 113),Z5660,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3794,(R Z7296 u16 16),(R Z351 u72 72)⟩,⟨Z1161,(R Z4777 u72 72),Z1161,Z1161⟩,⟨Z2038,Z5265,Z2038,Z2038⟩,⟨(R u120 Z2820 120),Z5815,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z602,(R (R Z4070 u26 26) u90 90),Z7411,Z602⟩,⟨(R Z1305 u90 90),(R Z4886 u72 72),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2242,(R (R Z5431 u26 26) u90 90),Z2242,Z2242⟩,⟨(R Z3099 u128 128),(R Z6264 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3439,Z6852,(R u65 Z32 65)⟩,⟨Z983,(R Z4384 u96 96),Z983,Z983⟩,⟨Z1590,(R Z5081 u78 78),Z1590,Z1590⟩,⟨(R u113 Z2508 113),Z5585,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z218,Z3641,Z7013,Z218⟩,⟨Z1102,(R Z4624 u102 102),Z1102,Z1102⟩,⟨Z1862,(R Z5175 u78 78),Z1862,Z1862⟩,⟨(R u120 Z2666 120),Z5697,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z406,Z3842,(R Z7316 u16 16),Z406⟩,⟨Z1184,(R Z4802 u72 72),Z1184,Z1184⟩,⟨Z2064,Z5300,Z2064,Z2064⟩,⟨(R u120 Z2882 120),Z5982,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4138 u26 26) u78 78) u90 90),Z7458,(R u109 Z660 109)⟩,⟨Z1404,Z4934,Z1404,Z1404⟩,⟨(R u107 Z2274 107),Z5455,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3201 126),Z6414,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R Z6901 u16 16),(R u65 Z65 65)⟩,⟨(R Z1014 u28 28),(R (R Z4446 u26 26) u90 90),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1622 u96 96),(R Z5109 u78 78),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2526 49),(R (R Z5607 u26 26) u90 90),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,Z3683,Z7073,Z263⟩,⟨Z1124,Z4700,Z1124,Z1124⟩,⟨Z1886,Z5217,Z1886,Z1886⟩,⟨(R u113 Z2714 113),Z5737,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3885,(R Z7337 u16 16),(R Z484 u26 26)⟩,⟨Z1200,(R (R (R (R Z4828 u26 26) u72 72) u90 90) u96 96),Z1200,Z1200⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5349 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6050,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z750,Z4192,Z7552,Z750⟩,⟨Z1475,(R (R Z4979 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u109 Z2313 109),(R Z5481 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3258 u128 128),Z6716,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,(R Z6929 u16 16),(R u65 Z118 65)⟩,⟨Z1031,Z4492,Z1031,Z1031⟩,⟨Z1744,(R Z5129 u78 78),Z1744,Z1744⟩,⟨(R u113 Z2558 113),(R (R (R Z5629 u26 26) u90 90) u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,Z3735,(R Z7177 u16 16),Z308⟩,⟨Z1143,(R (R Z4756 u72 72) u78 78),Z1143,Z1143⟩,⟨Z1961,(R (R Z5240 u26 26) u90 90),Z1961,Z1961⟩,⟨(R u120 Z2773 120),(R Z5771 u96 96),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4004 u72 72),(R Z7368 u16 16),(R u107 Z545 107)⟩,⟨(R Z1227 u56 56),(R Z4856 u72 72),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2218 43),(R Z5392 u102 102),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3033 107),Z6118,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),Z4243,Z7655,(R (R Z828 u72 72) u96 96)⟩,⟨Z1515,(R Z5015 u96 96),Z1515,Z1515⟩,⟨(R u45 Z2333 45),(R (R Z5514 u26 26) u90 90),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3324,Z6745,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z6806,(R u65 Z20 65)⟩,⟨(R Z934 u90 90),Z4350,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1577,(R Z5062 u78 78),Z1577,Z1577⟩,⟨(R Z2484 u128 128),Z5552,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z182,Z3614,Z6976,Z182⟩,⟨Z1089,(R Z4568 u96 96),Z1089,Z1089⟩,⟨(R u107 Z1827 107),(R (R Z5156 u78 78) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R Z5672 u102 102),Z2648,Z2648⟩⟩,⟨⟨Z357,Z3800,(R Z7301 u16 16),Z357⟩,⟨Z1166,(R Z4788 u72 72),Z1166,Z1166⟩,⟨Z2046,(R Z5271 u96 96),Z2046,Z2046⟩,⟨Z2828,(R Z5836 u102 102),Z2828,Z2828⟩⟩,⟨⟨Z609,(R Z4084 u96 96),Z7418,Z609⟩,⟨(R Z1384 u28 28),(R Z4902 u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2246 43),(R (R (R Z5435 u26 26) u90 90) u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3124 45),(R Z6286 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,Z6863,(R u1 Z37 1)⟩,⟨Z988,Z4412,Z988,Z988⟩,⟨Z1610,(R Z5087 u78 78),Z1610,Z1610⟩,⟨(R u113 Z2512 113),(R (R Z5591 u26 26) u90 90),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3653,Z7044,(R u65 Z227 65)⟩,⟨Z1106,(R Z4632 u102 102),Z1106,Z1106⟩,⟨Z1870,(R Z5191 u78 78),Z1870,Z1870⟩,⟨(R u120 Z2672 120),(R Z5716 u96 96),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u1 Z423 1),Z3849,(R Z7321 u16 16),(R u1 Z423 1)⟩,⟨Z1188,(R Z4807 u72 72),Z1188,Z1188⟩,⟨(R Z2075 u56 56),Z5311,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 Z2889 120),Z5998,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z677,(R Z4148 u78 78),Z7479,Z677⟩,⟨(R u92 Z1449 92),Z4955,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2278 107),Z5459,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R u126 Z3205 126) u128 128),Z6426,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,Z6910,(R u65 Z69 65)⟩,⟨Z1019,(R (R Z4451 u26 26) u90 90),Z1019,Z1019⟩,⟨(R u64 Z1634 64),(R (R (R Z5115 u26 26) u78 78) u90 90),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2530 49),(R (R (R Z5611 u26 26) u90 90) u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3691,Z7110,Z270⟩,⟨Z1128,Z4728,Z1128,Z1128⟩,⟨Z1890,Z5223,Z1890,Z1890⟩,⟨(R u113 Z2725 113),Z5746,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z3976 u72 72),(R Z7341 u16 16),(R (R Z506 u78 78) u90 90)⟩,⟨Z1206,(R (R (R Z4832 u26 26) u72 72) u90 90),Z1206,Z1206⟩,⟨Z2176,Z5372,Z2176,Z2176⟩,⟨(R u126 Z2983 126),Z6068,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z758,Z4200,Z7574,Z758⟩,⟨Z1492,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1492,Z1492⟩,⟨(R u109 Z2317 109),Z5488,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,Z6722,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,Z6937,(R u65 Z130 65)⟩,⟨(R u92 Z1035 92),Z4512,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1755,(R Z5135 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R (R Z5635 u26 26) u90 90),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z320,Z3758,(R Z7182 u16 16),Z320⟩,⟨Z1147,(R (R (R Z4760 u72 72) u78 78) u102 102),Z1147,Z1147⟩,⟨Z1969,(R (R Z5246 u26 26) u90 90),Z1969,Z1969⟩,⟨Z2801,(R Z5778 u96 96),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z556 107),(R Z4016 u72 72),(R Z7375 u16 16),(R u107 Z556 107)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R Z4861 u72 72) u96 96),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u107 Z2226 107),Z5400,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3042 107),Z6182,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4274 u96 96),Z7673,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1519,Z5028,Z1519,Z1519⟩,⟨(R u109 Z2356 109),(R (R Z5520 u26 26) u90 90),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,(R Z6764 u16 16),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z6815,(R u65 Z24 65)⟩,⟨Z958,Z4366,Z958,Z958⟩,⟨Z1581,(R Z5066 u78 78),Z1581,Z1581⟩,⟨(R u49 Z2492 49),(R Z5565 u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3618,Z7001,(R Z189 u72 72)⟩,⟨Z1094,(R Z4592 u102 102),Z1094,Z1094⟩,⟨Z1841,(R Z5162 u78 78),Z1841,Z1841⟩,⟨Z2652,Z5679,Z2652,Z2652⟩⟩,⟨⟨Z365,Z3816,(R Z7305 u16 16),Z365⟩,⟨Z1175,(R Z4792 u72 72),Z1175,Z1175⟩,⟨Z2050,Z5282,Z2050,Z2050⟩,⟨(R u120 Z2867 120),Z5854,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z618,Z4100,Z7429,Z618⟩,⟨(R u92 Z1390 92),(R Z4912 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2250 43),(R (R Z5440 u26 26) u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6304,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z6871,(R u1 Z41 1)⟩,⟨Z993,(R (R Z4428 u26 26) u90 90),Z993,Z993⟩,⟨Z1614,(R Z5097 u78 78),Z1614,Z1614⟩,⟨(R u113 Z2517 113),(R (R Z5597 u26 26) u90 90),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3671,(R Z7057 u16 16),(R u65 Z237 65)⟩,⟨Z1110,Z4662,Z1110,Z1110⟩,⟨Z1877,(R (R Z5209 u26 26) u90 90),Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z5722,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R Z7327 u16 16),(R u65 Z440 65)⟩,⟨Z1192,(R (R (R Z4813 u26 26) u72 72) u90 90),Z1192,Z1192⟩,⟨(R u120 Z2092 120),Z5335,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2893,Z6007,Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4158 u78 78) u102 102),Z7504,(R Z694 u16 16)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),Z4961,(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨(R u45 Z2301 45),(R Z5470 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3209 126),Z6442,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨Z88,Z3512,(R Z6919 u16 16),Z88⟩,⟨(R u92 Z1023 92),(R (R Z4466 u26 26) u90 90),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R (R Z5119 u26 26) u78 78) u90 90) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R (R (R Z5617 u26 26) u90 90) u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3710,Z7140,(R (R Z296 u72 72) u102 102)⟩,⟨Z1133,(R (R Z4743 u72 72) u102 102),Z1133,Z1133⟩,⟨(R u109 Z1931 109),Z5229,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z5755 u96 96),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z3984 u72 72),(R Z7349 u16 16),(R (R Z511 u78 78) u90 90)⟩,⟨Z1213,(R Z4838 u72 72),Z1213,Z1213⟩,⟨Z2202,(R Z5376 u96 96),Z2202,Z2202⟩,⟨(R Z2996 u90 90),Z6073,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z773,Z4212,Z7600,Z773⟩,⟨Z1497,(R (R Z4988 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u109 Z2324 109),Z5494,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3283 64),Z6726,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z152,Z3557,Z6942,Z152⟩,⟨Z1045,(R Z4524 u102 102),Z1045,Z1045⟩,⟨(R Z1778 u102 102),(R (R Z5140 u78 78) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2591 49),(R (R Z5642 u26 26) u90 90),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z341,Z3762,Z7229,Z341⟩,⟨Z1152,(R (R Z4767 u72 72) u78 78),Z1152,Z1152⟩,⟨Z2018,Z5251,Z2018,Z2018⟩,⟨(R Z2810 u56 56),(R Z5795 u102 102),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4038 u72 72),(R Z7383 u16 16),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1276 u26 26),(R (R Z4868 u72 72) u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2230 107),Z5411,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3052,(R Z6242 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4296,Z7773,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1533,Z5039,Z1533,Z1533⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5529,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3351,(R Z6770 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,Z6848,(R u65 Z28 65)⟩,⟨Z967,Z4374,Z967,Z967⟩,⟨Z1586,(R (R (R Z5075 u26 26) u78 78) u90 90),Z1586,Z1586⟩,⟨(R u49 Z2502 49),Z5574,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z194,Z3633,Z7005,Z194⟩,⟨Z1098,Z4609,Z1098,Z1098⟩,⟨Z1853,(R (R Z5167 u78 78) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2660 120),Z5687,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z375 u16 16),Z3821,(R Z7311 u16 16),(R Z375 u16 16)⟩,⟨Z1179,(R Z4798 u72 72),Z1179,Z1179⟩,⟨Z2056,Z5292,Z2056,Z2056⟩,⟨(R u120 Z2873 120),Z5903,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4122 u78 78),Z7454,(R u45 Z628 45)⟩,⟨(R u92 Z1394 92),(R Z4918 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2270 107),Z5447,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),Z6350,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R Z6885 u16 16),(R u1 Z45 1)⟩,⟨Z1001,(R (R (R Z4432 u26 26) u90 90) u96 96),Z1001,Z1001⟩,⟨Z1618,(R (R Z5105 u78 78) u96 96),Z1618,Z1618⟩,⟨Z2522,(R (R Z5601 u26 26) u90 90),Z2522,Z2522⟩⟩,⟨⟨Z256,Z3677,(R Z7062 u16 16),Z256⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨Z1882,Z5213,Z1882,Z1882⟩,⟨(R u49 Z2700 49),(R Z5729 u102 102),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z466,Z3875,(R Z7332 u16 16),Z466⟩,⟨Z1196,(R Z4823 u72 72),Z1196,Z1196⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5342 u26 26) u90 90) u96 96),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2942,(R Z6037 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R Z4168 u78 78),Z7533,(R Z746 u16 16)⟩,⟨Z1466,(R Z4969 u96 96),Z1466,Z1466⟩,⟨(R u45 Z2309 45),Z5475,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3218 64),Z6586,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,(R Z6925 u16 16),(R u1 Z104 1)⟩,⟨Z1027,(R Z4476 u96 96),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5124 u26 26) u78 78) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z5624 u26 26) u90 90),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3719,(R Z7173 u16 16),Z300⟩,⟨Z1138,(R (R Z4751 u72 72) u78 78),Z1138,Z1138⟩,⟨Z1950,(R (R Z5236 u26 26) u90 90),Z1950,Z1950⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z5763 u96 96) u102 102),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z3997 u26 26) u72 72) u90 90),(R Z7364 u16 16),(R u43 Z521 43)⟩,⟨(R Z1223 u56 56),(R Z4848 u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2212 43),(R Z5382 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3016 43),Z6085,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z810,Z4232,Z7634,Z810⟩,⟨Z1506,Z5009,Z1506,Z1506⟩,⟨(R u109 Z2328 109),Z5502,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,Z6735,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3572,Z6959,Z161⟩,⟨Z1065,Z4542,Z1065,Z1065⟩,⟨(R Z1782 u102 102),(R Z5145 u78 78),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2605 113),Z5654,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3769,Z7272,(R Z347 u72 72)⟩,⟨Z1157,(R (R (R Z4771 u26 26) u72 72) u90 90),Z1157,Z1157⟩,⟨Z2026,Z5257,Z2026,Z2026⟩,⟨(R u120 Z2816 120),Z5804,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4048 u72 72),(R Z7392 u16 16),(R (R Z591 u16 16) u28 28)⟩,⟨Z1293,(R (R Z4878 u72 72) u102 102),Z1293,Z1293⟩,⟨(R u107 Z2238 107),Z5425,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u92 Z3087 92),(R Z6250 u16 16),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z907 u26 26),Z4322,Z7779,(R Z907 u26 26)⟩,⟨(R (R Z1545 u26 26) u62 62),Z5046,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5542 u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,(R Z6775 u16 16),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32660 ok32660)
